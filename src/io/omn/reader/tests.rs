use std::path::PathBuf;

use rstest::rstest;

use crate::io::StreamComponent;
use crate::model::{AnnotatedComponent, RcStr};
use crate::ontology::set::SetOntology;

type Read = Result<(SetOntology<RcStr>, curie::PrefixMapping), crate::error::HornedError>;

fn nom_read(doc: &str) -> Read {
    super::read(doc.as_bytes(), Default::default())
}

fn stream_all(doc: &str, chunk: usize) -> Vec<StreamComponent<AnnotatedComponent<RcStr>>> {
    let reader = super::Reader::new(doc.as_bytes(), Default::default()).with_chunk_size(chunk);
    reader.map(|i| i.unwrap()).collect()
}

/// The units found must not depend on how the input is cut into reads.
#[rstest]
fn chunked_same_as_whole(#[files("src/ont/owl-manchester/*.omn")] resource: PathBuf) {
    let doc = slurp::read_all_to_string(&resource).unwrap();
    if super::read::<_, _, SetOntology<RcStr>, _>(doc.as_bytes(), Default::default()).is_err() {
        return;
    }
    let whole = stream_all(&doc, 1 << 20);
    for chunk in [1, 7, 64] {
        assert_eq!(whole, stream_all(&doc, chunk), "chunk size {chunk}");
    }
}

mod writing {
    use super::*;
    use crate::io::{component_stream, prefix_stream};
    use crate::model::MutableOntology;
    use crate::ontology::component_mapped::ComponentMappedOntology;

    fn load(
        path: &PathBuf,
    ) -> Option<(ComponentMappedOntology<RcStr, RcStr_>, curie::PrefixMapping)> {
        let doc = slurp::read_all_to_string(path).unwrap();
        let (ont, pm): (SetOntology<RcStr>, _) = nom_read(&doc).ok()?;
        Some((ont.into(), pm))
    }

    type RcStr_ = std::rc::Rc<crate::model::AnnotatedComponent<RcStr>>;

    fn streamed(
        ont: &ComponentMappedOntology<RcStr, RcStr_>,
        pm: &curie::PrefixMapping,
        chunk: usize,
    ) -> String {
        let items = prefix_stream(pm).chain(component_stream(ont));
        let out = crate::io::omn::write_stream_chunked(Vec::new(), items, chunk).unwrap();
        String::from_utf8(out).unwrap()
    }

    /// With room for everything the streamed document is the batch one.
    #[rstest]
    fn one_chunk_same_as_write(#[files("src/ont/owl-manchester/*.omn")] resource: PathBuf) {
        let Some((ont, pm)) = load(&resource) else {
            return;
        };
        let batch = crate::io::omn::write(Vec::new(), &ont, Some(&pm)).unwrap();
        assert_eq!(
            String::from_utf8(batch).unwrap(),
            streamed(&ont, &pm, usize::MAX)
        );
    }

    /// Small chunks repeat frames, which must not change what is read.
    #[rstest]
    fn small_chunks_read_back_the_same(#[files("src/ont/owl-manchester/*.omn")] resource: PathBuf) {
        let Some((ont, pm)) = load(&resource) else {
            return;
        };
        let batch =
            String::from_utf8(crate::io::omn::write(Vec::new(), &ont, Some(&pm)).unwrap()).unwrap();
        let (expected, _) = nom_read(&batch).unwrap();
        for chunk in [1, 2, 5] {
            let text = streamed(&ont, &pm, chunk);
            let (got, _) = nom_read(&text).unwrap_or_else(|e| panic!("chunk {chunk}: {e}\n{text}"));
            pretty_assertions::assert_eq!(expected, got, "chunk {chunk}:\n{text}");
        }
    }

    /// A document written in memory can be read one item at a time, with no
    /// prescan: data properties and datatypes come before their uses.
    #[test]
    fn written_document_streams_back_the_same() {
        let ofn = "Prefix(:=<http://ex/>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(<http://ex/o>\n\
            Declaration(Class(:A))\nDeclaration(DataProperty(:p))\nDeclaration(Datatype(:dt))\n\
            DatatypeDefinition(:dt xsd:integer)\n\
            SubClassOf(:A DataSomeValuesFrom(:p :dt))\n\
            SubClassOf(:A DataAllValuesFrom(:p xsd:string))\n\
            HasKey(:A () (:p))\n)";
        let (ont, pm): (SetOntology<RcStr>, _) =
            crate::io::ofn::reader::read(&mut ofn.as_bytes(), Default::default()).unwrap();
        let cmo: ComponentMappedOntology<RcStr, RcStr_> = ont.clone().into();
        let text =
            String::from_utf8(crate::io::omn::write(Vec::new(), &cmo, Some(&pm)).unwrap()).unwrap();
        let mut got = SetOntology::new_rc();
        for item in super::super::Reader::new(text.as_bytes(), Default::default()) {
            if let StreamComponent::Component(ac) = item.unwrap() {
                got.insert(ac);
            }
        }
        pretty_assertions::assert_eq!(ont, got, "{text}");
    }

    /// Stream write then stream read gives what batch write then read gives.
    fn assert_stream_matches_batch(ont: SetOntology<RcStr>) {
        let pm = curie::PrefixMapping::default();
        let cmo: ComponentMappedOntology<RcStr, RcStr_> = ont.into();
        let batch =
            String::from_utf8(crate::io::omn::write(Vec::new(), &cmo, Some(&pm)).unwrap()).unwrap();
        let (expected, _): (SetOntology<RcStr>, _) = nom_read(&batch).unwrap();
        for chunk in [1, usize::MAX] {
            let text = streamed(&cmo, &pm, chunk);
            let mut got = SetOntology::new_rc();
            for item in super::super::Reader::new(text.as_bytes(), Default::default()) {
                if let StreamComponent::Component(ac) = item.unwrap() {
                    got.insert(ac);
                }
            }
            pretty_assertions::assert_eq!(expected, got, "chunk {chunk}:\n{text}");
        }
    }

    fn orphan_assertion(
        b: &crate::model::Build<RcStr>,
        p: &str,
    ) -> crate::model::AnnotationAssertion<RcStr> {
        crate::model::AnnotationAssertion {
            subject: b.iri("http://ex/orphan").into(),
            ann: crate::model::Annotation {
                ap: b.annotation_property(p),
                av: crate::model::Literal::Simple {
                    literal: "v".to_string(),
                }
                .into(),
                ann: Default::default(),
            },
        }
    }

    /// A one-member DifferentIndividuals has no readable form; written after
    /// an orphan annotation assertion it must not take the general block with
    /// it.
    #[test]
    fn singleton_different_individuals_keeps_general_block() {
        use crate::model::*;
        let b = Build::new_rc();
        let assertion = orphan_assertion(&b, "http://ex/p");
        let one = |c: Component<RcStr>| {
            Ok(StreamComponent::Component(std::rc::Rc::new(
                AnnotatedComponent::from(c),
            )))
        };
        let items = vec![
            one(assertion.clone().into()),
            one(
                DifferentIndividuals(vec![Individual::Named(b.named_individual("http://ex/i"))])
                    .into(),
            ),
            one(SameIndividual(vec![Individual::Named(b.named_individual("http://ex/j"))]).into()),
        ];
        let out = crate::io::omn::write_stream_chunked(Vec::new(), items.into_iter(), 1).unwrap();
        let text = String::from_utf8(out).unwrap();
        let (got, _): (SetOntology<RcStr>, _) = nom_read(&text).unwrap();
        let comps: Vec<_> = got.iter().map(|ac| ac.component.clone()).collect();
        assert!(comps.contains(&assertion.into()), "{text}");
    }

    /// An annotated declaration is written to the general block, so
    /// assertions on the entity must not become a frame that declares it again.
    #[test]
    fn annotated_declaration_gets_no_extra_declaration() {
        use crate::model::*;
        let b = Build::new_rc();
        let mut o = SetOntology::new_rc();
        let ap = b.annotation_property("http://ex/p");
        o.insert(AnnotatedComponent {
            component: DeclareAnnotationProperty(ap.clone()).into(),
            ann: [Annotation {
                ap: b.annotation_property("http://ex/q"),
                av: Literal::Simple {
                    literal: "d".to_string(),
                }
                .into(),
                ann: Default::default(),
            }]
            .into_iter()
            .collect(),
        });
        o.insert(AnnotationAssertion {
            subject: b.iri("http://ex/p").into(),
            ann: Annotation {
                ap: b.annotation_property("http://ex/q"),
                av: Literal::Simple {
                    literal: "v".to_string(),
                }
                .into(),
                ann: Default::default(),
            },
        });
        assert_stream_matches_batch(o);
    }
}

/// A parenthesised filler is data when a known datatype or a literal
/// enumeration follows IRIs joined by `or`/`and`: neither can stand in a
/// class expression.
#[rstest]
#[case(
    r#":load only (:Percentage or {"0.0"^^xsd:decimal})"#,
    "DataAllValuesFrom"
)]
#[case(":load some (:Percentage and xsd:decimal)", "DataSomeValuesFrom")]
#[case(":load some (xsd:decimal and :Percentage)", "DataSomeValuesFrom")]
#[case(":load only (:Percentage or not xsd:decimal)", "DataAllValuesFrom")]
#[case(":hasPart only (:Axle or :Wheel)", "ObjectAllValuesFrom")]
fn data_range_after_custom_datatype(#[case] filler: &str, #[case] kind: &str) {
    let doc = format!(
        "Prefix: : <http://t/>\nPrefix: xsd: <http://www.w3.org/2001/XMLSchema#>\n\
         Ontology: <http://t/o>\nClass: :A\n    SubClassOf: {filler}\n"
    );
    let (ont, _) = nom_read(&doc).unwrap_or_else(|e| panic!("{filler}: {e}"));
    let sub = ont
        .iter()
        .find_map(|c| match &c.component {
            crate::model::Component::SubClassOf(s) => Some(format!("{:?}", s.sup)),
            _ => None,
        })
        .expect("a SubClassOf axiom");
    assert!(sub.starts_with(kind), "{filler}: {sub}");
}

/// Reads `doc` on a thread with the usual 2 MiB stack.
fn nom_read_on_small_stack(doc: String) -> Result<usize, String> {
    std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(move || {
            nom_read(&doc)
                .map(|(o, _)| o.iter().count())
                .map_err(|e| e.to_string())
        })
        .unwrap()
        .join()
        .unwrap()
}

/// A frame with a class expression, data range or annotation nested `depth`
/// levels deep.
fn nested_frame(kind: &str, depth: usize) -> String {
    let frame = match kind {
        "not" => format!(
            "Class: :A\n    SubClassOf: {}:B{}",
            "not (".repeat(depth),
            ")".repeat(depth)
        ),
        "some" => format!("Class: :A\n    SubClassOf: {}:B", ":p some ".repeat(depth)),
        "data" => format!(
            "DataProperty: :d\n    Range: {}xsd:string{}",
            "not (".repeat(depth),
            ")".repeat(depth)
        ),
        "annotation" => format!(
            "Class: :A\n    {}rdfs:comment \"y\"{}",
            "Annotations: ".repeat(depth),
            " rdfs:comment \"y\"".repeat(depth - 1)
        ),
        _ => unreachable!(),
    };
    format!(
        "Prefix: : <http://e.com/>\nPrefix: xsd: <http://www.w3.org/2001/XMLSchema#>\n\
         Prefix: rdfs: <http://www.w3.org/2000/01/rdf-schema#>\nOntology: <http://e.com/o>\n{frame}\n"
    )
}

/// Nesting deeper than the limit is an error, not a stack overflow; nesting
/// up to the limit reads. Every primary counts as a level, the innermost
/// class or datatype too.
#[rstest]
fn nesting_is_limited(#[values("not", "some", "data", "annotation")] kind: &str) {
    let limit = crate::io::ofn::reader::error::MAX_NESTING;
    let levels = if kind == "annotation" {
        limit
    } else {
        limit - 1
    };
    assert_eq!(
        nom_read_on_small_stack(nested_frame(kind, levels)).map(|n| n > 0),
        Ok(true)
    );
    let e = nom_read_on_small_stack(nested_frame(kind, 100_000)).unwrap_err();
    assert!(e.contains("nested more than"), "{e}");
}

/// Each item comes with the bytes of its unit in the input, without the space
/// and comments after it, however the input is cut into reads; a byte order
/// mark, line breaks and characters beyond U+FFFF count as the bytes they are.
#[test]
fn stream_spans_are_the_bytes_of_the_units() {
    let doc = "\u{FEFF}Prefix: : <http://e.com/>\r\n\
               Ontology: <http://e.com/o>\r\n\r\n\
               Class: :A\r\n    Annotations: :label \"\u{1F600}\"\r\n    \
               SubClassOf: :B, :C # \u{1F600}\r\n\r\n\
               DisjointClasses: :A, :D\r\n";
    let frame = "Class: :A\r\n    Annotations: :label \"\u{1F600}\"\r\n    SubClassOf: :B, :C";
    for chunk in [1, 2, 3, 5, 64, 1 << 20] {
        let mut reader = super::Reader::<RcStr, _, _>::new(doc.as_bytes(), Default::default())
            .with_chunk_size(chunk);
        let mut spans: Vec<(&str, usize)> = Vec::new();
        while let Some(item) = reader.next_spanned() {
            let (span, _) = item.unwrap_or_else(|e| panic!("chunk {chunk}: {e}"));
            match spans.last_mut() {
                Some((last, n)) if *last == &doc[span.clone()] => *n += 1,
                _ => spans.push((&doc[span], 1)),
            }
        }
        let units: Vec<&str> = spans.iter().map(|(s, _)| *s).collect();
        assert_eq!(
            units,
            [
                "Prefix: : <http://e.com/>",
                "Ontology: <http://e.com/o>",
                frame,
                "DisjointClasses: :A, :D",
            ],
            "chunk size {chunk}"
        );
        // The frame stands for its declaration, the annotation and two axioms.
        assert_eq!(spans[2].1, 4, "chunk size {chunk}");
    }
}

/// A part of a document read with the declarations of the whole reads a
/// restriction on a data property declared elsewhere as a data restriction.
#[test]
fn part_reads_with_the_declarations_of_the_whole() {
    let whole = "Prefix: : <http://e.com/>\nOntology: <http://e.com/o>\n\
                 Class: :A\n    SubClassOf: :p some :D\n\
                 DataProperty: :p\n";
    let part = "Prefix: : <http://e.com/>\nClass: :A\n    SubClassOf: :p some :D\n";
    let build = crate::model::Build::new_rc();
    let restriction = |decls: Option<super::Declarations<RcStr>>| {
        let mut reader =
            super::Reader::new(part.as_bytes(), crate::io::ParserConfiguration::new(&build));
        if let Some(decls) = decls {
            reader = reader.with_declarations(decls);
        }
        reader
            .filter_map(|item| match item.unwrap() {
                StreamComponent::Component(ac) => match ac.component {
                    crate::model::Component::SubClassOf(s) => Some(format!("{:?}", s.sup)),
                    _ => None,
                },
                _ => None,
            })
            .next()
            .expect("a SubClassOf axiom")
    };
    assert!(restriction(None).starts_with("ObjectSomeValuesFrom"));
    let decls = super::declarations(whole, &build);
    assert!(restriction(Some(decls)).starts_with("DataSomeValuesFrom"));
}
