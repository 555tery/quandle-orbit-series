# Publication checklist v1.0

Companion to [PUBLICATION_STANDARD.md](PUBLICATION_STANDARD.md). Use PASS, FAIL, NOT CHECKED or N/A; give evidence and explain exceptions. Separate house, official venue and scientific review gates. No automatic PASS for a previous version.

| ID | Gate | Required evidence |
|---|---|---|
| M01 | Contributor/metadata | Confirm identity, affiliation, ORCID, exact platform fields. |
| M02 | Title and abstract | Accurate scope, claims, terminology and limitations. |
| M03 | Classification | Relevant MSC2020 and keywords. |
| S01 | Organization | Definitions, results, proofs, comparison and conclusion as appropriate. |
| S02 | Mathematical review | Check hypotheses, logical dependencies, boundary cases, proofs; record actual level and open gaps. Independent review, if absent, is not claimed. |
| S03 | Literature and priority | Compare relevant earlier results; qualify novelty and unavailable texts. |
| T01 | Semantic theorem formatting | Shared section counter, appropriate styles, proof environment. |
| T02 | Mathematical typography | Consistent notation, operators, displays, punctuation, labels. |
| T03 | Class/packages | House or documented destination profile, public compatible packages. |
| T04 | Layout | Legibility, page size/font, no unintended overflow or broken structure. |
| B01 | Citation coverage | Every key resolves; unused items justified; claims attributed. |
| B02 | Record metadata | Reconcile authors/title/venue/year/volume/issue/pages or article number, appropriate entry types. |
| B03 | Identifiers/links | Verify DOI/arXiv/version and relevant URLs; distinguish string checks from live checks. |
| B04 | Source-to-claim fit | Verify cited result, locator and hypotheses in primary source; record inaccessible material. |
| B05 | Bibliography workflow | Structured canonical BibTeX and amsplain (or venue override), regenerated BBL. |
| R01 | Research provenance | Accurate author/AI contributions, limitations, human-understanding declarations. |
| R02 | Computational evidence | Reproducible code, parameters, certificates, hashes when relevant; otherwise N/A. |
| C01 | Clean compilation | Fresh pdfLaTeX/BibTeX/repeated passes or venue equivalent; exact commands/logs. |
| C02 | Diagnostics | No errors or unresolved citations/references; evaluate warnings and overflow. |
| P01 | PDF visual inspection | Inspect every page of actual submission PDF; verify changed pages in later revisions. |
| P02 | PDF integrity | Embedded fonts, correct metadata and functioning internal links. |
| Z01 | Upload archive | Safe paths, required files, venue limits, no secrets or forbidden files. |
| Z02 | Source and PDF identity | Rebuild exact archive; compare content/render, record SHA-256 and Git source commit. |
| Z03 | Platform preview | Confirm processed preview matches intended version. NOT CHECKED if no access. |
| Z04 | Final deposit authorization | Confirm contributor consent, license, declarations and rights. Do not publish without authorization. |

## Report convention

Include date, exact source revision, target profile, sources accessed, findings by severity and ID, evidence, fixes, build commands/log summary, SHA-256 identities when verified, and remaining blockers. A PASS for layout is not an assertion of mathematical correctness. Report an incomplete extended audit when applicable; do not imply external certification by AMS. Preserve historical snapshots.
