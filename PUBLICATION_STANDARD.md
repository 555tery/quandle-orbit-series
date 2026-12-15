# AMS-based Publication Standard v1.0

Adopted 2026-12-16. Internal standard for mathematical preprints in this repository. This is an AMS-inspired house standard, not an AMS journal's author certification.

## Authority and profiles

1. Applicable law, contributor consent, rights and the destination's current explicit submission rules take precedence.
2. Follow the AMS Author Handbook and AMS Style Guide for mathematical notation, semantic LaTeX, theorem/proof structure and bibliographic practice where applicable.
3. For general preprints (including Hexagon), use the repository profile below. For submission to an AMS journal, switch to its required class, default dimensions, options and any journal-specific instructions. Do not impose AMS production dimensions on a repository preprint merely for visual conformity.
4. Record justified exceptions and their scope in the audit. Preserve public versions and historical source snapshots.

## Default preprint profile

- LaTeX class: article, 11pt, a4paper; one column, Latin Modern with T1 encoding and UTF-8 input, black text, pdfLaTeX. Default margins: horizontal 27 mm, vertical 25 mm; these are house choices, not official AMS requirements.
- Use amsmath, amssymb, amsthm, hyperref with hidelinks. Microtype is permitted in this profile; remove it when the destination disallows it. Avoid private packages, external downloads and shell escape. A justified amsart variant is permitted; document any departures from the house dimensions.
- Number theorems, lemmas, propositions, corollaries, definitions and remarks automatically with a shared section-based counter. Use plain, definition and remark styles as appropriate. Use the proof environment, labels and semantic cross-references. Avoid manually typed numbers and visual hacks.
- Prefer semantic mathematical operators (DeclareMathOperator), standard mathematical symbols, properly punctuated displays, and consistent notation. Number only equations that need references; align multi-line equations with AMS environments.
- Provide concise title, verified contributor names, affiliation where appropriate, ORCID where available, abstract, keywords and MSC2020. Abstract states the main contributions and scope without unsupported novelty or references to inaccessible material.
- Use academic English for English manuscripts; distinguish definitions, known results, new theorems, conjectures and limitations. Make assumptions, quantifiers and proof dependencies explicit.
- Canonical bibliography: separate structured references.bib, BibTeX, amsplain, numeric citations. Follow [BIBLIOGRAPHY_STANDARD.md](BIBLIOGRAPHY_STANDARD.md). An embedded generated BBL is acceptable in a standalone distribution archive, not as a replacement for the canonical bibliography. Historical hand-written bibliographies remain preserved.
- Use a fresh reproducible PDF build, inspect all pages, reconcile source/archive/PDF identities and confirm no unresolved references, missing files, errors or unintended overflow. Review rather than blindly suppress layout warnings.
- Record contribution provenance, actual AI assistance, human understanding and verification level truthfully. Do not claim independent peer review, formal proof verification or exhaustive novelty unless supported.
- A technical PASS does not certify correctness, priority, or acceptance. Use the separate gates in [PUBLICATION_CHECKLIST.md](PUBLICATION_CHECKLIST.md).

## Versioning and submissions

One substantive audit pass per Git commit, with source changes, evidence-based audit report, artifact identity manifest when artifacts are built, and unresolved issues. Automated artifact-only commits may follow and must identify their source commit. Never overwrite historical public versions or backdate an audit. A purely documentation audit records that no rebuild was done. Use a new public version for substantive corrections when warranted; do not republish just to enforce new house formatting.

For Hexagon, consult https://hexagonmath.org/about at submission time. As checked on 2026-12-16, it accepts pdfLaTeX sources only, requires contributor rights and good-faith attribution, and imposes ZIP and extracted-size limits (100 MiB ZIP; 250 MiB total after expansion). Its moderation does not certify correctness or novelty. AI systems are not contributors. Use an independently buildable archive; a flattened single-file main.tex with generated bibliography is the preferred house upload option when appropriate, not a venue requirement. Confirm actual preview and declarations before deposit; do not submit without contributor authorization.

## Reference material

- AMS Author Handbook: Journal Classes: https://www.ams.org/arc/journals/packages/proc/proc_amslatex/Author_Handbook_Journals.pdf
- AMS Style Guide: Journals: https://www.ams.org/publications/authors/AMS-StyleGuide-online.pdf
- MSC2020: https://msc2020.org/
- Hexagon: https://hexagonmath.org/about
- Starter files: [templates/ams-preprint/](templates/ams-preprint/).

## Existing publications (baseline, not retroactive certification)

- [Additive Stabilization Bounds for Quandle Orbit Series and Group Towers, v1](https://hexagonmath.org/2612.01373v1), 12 December 2026, 13 pages. The repository's pinned preparation source uses article/A4/11pt/Latin Modern/27–25 mm, AMS environments, numeric inline bibliography, MSC and keywords. It predates the separate BibTeX/amsplain requirement; a migration candidate exists in ams-revisions/stabilization-bounds. Public version remains unchanged. Exact remote source bytes were not retrieved in this baseline comparison.
- [Pell-Number Filtrations of Quandle Orbit Series and Unbounded Reductivity Indices, v1](https://hexagonmath.org/2612.02112v1), 14 December 2026, 18 pages, 22 references. Pinned reviewed source at 411587d6ebef3dd32bc4ec9bff699398b98da516 (ams-revisions/q525-reviewed) follows the same house dimensions and uses BibTeX/amsplain; public source listing confirms a single main.tex. Exact remote source bytes were not retrieved in this baseline comparison.
