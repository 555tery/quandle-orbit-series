# FIKM 10/28 — audit pass 7: AMS Author Handbook conformance

16 December 2026. Scope: generic AMS manuscript preparation for a Hexagon preprint, not certification by an AMS journal. Base d8693d146ec501f547751e3b1862eb17a5c572dc. The local source archive from pass 6 was recovered and checked against the recorded source identities. Installed audit skill still failed internally. Direct AMS website access was blocked; the AMS Author Handbook: Journal Classes (September 2017), distributed by AMS on CTAN, was retrieved from https://mirrors.mit.edu/CTAN/info/amscls-doc/Author_Handbook_Journals.pdf . Relevant pages 6–9, 11–15, 18 inspected as text, with screenshots of pp. 8–9. The October 2017 AMS Style Guide: Journals was also consulted in an accessible third-party text copy (https://www.scribd.com/document/425831599/AMS-Style-Guide), not verified against the official PDF. No exhaustive copyeditor-level certification is claimed.

## Changes and evidence

| Handbook provision | Finding and disposition |
|---|---|
| Ch. 2 §§1, 3.1 | Replace article/11pt/A4/custom geometry by generic amsart with default 10pt, Letter, two-sided layout, left equation numbers. |
| §§1, 3.2 | Remove geometry and microtype (discouraged by handbook), redundant explicit amsmath/amsthm, font overrides and manual emergency stretch. Use standard CM family, AMS symbols, public packages. |
| §§2, 4.2–4.3 | Sentence-case source title, short running title, semantic author/address/urladdr. Affiliation placed after references by class. Retain date for preprint and existing ORCID link as URL; no new personal data. |
| §§4.7–4.8 | Semantic subjclass[2020] with primary/secondary codes, keywords, abstract before maketitle. Abstract unchanged, approx. 205 whitespace-delimited words, no citation/ref commands. |
| §§3.3–3.4, 5.5–5.7 | Retain newcommand/DeclareMathOperator, existing numbered theorem/proof environments; remove manual bibliography command redefinition and forced bibliography page break. |
| §5.6 | Four overfull lines after class/font change fixed by prose-only rewording in 10C, 28A, 28B; theorem assertions and mathematical operations unchanged. |
| §7.2 | Maintain amsplain/BibTeX source; embed existing generated BBL in flattened upload. Reference list remains 45 entries. |

## Verification

Local canonical and standalone pdfLaTeX builds with shell escape disabled both completed, 38 Letter pages. The standalone archive is the actual upload candidate and the distributed PDF is the PDF produced by compiling that archive. The first 35 pages are raster/text identical across both builds; bibliography pages 36–38 differ in citation-label typography (period vs bracket) and associated wrapping. No mathematical or bibliographic content was lost in the comparison. The final standalone log contains no overfull boxes, undefined citations or LaTeX/package warnings; 16 underfull box diagnostics remain, including bibliography justification and page breaks. Do not suppress them by manipulating page dimensions. Last page contains two bibliography items and address. Fonts embedded. 229 internal named destinations, all valid page targets; 72 distinct external URL strings (not a live URL audit). Both ZIP CRC checks succeeded, standalone contains main.tex only. Bibliography reused the generated pass-6 BBL (BibTeX executable unavailable locally in this session); references.bib unchanged at fb33b422b4aed8b68c03d771ab1e56c36e8d57fd. CI should rerun BibTeX. No claim that all 45 source records have been independently verified, all copyediting rules exhaustively checked, or the article accepted by AMS/Hexagon. Venue-specific author consent, preview and final deposit still outstanding. Research-integrity checks from previous passes remain open.

## Identity

Local artifacts: pass-7.sha256. Canonical source blob IDs: main.tex 0d07c02b203ec4d3c4c20de82a1b37307f73f3bf; problem10c.tex d38958497c01d29ab110fa246600859ab146c125; problem28a.tex b61be2888c6d1556c82e6473e867cc9aec6c85b3; problem28b.tex 12174a09413a1d31faaa8a7e311e055eb3c5a6fb. Other TeX and BibTeX files unchanged. The preprint uses generic amsart, not a journal-specific AMS class. Full official Style Guide and publisher-level requirements cannot be certified from accessible material; this pass substantially improves verifiable conformance to the Handbook, without overstating it.
