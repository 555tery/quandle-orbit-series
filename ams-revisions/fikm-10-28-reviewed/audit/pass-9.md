# Pass 9 — final local Hexagon upload preflight

16 December 2026. Source revision c175795f9fb508492e6b54bea6b636e510ff1d9b, checked against branch head 9c104eb71e353079c5ca3caed8504f53e362ccee. No manuscript edits. All seven canonical source blob hashes match the repository. The upload ZIP is byte-identical to the pass-8 upload; the new name FIKM-10-28-Hexagon-upload-verified.zip identifies the rechecked file, not a new manuscript version.

## Public rules
Reopened https://hexagonmath.org/about on 16 December. The site requires pdfLaTeX, compilation without error, a mathematical or theoretical-computer-science contribution, good-faith citation of prior work, reasonable contributor belief in correctness and interest, ORCID-linked human contributors and confirmation of rights and license. AI cannot be a contributor; Lean/code is not accepted in the deposit. ZIP limit 100 MiB; ZIP plus extracted files limit 250 MiB. Account-specific daily limits apply. Moderation is not correctness/novelty certification. The authenticated submission form and actual platform preview were not accessible in this pass.

## Actual checks
- ZIP CRC passes. Exactly main.tex at root, 46,506 bytes compressed, 141,259 bytes expanded, 187,765 bytes combined. No other files, code attachments or external input/include dependencies; no shell escape needed.
- Fresh source build: pdfLaTeX -no-shell-escape -halt-on-error -interaction=nonstopmode, /usr/bin/bibtex.original main, three additional pdfLaTeX passes. Fresh BBL SHA-256 e0430afb2381037814994f6c267a5a494f0b349f0e6371f7b5dad2986472aac3, 45 entries. Expanded canonical source and upload main.tex match line-for-line after ignoring empty lines.
- Fresh independent standalone compilation from extracted ZIP, three pdfLaTeX passes, same options. Final logs of both builds: no Warning, Error, Overfull or Underfull matches. All 35 pages of the original pass-8 PDF, fresh canonical PDF and fresh standalone PDF match by extracted text and raster at default PyMuPDF resolution. First and last pages inspected at higher scale. Embedded fonts. PDF A4, unencrypted, no JavaScript. All 227 named internal links resolve to valid pages, 73 distinct external URI strings (not an exhaustive live-link check).
- Title/author/ORCID/affiliation/abstract/MSC and keywords present. AI provenance explicitly disclosed; no claim of independent specialist review or formal verification. Actual completeness of citations and scientific correctness/priority not certified.
- GitHub Actions run https://github.com/555tery/quandle-orbit-series/actions/runs/49651115883 reports overall failure, but independent compilation and review artifact upload steps succeeded; automatic commit step failed. Local archive validation is independent of that workflow's final status.

## Disposition
Local technical upload: PASS, suitable for generating an actual Hexagon preview. Extended scientific and author/venue audit remains INCOMPLETE: full KLS section 4 comparison, exhaustive source metadata/live links/source-to-claim checks, author confirmations, rights/license, actual platform preview and final authorization outstanding. Do not conflate local PDF with platform preview or guarantee moderation. No deposit made. The submitted paper should only be finalized if contributor reasonably believes it correct and properly attributed and can truthfully accept all deposit terms.

SHA-256:
671b00798d10dbddcac1b9bea3487fe3ee84d555d72f3a84d7b5bd238ac7611d  FIKM-10-28-Hexagon-upload-verified.zip
3cbb34b696b80c72cb3ca87f66a4435d8f61ba36a650362c4fd5d4bf5b90090d  main.tex (inside upload)
899bc2f8b34a9a7215b2b4a670dec1f57e552f8b511a31259efc623da334e67b  FIKM-10-28-Hexagon-preview-local.pdf
