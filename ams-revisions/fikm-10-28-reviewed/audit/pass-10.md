# Pass 10 — Hexagon compiled PDF validation

Date: 2026-12-16. Source revision c175795f9fb508492e6b54bea6b636e510ff1d9b (all seven canonical TeX/BibTeX blob IDs still match branch head 973023be0fd5ddc8d61a34d8c30fa44429275761). Input: user-supplied 2612.02511v1.pdf, identified by first-page Hexagon stamp and embedded record link. Record URL: https://hexagonmath.org/2612.02511v1 . The direct remote PDF was not independently downloaded in this pass; the uploaded copy is the object of this validation. No manuscript edits or publication actions.

## Results

- Platform PDF: 35 A4 pages (595.276 x 841.890 pt), unencrypted, pdfTeX-1.40.28. Local pass-8 PDF: 35 pages, pdfTeX-1.40.26.
- PyMuPDF text comparison is exact page by page after removing the first-page service stamp text and its trailing newline. All 118,024 horizontally oriented extracted characters, including formula glyphs, have the same sequence. Their vertical origins coincide exactly and their maximum absolute horizontal origin difference is 0.263611 pt; 789 differ horizontally by more than 0.1 pt. These are small layout differences, not a byte-identical or pixel-identical rendering. Rendered every page, inspected three overview contact sheets covering pages 1–35; no gross layout defects observed.
- All 45 numbered bibliography entries on pages 33–35 match. All 184 named destinations match the local PDF. All 227 internal link annotations resolve to valid named destinations and page indices. All 74 original external link annotations (73 distinct URLs) are retained; one new link to https://hexagonmath.org/abs/2612.02511v1 is present on the service stamp. This is a structural comparison, not a live check of each external URL.
- Title, author, affiliation, ORCID, abstract, MSC2020, keywords and research provenance are preserved. All manuscript fonts are embedded according to pdffonts; the platform-added Courier font for the vertical stamp is not embedded, an exception attributable to platform postprocessing rather than manuscript content.
- Compared against the actual retained FIKM-10-28-House-v8.pdf (SHA-256 899bc2f8b34a9a7215b2b4a670dec1f57e552f8b511a31259efc623da334e67b). The separately retained pass-9 preview-local PDF has a different byte hash, 2d6a0c8878bea3a76d381bdf5f92fd4a92cd21f8c8b1e2a99a170425c49c1a18. The pass-9 report had repeated the v8 PDF hash under the preview-local name; this identity correction distinguishes those files. The checked upload ZIP still matches the pass-9 recorded hash.
- Z03 PASS for the user-supplied platform-compiled copy. Technical comparison completed. No independent confirmation of account-side declarations, licensing, moderation status, or exhaustive scientific correctness/novelty. Other unresolved scientific/author gates remain as recorded in earlier passes.

## SHA-256 of actual retained files

```
8e55559340300ccf460e4c732e177e704b05f4985630d5ffdf46729cdf63ad8d  2612.02511v1.pdf
899bc2f8b34a9a7215b2b4a670dec1f57e552f8b511a31259efc623da334e67b  FIKM-10-28-House-v8.pdf
2d6a0c8878bea3a76d381bdf5f92fd4a92cd21f8c8b1e2a99a170425c49c1a18  FIKM-10-28-Hexagon-preview-local.pdf
671b00798d10dbddcac1b9bea3487fe3ee84d555d72f3a84d7b5bd238ac7611d  FIKM-10-28-Hexagon-upload-verified.zip
```

Uploaded PDF bytes are retained locally, not added to Git in this documentation-only audit.
