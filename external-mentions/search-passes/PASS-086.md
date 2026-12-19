# PASS-086 — Native Hexagon catalogue and three-preprint backlink chronology

Date: 2026-12-19 (local). Focus: external links and actual mathematical uses of the three Hexagon preprints. Baseline main 88a833f402cd4de216199134ef616637d36c714d. Read root index, maintenance protocol, search-pass index, pertinent earlier Hexagon reports (including PASS-062–069, 075, 078, 082–083 and 085 as indexed or read in detail where relevant), and existing EXT-024, SEC-003/005/008/009 evidence. The emphasis of this repeat is first-party catalogue scope, publication timestamps, exact URL-path variants and archive identifier disambiguation, rather than recounting existing search hits.

## Native Hexagon inventory and chronology

Opened the public [API specification](https://hexagonmath.org/api/v1/openapi.json) and executed [native works query](https://hexagonmath.org/api/v1/works?q=quandle&limit=100) directly. Its documented q field searches title, abstract, identifier and contributor name, not the full-text reference graph. Response: total 7, has_more false. The following three target works have exact native publishedAt times (UTC):

| Hexagon identifier | Work | UTC publication | External evidence already counted |
| --- | --- | --- | --- |
| [2612.01373v1](https://hexagonmath.org/2612.01373v1) | Additive Stabilization Bounds for Quandle Orbit Series and Group Towers | 2026-12-12 08:15:35 | EXT-024 (research reuse), SEC-003 (aiXiv), SEC-005 (Delphi), SEC-008 (AI Proof Watch), SEC-009 (MathWorld) |
| [2612.02112v1](https://hexagonmath.org/2612.02112v1) | Pell-Number Filtrations of Quandle Orbit Series and Unbounded Reductivity Indices | 2026-12-14 20:46:30 | SEC-003 (aiXiv) |
| [2612.02511v1](https://hexagonmath.org/2612.02511v1) | Biquandles and switch algebras: Progress on Problems 10 and 28 of Fenn, Ilyutko, Kauffman and Manturov | 2026-12-15 22:47:06 | SEC-003 (aiXiv) |

All three native records lack DOI and arXiv identifiers. The other four works in this native keyword result are 2612.02829v2 (Luca Blanchi, publishedAt 16 Dec 11:16:03 UTC), 2612.00639v1 (Dave Goel, 7 Dec), 2611.00856v1 (Peter Graham, 23 Nov) and 2611.00531v3 (G. Militaru, publishedAt 16 Nov; latest revision date not established here). Thus only Blanchi's original publication postdates ours among the four returned external works. This is a bounded keyword result, not a full-text citation census.

Re-read Blanchi's [Coloring Equivalence and Duality for Finite Alexander Quandles, v2 PDF](https://hexagonmath.org/pdf/2612.02829v2), including page 5 bibliography. The argument uses duality, Seifert matrices and homomorphism counting; no named Pokulevskii reference or demonstrated orbit-depth dependency. Already screened in PASS-082. The outbound reference display on Hexagon is not a reverse-citation service; absence of an incoming link display cannot be read as zero citations.

## Actual mathematical reuse: stronger chronology for EXT-024

Re-read [Dugongue/MathProofs, pinned Topology.md](https://github.com/Dugongue/MathProofs/blob/7915f9341f76a0e19993b333c1e5f9ec64803d52/ManinGanzHexagonPaths/Topology.md), specifically its introduction and comparison section. It explicitly links our PDF, names Proposition 3.2 and Theorem 4.2, and applies lower normal-closure towers and repeated-difference series, deriving its required pre-center-quotient comparison in the process. The external work claims algorithmic undecidability of stabilization and the realization of all c.e. Turing degrees; it does not merely repeat our theorem. These are already counted under EXT-024 and have not been independently proof-checked here.

PASS-075 established that the [file-creation commit 7915f934](https://github.com/Dugongue/MathProofs/commit/7915f9341f76a0e19993b333c1e5f9ec64803d52) reports author and committer timestamps of 2026-12-12 10:59:19 UTC. With the native timestamp above the interval is 2 h 43 min 44 s. This is a comparison of recorded timestamps, not necessarily time to publicly push the commit or develop the proof. Updated EXT-024 without adding a record. Search for `"quandle" "undecidable stabilization" "Dugongue"` produced no identifiable new second-order user in the returned results. No attribution to other papers from the same corpus by topic alone.

## Bibliographic and backlink checks

- Directly retrieved full aiXiv abstract pages [2612.04320](https://aixiv.online/abs/2612.04320), [2612.05045](https://aixiv.online/abs/2612.05045), [2612.05790](https://aixiv.online/abs/2612.05790). All link to the appropriate Hexagon originals, show Discuss (0), and report no reproductions. Indexing dates 13, 15, 16 Dec respectively already recorded. This is native aiXiv state only. Author page also opened. No new record; same SEC-003 group.
- Direct Delphi GET attempts for /api/v1/get/hexagon/{2612.01373,2612.02112,2612.02511} did not return readable records on this pass. The first remains confirmed by PASS-083, not revoked by access failure. No evidence for a second or third Delphi entry established.
- Recovered already registered [AI Proof Watch assessment](https://aiproofwatch.com/updates/additive-stabilization-bounds-for-quandle-orbit-series-and-group-tower-c17a176a) (16 Dec update, named reference to first preprint) and [MathWorld Quandle](https://mathworld.wolfram.com/Quandle.html) (stated depth estimate and bibliography). AI Proof Watch group-actions and other topic pages syndicate the same item; not additional records. The first preprint is the only one found on those sources in the returned results.
- GitHub native code searches for quoted exact path strings `hexagonmath.org/abs/2612.01373`, `.../2612.02112`, `.../2612.02511`, `aixiv.online/abs/2612.04320`, `.../2612.05045`, `.../2612.05790` with `-user:555tery`: first five zero; last initially rate-limited (429), retried successfully with zero. Extra searches for quoted `hexagonmath.org/pdf/2612.02112` and `hexagonmath.org/pdf/2612.02511` with the same qualifier also returned zero. These are path-specific searches, not the entire GitHub backlink graph.
- Archive identifier collision: [arXiv:2612.01373](https://arxiv.org/abs/2612.01373) is a moiré replica bands paper; [papers.cool entry 2612.02112](https://papers.cool/arxiv/2612.02112) describes generative image-edit localization; arXiv:2612.02511 is an unrelated X(3872) high-energy physics paper (secondary scholarly search records; direct arXiv opens for last two failed). No arXiv citation or DOI may be attached to our Hexagon works on the basis of these numerical matches.
- The previously documented self-reference to the first paper in the Pell paper's reference 21 remains excluded. No external reference is inferred from our own bibliography.

## Discovery query families and limitations

Web searches included archive-qualified exact IDs (`"hexagon:2612.01373v1"` and the two corresponding later IDs), canonical and PDF URL forms, title fragments, `"Pokulevskii" "Hexagon" -site:hexagonmath.org -site:github.com after:2026-12-16`, `site:hexagonmath.org "quandle" after:2026-12-15 -"Pokulevskii"`, `"Pokulevskii" "Hexagon" "quandle" filetype:pdf -site:hexagonmath.org`, platform-qualified name and title queries (ResearchGate, SciRate, bibliographic services, social, blog and archive surfaces), exclusion of known catalogue domains for canonical-link queries, `"free biquandle" "permutation table"`, and `"Pell" "orbit series" "quandle"`. Literature full-text search used `"Pokulevskii" quandle`, `"Additive Stabilization Bounds" OR "Pell-Number Filtrations"`, and `"Biquandles and switch algebras" "Fenn"`. Returned relevant hits were the originals or known groups; visible unrelated literature and matching archive numbers were excluded. Native search and web search coverage is incomplete; there is no complete reverse-citation dataset available here, and not every private, unindexed, or non-English source was reachable. Delphi direct failures noted above. No Undermind on this pass and no independent proof replay.

## Outcome

No new independent external citation or research-use group verified for the three papers. New evidence is their exact native publication timestamps and the recorded 2 h 43 min 44 s interval for EXT-024, not a new mention. Existing evidence groups per paper are five, one, one respectively (SEC-003 shared across all three; five unique groups, only one documented mathematical reuse).

Overall registry unchanged: 78 records, 14 research-use groups / 13 external identifiers; 14 citations/comparisons, 16 reviews, 18 acknowledgments, 11 secondary, 4 related, 1 technical. Updated EXT-024 and SEC-003 and the two compact indices.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
