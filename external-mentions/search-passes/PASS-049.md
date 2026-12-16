# PASS-049 — rigid biquandles, skew-brace counterexamples and de Bruijn attribution

Date: 2026-12-16. Type: Search.

## Preparation

Read current EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md, PASS-048, PASS-044, PASS-038, EXT-029, EXT-032, EXT-034, EXT-019 and EXT-017. Baseline 72 records, 14 primary research-use groups / 13 external identifiers. Shifted from repeated Behrend searches to rigid and free biquandles, skew braces, Kása's conjectures and factorial sequence exceptions.

## Public web

Queries submitted:
- "555tery" "biquandle" rigid automorphism
- "Pokulevskii" "skew brace" nilpotent
- "Pokulevskii" "de Bruijn" Hamiltonian
- "555tery" "A081556" factorial
- "free biquandle" "associated quandle" 2026 (60 days)
- "arbitrarily large" "rigid" "biquandles" 2026 (60 days)
- "555tery" "Kása" OR "Kasa" graph
- "Покулевский" квандлы биквандлы
- "Hamiltonian packings with prescribed symmetry in de Bruijn graphs" "Pokulevskii"
- "arbitrarily-large-rigid-biquandles" -site:github.com
- "free-biquandle-associated-quandle" -site:github.com
- "skew-brace-stable-left-series-ideal" -site:github.com
- "A081556" "2^t" "52"

Returned mostly original literature and unrelated surname/term matches. The 2025 [Dibiquandle coloring invariants for dichromatic links and associated di(bi)quandles](https://doi.org/10.1016/j.topol.2025.109358) studies free dibiquandles, their presentations and associated diquandles, and predates our November 2026 work; no new attribution established by the inspected publication page. Pith and other catalogues display the original Bardakov–Nasybullov–Singh paper, not a new citation of our solution. Sequence Machine returned an A081556 listing among other sequences; no evidence of our infinite family in returned snippet. Direct opening of Lyson's Zenodo record 23717476 failed; the actual revised manuscript and its bibliography could not be checked there. No comprehensive coverage of scientific databases inferred.

## GitHub discovery

Code searches, cap 25: "rigid biquandles" (2, own); "free biquandle" "free quandle" (6, own); "7133020289" (25, capped and numeric noise); "7187797953" (13, noise and own); "7193083521" (23, noise and own); "7288146050" (408 timeout). No new external attribution in returned source hits.

Repository searches, cap 25: biquandle in:name,description pushed:>=2026-11-20 (0); "skew braces" in:readme pushed:>=2026-12-10 (6); "Kása" "de Bruijn" in:readme (2); "A081556" in:readme (0). The skew-brace results include our own repository, the Silva fork, GAP YangBaxter, previously screened tetrahedral-skew-braces, a topology RSS catalogue and an RH corpus.

Read README files of gap-packages/YangBaxter (blob 3aba9f6b115444319407d1acae40ae56c27acbbc), tobias-weiss-ai-xr/riemann-research (fb4dc72c5e5e2385bcb73a52b85f306bdd296761), polyidoit/Arxiv-TQFT (ecefc295e8fdf8834b358796863340cf77adc3d0), NickelRamQc94/ecosystem-index-nexus (e40ff40716881ce51cb7a6450b678b135d012b5f), and justinlyson/Research. The GAP package provides a skew-brace database, not an explicit attribution in its README. The corpus and RSS hits reference other brace literature; NickelRamQc94 hit mixes unrelated Kasa and de Bruijn–Newman references. No direct matching 555tery or Pokulevskii text found in returned README contents. Large source files were screened for literal matches, not mathematical proof audited.

## De Bruijn prescribed symmetry: EXT-019

Read Justin Lyson's repository README and [kasa-debruijn/README.md](https://github.com/justinlyson/Research/blob/f0c3c8fbc5c41f50dc8acc59738bf3cb77424bde/kasa-debruijn/README.md) at current main f0c3c8fbc5c41f50dc8acc59738bf3cb77424bde (committer date 2026-10-29T02:23:39Z). The source documents a constructor and separate verifier exporting q-1 arc-disjoint Hamiltonian cycles in the de Bruijn graph with prescribed permutation fixing 0 and cycling other symbols; it specifies q>2,k>=2 and representation limits. It describes finite small-alphabet initialization and general even/odd induction; it does not claim Lean verification of the Python runtime. The current public code revision predates our later acknowledged review. Neither README explicitly identifies our finite-field argument. The actual manuscript is separately distributed via Zenodo, which was inaccessible in this pass. No evidence to establish whether the promised literature additions or special-case argument were incorporated in a later manuscript. Retain EXT-019 as acknowledgment.

## Direct proposal diffs and authorship reconciliation

Retrieved current PR metadata and changed-file listings for five source threads in lefttosolve2/open-math-agents. All five are open and unmerged at the observed snapshot. The author and head SHA were checked, rather than inferring authorship from an attribution line.

- [PR 89769](https://github.com/lefttosolve2/open-math-agents/pull/89769), author 555tery, head 33222de85eb5ba6585eda69b0d8b688b0ce096fc; proposed arbitrarily-large-rigid-biquandles.json explicitly describes our elementary construction for order m+6 for odd m>=3, acknowledges Tsang, and names 555tery as proposer. Self-authored proposal; prior external review is already EXT-029, not another citation.
- [PR 89784](https://github.com/lefttosolve2/open-math-agents/pull/89784), author 555tery, head c1dd34c7cb1d921a7e20888de18525016321480c; proposed skew-brace-stable-left-series-ideal.json cites our order-96 counterexample and unipotent action on F2^2. Self-authored proposal; external reviews already EXT-032.
- [PR 89705](https://github.com/lefttosolve2/open-math-agents/pull/89705), author 555tery, head 7ad3c49491f8b12768910cf6e7332315e34b884c; proposed free-biquandle-associated-quandle.json cites our universal-property argument. Self-authored proposal; external review already EXT-034.
- [PR 157329](https://github.com/lefttosolve2/open-math-agents/pull/157329), author justinlyson, head 59070f9db88fa173ef55be52d1aeee5809864323; current returned diff of kasa-de-bruijn-hamiltonian-cycles.json contains no matching added name, handle, paired successor or primitive companion wording. Existing acknowledgment remains EXT-019.
- [PR 135401](https://github.com/lefttosolve2/open-math-agents/pull/135401), author TKainZero, head 82dd487447f27aaea9cf7393bdd08749fed7f0f0; returned oeis-a081556.json diff contains no matching added name/handle. Existing external review EXT-017 is not a new independent attribution.

Diff inspection does not exhaust all review comments, linked archives or later manuscript versions. No proof replay or new formalization performed.

## Outcome

No confirmed new external citation, research-use group, or reclassification. Counts unchanged: 14 primary groups / 13 identifiers, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. One code-search timeout, capped numerical searches, inaccessible Zenodo manuscript, limited bibliographic coverage. Self-authored proposal attributions are explicitly excluded. No independent mathematical or computational replay.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
