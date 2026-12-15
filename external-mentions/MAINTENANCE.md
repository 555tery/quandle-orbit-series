# Maintenance protocol

1. Search GitHub code, issues/PRs/comments, and commits for `555tery`, `quandle-orbit-series`, `Pokulevskii` and other transliterations, theorem identifiers, exact issue/comment links, pinned commits, and registry identifiers (e.g. C-58).
2. Search known external repositories for recent changes. Read the actual source, not only its search snippet. Record first observed date and external publication date when available; pin immutable links.
3. For a new source, assign the next unused stable ID (EXT for mathematical source records, REV for review/correction records, SEC/REL/TECH as appropriate). Keep related documents or later revisions under the same entry. Prefix is not classification; use the index sections below. Separate self-posts, mirrors, software contributions, topic matches and unverified leads. Do not infer attribution from similarity.
4. For source changes, preserve historic links and add the new revision. Correct misclassifications transparently. Only report formal verification at the level actually documented; note whether replay was performed independently.
5. Update the last-checked date and append a search-log entry even when there are no new confirmed references.

## Working with the split index

- Maintain `EXTERNAL_MENTIONS.md` as navigation only. Add a linked row and update the counts when introducing a new stable ID; never reuse IDs.
- Put the complete evidence and caveats in the corresponding `external-mentions/ID.md`. Update an existing file for further evidence from the same group, rather than counting it again.
- Keep repeated commit evidence in `COMMIT_EVIDENCE.md` and dated search passes in `SEARCH_LOG.md`.
- Preserve source links and historical notes; differentiate new observations from verification and priority claims.

## Classification and headline metric (2026-12-16)

1. **Research impact (primary):** require explicit evidence that an external investigator uses our mathematical result, method, construction, code or witness as a basis for further mathematical work, or derives a new result from it. State which ingredient was used and what new result or investigation it enabled. Conditional and AI-assisted claims may qualify as documented use, not as certified correct mathematics.
2. **Citations / comparisons / priority:** references, bibliography, numerical benchmark comparisons, novelty corrections, or mentions of our research activity without demonstrated reuse. Never infer dependence merely because a bound is surpassed.
3. **External review of our work:** proof audits, independent replay, alternative verification implementations, statement/scope reviews. Checking the same theorem or producing a shorter proof alone is not downstream use. Where a reviewer both checks and develops new mathematics, require the specific dependency before promoting the group to primary.
4. **Acknowledgments of our contributions:** candidate-proof credits, review acknowledgments, corrections of other authors' proposals, literature pointers and promised incorporation. Do not promote a promised citation or a proposal withdrawal alone to research impact.
5. **Secondary indexing / related / technical:** retain existing SEC, REL and TECH classifications; exclude them from primary metrics.

Assign each evidence record to exactly one category according to its strongest documented qualifying contribution. Preserve its ID and path when moving it; never duplicate a group to inflate counts. The index is the canonical category assignment. Historic EXT/REV counts in the search log remain valid for their snapshots, not the new headline metric. Count distinct external identifiers separately from record groups; do not equate accounts with independent teams. Prioritize searches for downstream use and extensions, then genuine scholarly citations; record reviews separately rather than treating them as the main output.

[Back to external mentions index](../EXTERNAL_MENTIONS.md)
