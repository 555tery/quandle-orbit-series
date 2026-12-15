# Maintenance protocol

1. Search GitHub code, issues/PRs/comments, and commits for `555tery`, `quandle-orbit-series`, `Pokulevskii` and other transliterations, theorem identifiers, exact issue/comment links, pinned commits, and registry identifiers (e.g. C-58).
2. Search known external repositories for recent changes. Read the actual source, not only its search snippet. Record first observed date and external publication date when available; pin immutable links.
3. For a new source, assign the next EXT ID; keep related documents or later revisions under the same entry. Separate self-posts, mirrors, software contributions, topic matches and unverified leads. Do not infer attribution from similarity.
4. For source changes, preserve historic links and add the new revision. Correct misclassifications transparently. Only report formal verification at the level actually documented; note whether replay was performed independently.
5. Update the last-checked date and append a search-log entry even when there are no new confirmed references.

## Working with the split index

- Maintain `EXTERNAL_MENTIONS.md` as navigation only. Add a linked row and update the counts when introducing a new stable ID; never reuse IDs.
- Put the complete evidence and caveats in the corresponding `external-mentions/ID.md`. Update an existing file for further evidence from the same group, rather than counting it again.
- Keep repeated commit evidence in `COMMIT_EVIDENCE.md` and dated search passes in `SEARCH_LOG.md`.
- Preserve source links and historical notes; differentiate new observations from verification and priority claims.

[Back to external mentions index](../EXTERNAL_MENTIONS.md)
