# Greedy-Manipulation

**Greedy-Manipulation** (Bartholdi, Tovey and Trick). `enum` lists the candidates and fixes
the scan order (for the correctness theorem it must list every candidate exactly once, so the
candidate type is finite); `p` is the target and `score r a` the score of `a` when the
manipulator casts
`r`. The target is placed first and its score is read once, on `p :: enum.erase p`. Returns the
manipulator's ballot, best first, or `none`.
