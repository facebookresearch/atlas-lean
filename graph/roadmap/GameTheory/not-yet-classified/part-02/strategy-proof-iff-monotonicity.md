# Strategy-proofness and monotonicity

A resolute rule on all profiles of strict rankings
is strategy-proof exactly when, whenever one voter changes the outcome by changing their ballot,
the original ballot ranks the original winner higher and the new ballot ranks the new winner
higher. With finitely many voters these conditions are equivalent to Maskin monotonicity: the
winner stays the same whenever every voter preserves all of its comparisons against alternatives
that voter originally ranked below it. No restriction on the range of the rule is required.
This restates `isStrategyProof_iff_monotone`, with the finite-voter equivalence stated between
single-voter and Maskin monotonicity.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §13.8, Definition 13.8.1 and Lemma 13.8.2 (not read; unverified), for winner preservation in a special case; the full equivalences are proved here.
