# Exact learning with unrestricted labels

Fix any sample sequence in a finite input
domain and let $J$ be the set of distinct inputs it contains. A learner receives those
inputs and their Boolean labels. Against a uniformly random Boolean target, any deterministic
learner recovers the whole table with probability at most $2^{-|J^{\mathsf c}|}$. There is a
single learner attaining equality for every sample sequence: it keeps the observed labels and
uses a fixed label elsewhere. Consequently, for any finite uniform choice of sample sequence,
some fixed target has success probability at most the average of this bound. On $n$-bit
inputs the domain has $2^n$ points.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 3.33, p. 89, asks for exact learning of an arbitrary Boolean-cube target from random examples. The optimal conditional success probability for a fixed sample sequence and a uniformly random table on an arbitrary finite input domain is proved here.
