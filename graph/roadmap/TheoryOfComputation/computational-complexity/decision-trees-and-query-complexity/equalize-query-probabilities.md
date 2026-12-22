# Equal revealment by symmetrization

Consider an exact randomized decision tree for a
Boolean function on a finite nonempty set of variables, invariant under a finite transitive
permutation group on its variables. Relabel
the tree by an independently sampled uniform group element. It still computes the function on
every input. For identically distributed independent input bits, the probability of reading any
given coordinate is the original sum of reading probabilities divided by the variable count.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, The discussion after Example 8.65, p. 231, describes equalizing revealments. Exercise 8.37(a), p. 241, asks for an exact tree preserving mean cost with equal coordinate-query probabilities and suggests randomizing over symmetries. The finite transitive-group relabeling and the stated binary-input probabilities are proved here.
