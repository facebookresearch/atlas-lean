# Bounded merge-width: bounded expansion and twin-width classes, and bounded flip-width

For classes of nonempty finite simple graphs, either bounded twin-width or bounded expansion implies bounded merge-width. Bounded merge-width in turn implies bounded flip-width and is preserved by each fixed one-dimensional first-order interpretation of adjacency on the same vertex set. In the last assertion, a formula $\varphi(x,y)$ joins distinct $u,v$ exactly when $\varphi(u,v)\lor\varphi(v,u)$ holds in the input graph.

The two hypotheses are alternatives: a class need not have both bounded twin-width and bounded expansion. The [bounded merge-width relations](bounded-merge-width-relations/README.md) give the estimates for each implication and the proof of interpretation closure. Together the four results below give the assertion.

## Depends on

- [Twin-width and bounded expansion](bounded-flip-width-contains-bounded-expansion-and-twin-width.md)
- [Merge-width](merge-width.md)
- [Flip-width](flip-width.md)
- [First-order interpretations of graph classes](first-order-transduction-of-graph-classes.md)

## Proof depends on

- [Bounded twin-width implies bounded merge-width](bounded-merge-width-relations/twin-width-to-merge-width.md)
- [Bounded expansion implies bounded merge-width](bounded-merge-width-relations/bounded-expansion-to-merge-width.md)
- [Bounded merge-width implies bounded flip-width](bounded-merge-width-relations/merge-width-to-flip-width.md)
- [First-order interpretations preserve bounded merge-width](bounded-merge-width-relations/first-order-interpretations.md)

## Sources

- Jan Dreier and Szymon Toruńczyk, [“Merge-width and First-Order Model Checking,” STOC 2025](https://doi.org/10.1145/3717823.3718259), pp. 1944–1955. [Full version, arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Theorems 1.4, 1.6, 1.7 and 1.12, with proofs in Sections 7.1, 7.2, 7.3 and 6, respectively.
