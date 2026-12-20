# Weighted feedback arc set on tournaments

Given nonnegative weights on the two orientations of every pair of items whose sum lies between a fixed $b \in (0, 1]$ and $1$, the weighted feedback arc set problem on tournaments asks for a total order minimizing the total weight of the pairs it orders against their weight; Kemeny–Young rank aggregation is the case where $w_{xy}$ is the fraction of input rankings placing $x$ before $y$.

## Idea

Ranking players after a round-robin tournament, or aggregating several rankings into one, both ask for an order that disagrees with as little pairwise evidence as possible. Kenyon-Mathieu and Schudy phrase both as one weighted problem, where the lower bound $b$ on $w_{xy} + w_{yx}$ keeps every pair informative. Their polynomial-time approximation scheme (Theorem 1) is not stated here. For the decision problem on unweighted tournaments, see [LINEAR ORDERING (TOURNAMENTS) is NP-complete](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/width-parameters-linear-layouts-and-grid-embeddings/linear-ordering-of-tournaments/linear-ordering-tournament-np-complete.md); for the voting-rule objective, see the [Kemeny score](../../voting-rules-and-majority-relations/voting-rules/kemeny-score.md).

## Statements

- [Weighted feedback arc set on tournaments](weighted-feedback-arc-set-tournament.md)

## Sources

- C. Kenyon-Mathieu and W. Schudy, "How to Rank with Few Errors: A PTAS for Weighted Feedback Arc Set on Tournaments", in *Proceedings of the 39th Annual ACM Symposium on Theory of Computing* (STOC 2007), ACM, 2007, <https://doi.org/10.1145/1250790.1250806>; camera-ready copy, on C. Mathieu's Brown page: <http://static.cs.brown.edu/people/claire/stoc07.pdf>.
