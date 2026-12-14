# Weighted feedback arc set on tournaments

Fix a finite set of vertices and a real lower bound $b$. Assign nonnegative weights to the two orientations of each distinct pair, with the two weights summing to a number between $b$ and $1$. The weighted feedback arc set problem asks for a strict total order minimizing the sum of weights from each later vertex to each earlier vertex.

## Idea

Ranking players after a round-robin tournament, or aggregating several rankings into one, both ask for an order that disagrees with as little pairwise evidence as possible. Kenyon-Mathieu and Schudy phrase both as one weighted problem, with a positive lower bound $b\in(0,1]$ keeping every pair informative in their setting. For a nonempty list of input rankings, one can use the fraction of rankings that place $x$ before $y$ as $w_{xy}$. Their polynomial-time approximation scheme (Theorem 1) is not stated here. For the decision problem on unweighted tournaments, see [LINEAR ORDERING (TOURNAMENTS) is NP-complete](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/linear-ordering-of-tournaments/linear-ordering-tournament-np-complete.md); for the voting-rule objective, see the [Kemeny score](../../voting-rules-and-majority-relations/voting-rules/kemeny-score.md).

## Statements

- [Weighted feedback arc set on tournaments](weighted-feedback-arc-set-tournament.md)

## Sources

- C. Kenyon-Mathieu and W. Schudy, "How to Rank with Few Errors: A PTAS for Weighted Feedback Arc Set on Tournaments", in *Proceedings of the 39th Annual ACM Symposium on Theory of Computing* (STOC 2007), ACM, 2007, <https://doi.org/10.1145/1250790.1250806>; camera-ready copy, on C. Mathieu's Brown page: <http://static.cs.brown.edu/people/claire/stoc07.pdf>.
