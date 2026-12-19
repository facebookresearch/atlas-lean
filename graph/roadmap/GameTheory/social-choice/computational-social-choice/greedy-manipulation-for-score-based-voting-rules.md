# Greedy manipulation for score-based voting rules

Consider a voting rule given by a score function $S(P, i)$ of a preference profile $P$ and candidate $i$,
computable in polynomial time, where the winner is a candidate of best score, and which is monotone: whenever,
in a profile $P'$, candidate $i$ is ranked above a subset of the candidates it is ranked above in $P$, the score
of $i$ in $P'$ is no better than in $P$. Then the following greedy algorithm decides in polynomial time whether
a single manipulator can make a given candidate $c$ win, and constructs such a vote when one exists: place $c$
first, then repeatedly place next any remaining candidate whose placement in that slot does not make it beat
$c$, and fail if no remaining candidate can be placed.

## Expansion

- Statement prerequisite: Specify polynomial-time score evaluation in terms of the encoded election input length and a score representation that permits the algorithm's exact comparisons in polynomial time.
- Proof prerequisite: Establish the quadratic score-evaluation bound in the corollary to Theorem 1 (p. 230). With $n$ candidates, there are at most $n$ rounds and at most $n$ score evaluations per round. Justify why each next-slot trial can use one completed ballot: monotonicity makes the scores of the trial candidate and the first-ranked target independent of the order of the unfilled suffix.

## Depends on

- [Ranked-ballot voting rule](ranked-ballot-voting-rule.md)
- [Monotone score representation of a voting rule](monotone-score-representation.md)
- [Greedy-Manipulation](../manipulating-an-election/greedy-manipulation.md)

## Proof depends on

- [Bartholdi–Tovey–Trick, Theorem 1](../manipulating-an-election/greedy-manipulation-is-some-iff-real.md)
- [Soundness](../manipulating-an-election/greedy-manipulation-sound.md)

## Sources

- J. J. Bartholdi III, C. A. Tovey and M. A. Trick, *The computational difficulty of manipulating an election*, Soc. Choice Welf. 6 (1989) 227–241, Theorem 1, its corollary and the Greedy-Manipulation algorithm. <http://www.cs.cmu.edu/~arielpro/15896s15/docs/BTT89.pdf>
