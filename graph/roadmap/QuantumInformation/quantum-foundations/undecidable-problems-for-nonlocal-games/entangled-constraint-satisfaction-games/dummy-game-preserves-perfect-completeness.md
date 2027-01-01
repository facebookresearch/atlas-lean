# Dummy clauses preserve synchronous quantum value one

Let $B$ be a Boolean constraint system as in the definition of the ordered dummy clause–variable game. Its ordinary constraint–variable game samples a clause uniformly, then a variable uniformly from that clause's context. The first player returns a satisfying assignment for the clause and the second returns a bit for the sampled variable; they win when the bit agrees with the assignment. For either game, the synchronous quantum value is the supremum of the winning probability over families of projection-valued measurements, one per question, on a common nonzero finite-dimensional complex Hilbert space. Each measurement has mutually orthogonal projections indexed by the allowed answers and summing to the identity. For questions $u,v$ and answers $a,b$, the joint probability is $\operatorname{tr}(P_u^aP_v^b)$, with normalized trace. If the ordinary constraint–variable game of $B$ has synchronous quantum value $1$, then the ordered $(J,R)$-dummy clause–variable game of $B$ also has synchronous quantum value $1$ for every pair of positive integers $J,R$.

## Depends on

- [Constraint system games and entangled constraint satisfaction problems](constraint-system-games-and-entangled-csps.md)
- [The ordered dummy clause–variable game](dummy-clause-variable-game.md)
- [Synchronous two-prover games](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-provers-and-the-halting-problem/synchronous-two-prover-games.md)

## Proof depends on

None.

## Sources

- E. Culf, K. Mastel, C. Paddock, and T. Spirig, "The quantum smooth label cover problem is undecidable", ICALP 2026, LIPIcs 374, article 71, doi:10.4230/LIPIcs.ICALP.2026.71; arXiv:2510.03477v3, Section 3.1, Lemma 12, completeness part, pp. 13–14.
