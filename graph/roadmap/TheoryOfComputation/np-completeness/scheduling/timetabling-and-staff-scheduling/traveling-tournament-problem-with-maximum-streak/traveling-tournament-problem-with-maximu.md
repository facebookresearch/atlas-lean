# TRAVELING TOURNAMENT PROBLEM with maximum streak 3 is NP-complete

The decision problem [TRAVELING TOURNAMENT PROBLEM with maximum streak 3](traveling-tournament-three-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction. An instance gives an even number $n \ge 2$ of teams, an $n \times n$ matrix $D$ of distances between their home venues (symmetric, zero diagonal, triangle inequality; distinct teams may be at distance 0) and an integer $K$; the question is whether there is a double round robin schedule (every two teams play twice, once at each of their venues, and each team plays one match per round) in which no team plays more than 3 consecutive home or more than 3 consecutive away matches and no team plays the same opponent in two consecutive rounds, with total travel distance at most $K$.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TRAVELING TOURNAMENT PROBLEM with maximum streak 3 belongs to NP](traveling-tournament-three-mem-np.md), and [3SAT reduces to TRAVELING TOURNAMENT PROBLEM with maximum streak 3](sat3-dec-poly-many-one-red-traveling-tou.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Traveling Tournament Three Dec](traveling-tournament-three-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TRAVELING TOURNAMENT PROBLEM with maximum streak 3 belongs to NP](traveling-tournament-three-mem-np.md)
- [3SAT reduces to TRAVELING TOURNAMENT PROBLEM with maximum streak 3](sat3-dec-poly-many-one-red-traveling-tou.md)
- [3SAT is NP-complete](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. Thielen and S. Westphal, "Complexity of the traveling tournament problem", Theoretical Computer Science 412(4-5) (2011), 345-351, doi:10.1016/j.tcs.2010.10.001.
- D. Chatterjee, "Complexity of traveling tournament problem with trip length more than three", arXiv:2110.02300 (2021), Definition 1.1 (the decision version TTP-k, as restated there).
