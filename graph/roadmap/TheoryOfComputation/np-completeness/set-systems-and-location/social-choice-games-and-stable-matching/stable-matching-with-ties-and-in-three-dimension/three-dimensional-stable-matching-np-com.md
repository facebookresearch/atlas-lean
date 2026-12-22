# THREE-DIMENSIONAL STABLE MATCHING is NP-complete

The THREE-DIMENSIONAL STABLE MATCHING decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: three disjoint sets `A` (women), `B` (men) and `D` (dogs) with `|A| = |B| = |D| = n`; every woman `a ∈ A` has a strict total order over the pairs `B × D`, every man over `A × D`, and every dog over `A × B`. A family is a triple `abd` with `a ∈ A`, `b ∈ B`, `d ∈ D`; a marriage is a set of `n` pairwise disjoint families, so that every agent lies in exactly one family. A triple `abd` is unstable for a marriage `M` if `a`, `b` and `d` each strictly prefer the triple `abd` to their assigned family in `M`: `a` prefers `bd` to its partners in `M`, `b` prefers `ad` to its partners, and `d` prefers `ab` to its partners. Question: is there a stable marriage, i.e., a marriage with no unstable triple?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [THREE-DIMENSIONAL STABLE MATCHING belongs to NP](three-dimensional-stable-matching-mem-np.md), and [SAT reduces to THREE-DIMENSIONAL STABLE MATCHING](sat-dec-poly-many-one-red-three-dimensio.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The THREE-DIMENSIONAL STABLE MATCHING decision problem](three-dimensional-stable-matching-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [THREE-DIMENSIONAL STABLE MATCHING belongs to NP](three-dimensional-stable-matching-mem-np.md)
- [SAT reduces to THREE-DIMENSIONAL STABLE MATCHING](sat-dec-poly-many-one-red-three-dimensio.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. Ng and D. S. Hirschberg, "Three-dimensional stable matching problems", SIAM Journal on Discrete Mathematics 4 (1991), 245-252, doi:10.1137/0404023.
- problem definition as restated by R. Ostrovsky and W. Rosenbaum, "It's not easy being three: the approximability of three-dimensional stable matching problems", arXiv:1412.1130 (2014), Section 2.1.
