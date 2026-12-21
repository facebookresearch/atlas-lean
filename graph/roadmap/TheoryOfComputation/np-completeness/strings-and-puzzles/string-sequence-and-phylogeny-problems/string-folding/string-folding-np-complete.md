# STRING FOLDING is NP-complete

The STRING FOLDING decision problem in dimension `3` (foldings into the cubic lattice `ℤ³`) lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a finite string `s` of natural-number symbols (its alphabet is the set of symbols in `s`) and a positive integer `K`; no alphabet is part of the input. Question: is there a folding of `s` in the cubic lattice `ℤ³`, i.e., a mapping of the **positions** of `s` into `ℤ³` that is injective, so that no site is occupied by more than one position, and sends consecutive positions of `s` to adjacent lattice sites, with at least `K` pairs of equal symbols that lie at adjacent lattice sites, excluding pairs that are adjacent in `s`?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STRING FOLDING (cubic lattice) belongs to NP](string-folding-mem-np.md), and [SAT reduces to STRING FOLDING (cubic lattice)](sat-dec-poly-many-one-red-string-folding.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The STRING FOLDING decision problem](string-folding-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STRING FOLDING (cubic lattice) belongs to NP](string-folding-mem-np.md)
- [SAT reduces to STRING FOLDING (cubic lattice)](sat-dec-poly-many-one-red-string-folding.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Paterson and T. Przytycka, "On the complexity of string folding", Discrete Applied Mathematics 71 (1996), 217-230, doi:10.1016/S0166-218X(96)00065-0.
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MAXIMUM STRING FOLDING (decision version).
