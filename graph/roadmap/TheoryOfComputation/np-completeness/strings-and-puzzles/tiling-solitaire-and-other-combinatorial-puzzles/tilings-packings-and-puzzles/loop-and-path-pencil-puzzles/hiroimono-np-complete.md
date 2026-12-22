# HIROIMONO (GOISHI HIROI) is NP-complete

The decision problem HIROIMONO (GOISHI HIROI) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HIROIMONO (Goishi Hiroi) belongs to NP](hiroimono-mem-np.md), and [3SAT reduces to HIROIMONO (Goishi Hiroi)](sat3-dec-poly-many-one-red-hiroimono.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Hiroimono Dec](hiroimono-dec.md)
- [NP-complete decision problems](../../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HIROIMONO (Goishi Hiroi) belongs to NP](hiroimono-mem-np.md)
- [3SAT reduces to HIROIMONO (Goishi Hiroi)](sat3-dec-poly-many-one-red-hiroimono.md)
- [3SAT is NP-complete](../../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Andersson, "HIROIMONO is NP-complete", BRICS Report Series RS-07-1, University of Aarhus (2007), doi:10.7146/brics.v14i1.21924, Definition 1 and Theorem 1 (conference version: Fun with Algorithms (FUN 2007), Lecture Notes in Computer Science 4475 (2007), 30-39, doi:10.1007/978-3-540-72914-3_5).
