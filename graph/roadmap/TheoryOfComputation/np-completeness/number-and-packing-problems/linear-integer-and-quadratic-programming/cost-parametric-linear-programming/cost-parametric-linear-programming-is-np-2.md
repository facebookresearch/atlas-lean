# COST-PARAMETRIC LINEAR PROGRAMMING is NP-complete

The decision problem [COST-PARAMETRIC LINEAR PROGRAMMING](cost-parametric-linear-programming-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COST-PARAMETRIC LINEAR PROGRAMMING belongs to NP](cost-parametric-linear-programming-mem-n.md), and [3SAT reduces to COST-PARAMETRIC LINEAR PROGRAMMING](sat3-dec-poly-many-one-red-cost-parametr.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Cost Parametric Linear Programming Dec](cost-parametric-linear-programming-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COST-PARAMETRIC LINEAR PROGRAMMING belongs to NP](cost-parametric-linear-programming-mem-n.md)
- [3SAT reduces to COST-PARAMETRIC LINEAR PROGRAMMING](sat3-dec-poly-many-one-red-cost-parametr.md)
- [3SAT is NP-complete](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP3] COST-PARAMETRIC LINEAR PROGRAMMING, p. 245, crediting R. G. Jeroslow, "Bracketing discrete problems by two problems of linear optimization", Proceedings of the First Symposium on Operations Research (Heidelberg), Verlag Anton Hain, Meisenheim (1976), 205-216 (transformation from 3SAT).
