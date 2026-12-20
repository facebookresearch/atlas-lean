# BOUNDED STRIPS PLANNING with the plan length in unary is NP-complete

The BOUNDED STRIPS PLANNING (plan length in unary) decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BOUNDED STRIPS PLANNING with the plan length in unary belongs to NP](bounded-strips-planning-mem-np.md), and [3SAT reduces to BOUNDED STRIPS PLANNING with the plan length in unary](sat3-dec-poly-many-one-red-bounded-strip.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BOUNDED STRIPS PLANNING (plan length in unary) as a decision problem](bounded-strips-planning-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BOUNDED STRIPS PLANNING with the plan length in unary belongs to NP](bounded-strips-planning-mem-np.md)
- [3SAT reduces to BOUNDED STRIPS PLANNING with the plan length in unary](sat3-dec-poly-many-one-red-bounded-strip.md)
- [3SAT is NP-complete](../boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Bylander, "The computational complexity of propositional STRIPS planning", Artificial Intelligence 69 (1994), 165-204, doi:10.1016/0004-3702(94)90081-7, Section 2.1 (propositional STRIPS planning, PLANMIN) and Theorem 4.2 (3SAT reduces to PLANMIN with bound $k = 2m + n$).
- D. Speck, M. Hecher, D. Gnad, J. K. Fichte, and A. B. Corrêa, "Counting and reasoning with plans", Proceedings of the AAAI Conference on Artificial Intelligence 39 (2025), doi:10.1609/aaai.v39i25.34871; extended version arXiv:2502.00145, Section 2 (bounded plan existence with a polynomially bounded plan length is NP-complete, Bylander 1994).
