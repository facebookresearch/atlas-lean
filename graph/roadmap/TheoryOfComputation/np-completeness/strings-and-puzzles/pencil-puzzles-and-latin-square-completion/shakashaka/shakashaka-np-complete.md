# SHAKASHAKA is NP-complete

The SHAKASHAKA decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SHAKASHAKA belongs to NP](shakashaka-mem-np.md), and [SAT reduces to SHAKASHAKA](sat-dec-poly-many-one-red-shakashaka.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The SHAKASHAKA decision problem](shakashaka-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SHAKASHAKA belongs to NP](shakashaka-mem-np.md)
- [SAT reduces to SHAKASHAKA](sat-dec-poly-many-one-red-shakashaka.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. D. Demaine, Y. Okamoto, R. Uehara and Y. Uno, "Computational complexity and an integer programming model of Shakashaka", IEICE Transactions on Fundamentals of Electronics, Communications and Computer Sciences E97-A(6) (2014), 1213-1219, doi:10.1587/transfun.E97.A.1213 (conference version: 25th Canadian Conference on Computational Geometry, CCCG 2013), Section 2 (definition) and Theorem 1.
