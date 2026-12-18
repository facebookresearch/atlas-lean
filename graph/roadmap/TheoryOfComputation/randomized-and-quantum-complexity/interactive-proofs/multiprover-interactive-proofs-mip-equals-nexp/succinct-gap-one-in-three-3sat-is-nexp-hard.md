# Succinct gap 1-in-3-SAT is $\mathrm{NEXP}$-hard

A well-formed succinct 3SAT descriptor $(n,C)$, read with 1-in-3-SAT clause semantics, uses an $n$-bit clause index: the polynomial-size circuit $C$ outputs the three signed variable indices of the indexed clause, thereby describing $2^n$ clauses. Let $\operatorname{val}(n,C)$ be the largest fraction of those clauses that one assignment satisfies. There is a constant $\rho\in(0,1)$ such that it is $\mathrm{NEXP}$-hard to distinguish descriptors with value one from descriptors with value at most $\rho$. Hardness already holds when every described literal is positive.

## Expansion

Add a planned proof prerequisite for the local gap-preserving reduction to positive 1-in-3-SAT. It should specialize Khanna–Sudan–Trevisan–Williamson's perfect-implementation construction to the positive exact-one-of-three predicate. Section 2 applies constraints to ordered tuples of variables, and the reduction in Section 3.2 replaces each constraint by a constant-size implementation with fresh local auxiliary variables. Together with Section 5.3, Corollary 5.13 and Theorem 5.14, this removes negations while preserving satisfiability, a constant gap at one, distinct variables within each clause and local clause indexing. The decision reduction linked under Informally uses records none of the gap or locality clauses.

## Depends on

- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [Well-formed succinct 3SAT descriptors](../../../completeness-other-classes/succinct-3sat/s3-well-formed.md)
- [Well-formed 1-in-3-SAT instances](../../../np-completeness/satisfiability/1-in-3-sat/well-formed.md)
- [Feasible 1-in-3-SAT instances](../../../np-completeness/satisfiability/1-in-3-sat/one-in-three-sat-feasible.md)
- [POSITIVE ONE-IN-THREE 3SAT as a decision problem](../../../np-completeness/satisfiability/satisfiability-variants/positive-one-in-three-sat-dec.md)

## Proof depends on

- [Succinct gap 3SAT is $\mathrm{NEXP}$-hard](succinct-gap-3sat-is-nexp-hard.md)

## Informally uses

- [3SAT reduces to 1-in-3-SAT](../../../np-completeness/satisfiability/1-in-3-sat/sat3-dec-poly-many-one-red-one-in-three.md)

## Sources

- T. Ito, H. Kobayashi, and K. Matsumoto, “Oracularization and Two-Prover One-Round Interactive Proofs against Nonlocal Strategies”, *Proceedings of the 24th Annual IEEE Conference on Computational Complexity*, pp. 217–228, 2009, Section 1.2 (the paragraph after Theorem 2) and the proof of Theorem 9, [https://doi.org/10.1109/CCC.2009.22](https://doi.org/10.1109/CCC.2009.22).
- S. Khanna, M. Sudan, L. Trevisan, and D. P. Williamson, “The approximability of constraint satisfaction problems”, *SIAM Journal on Computing* 30(6):1863–1920, 2001, Section 2, Definitions 3.1–3.2, Section 3.2, Section 5.3, Corollary 5.13 and Theorem 5.14, [https://people.csail.mit.edu/madhu/papers/2001/kstw.pdf](https://people.csail.mit.edu/madhu/papers/2001/kstw.pdf).
