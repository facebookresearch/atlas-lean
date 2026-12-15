# Succinct gap 1-in-3-SAT is $\mathrm{NEXP}$-hard

A well-formed succinct 1-in-3-SAT descriptor $(n,C)$ uses an $n$-bit clause index: the polynomial-size circuit $C$ outputs the three signed variable indices of the indexed clause, thereby describing $2^n$ clauses. Let $\operatorname{val}(n,C)$ be the largest fraction of those clauses that one assignment satisfies. There is a constant $\rho\in(0,1)$ such that it is $\mathrm{NEXP}$-hard to distinguish descriptors with value one from descriptors with value at most $\rho$.

## Expansion

Add a planned proof prerequisite for the local gap-preserving reduction to 1-in-3-SAT. It should specialize Khanna–Sudan–Trevisan–Williamson's perfect-implementation construction to the exact-one-of-three predicate, recording the constant-size clause replacement, fresh local auxiliary variables, preservation of satisfiability, constant loss in a gap at one and local clause indexing. The relevant source path is their Definitions 3.1–3.2, the reduction in Section 3.2, and Section 5.3, especially Corollary 5.13 and Theorem 5.14. The decision reduction linked under Informally uses records none of the gap or locality clauses.

## Depends on

- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [Well-formed 1-in-3-SAT instances](../../../np-completeness/satisfiability/1-in-3-sat/well-formed.md)
- [Feasible 1-in-3-SAT instances](../../../np-completeness/satisfiability/1-in-3-sat/one-in-three-sat-feasible.md)

## Proof depends on

- [Succinct gap 3SAT is $\mathrm{NEXP}$-hard](succinct-gap-3sat-is-nexp-hard.md)

## Informally uses

- [3SAT reduces to 1-in-3-SAT](../../../np-completeness/satisfiability/1-in-3-sat/sat3-dec-poly-many-one-red-one-in-three.md)

## Sources

- T. Ito, H. Kobayashi, and K. Matsumoto, “Oracularization and Two-Prover One-Round Interactive Proofs against Nonlocal Strategies”, *Proceedings of the 24th Annual IEEE Conference on Computational Complexity*, pp. 217–228, 2009, Theorem 9(i) and its proof, [https://doi.org/10.1109/CCC.2009.22](https://doi.org/10.1109/CCC.2009.22).
- S. Khanna, M. Sudan, L. Trevisan, and D. P. Williamson, “The approximability of constraint satisfaction problems”, *SIAM Journal on Computing* 30(6):1863–1920, 2001, Definitions 3.1–3.2, Section 3.2, Corollary 5.13 and Theorem 5.14, [https://people.csail.mit.edu/madhu/papers/2001/kstw.pdf](https://people.csail.mit.edu/madhu/papers/2001/kstw.pdf).
