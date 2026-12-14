# Succinct gap 1-IN-3 3SAT is $\mathrm{NEXP}$-hard

A succinct 1-IN-3 3SAT instance is represented by a polynomial-size circuit that, given a clause index, outputs the three signed variable indices of that clause in an exponentially large well-formed instance. There is a constant $\varepsilon>0$ such that it is $\mathrm{NEXP}$-hard to distinguish succinct instances for which some assignment satisfies every clause from instances for which every assignment satisfies at most a $1-\varepsilon$ fraction of the clauses.

## Depends on

- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [Well-formed 1-in-3-SAT instances](../../../np-completeness/satisfiability/1-in-3-sat/well-formed.md)
- [Feasible 1-in-3-SAT instances](../../../np-completeness/satisfiability/1-in-3-sat/one-in-three-sat-feasible.md)

## Proof depends on

- [Succinct gap 3SAT is $\mathrm{NEXP}$-hard](succinct-gap-3sat-is-nexp-hard.md)
- [3SAT reduces to 1-IN-3-SAT](../../../np-completeness/satisfiability/1-in-3-sat/sat3-dec-poly-many-one-red-one-in-three.md)

## Sources

- T. Ito, H. Kobayashi, and K. Matsumoto, “Oracularization and Two-Prover One-Round Interactive Proofs against Nonlocal Strategies”, *Proceedings of the 24th Annual IEEE Conference on Computational Complexity*, pp. 217–228, 2009, Introduction and the proof of Theorem 9(i), [https://doi.org/10.1109/CCC.2009.22](https://doi.org/10.1109/CCC.2009.22).
- S. Khanna, M. Sudan, L. Trevisan, and D. P. Williamson, “The approximability of constraint satisfaction problems”, *SIAM Journal on Computing* 30(6):1863–1920, 2001, Section 5.3, [https://lucatrevisan.github.io/pubs/kstw.pdf](https://lucatrevisan.github.io/pubs/kstw.pdf).
