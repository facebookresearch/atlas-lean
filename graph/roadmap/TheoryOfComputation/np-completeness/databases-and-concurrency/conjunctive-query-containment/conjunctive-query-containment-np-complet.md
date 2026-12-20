# CONJUNCTIVE QUERY CONTAINMENT is NP-complete

The decision problem CONJUNCTIVE QUERY CONTAINMENT, which asks for a well-formed pair of conjunctive queries $Q_1$, $Q_2$ whether $Q_1$ is contained in $Q_2$, lies in NP, and every problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONJUNCTIVE QUERY CONTAINMENT belongs to NP](conjunctive-query-containment-mem-np.md), and [SAT reduces to CONJUNCTIVE QUERY CONTAINMENT](../../../np-completeness/databases-and-concurrency/containment-of-unions-of-conjunctive-queries/sat-dec-poly-many-one-red-conjunctive-qu.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Conjunctive query containment](conjunctive-query-containment-feasible.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONJUNCTIVE QUERY CONTAINMENT belongs to NP](conjunctive-query-containment-mem-np.md)
- [SAT reduces to CONJUNCTIVE QUERY CONTAINMENT](../../../np-completeness/databases-and-concurrency/containment-of-unions-of-conjunctive-queries/sat-dec-poly-many-one-red-conjunctive-qu.md)
- [Cook–Levin theorem](../../../np-completeness/cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. K. Chandra and P. M. Merlin, "Optimal implementation of conjunctive queries in relational data bases", *STOC*, 1977.
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, Theorem 6.2.10(a).
