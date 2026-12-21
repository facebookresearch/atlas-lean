# RESILIENCE OF THE TRIANGLE QUERY is NP-complete

The RESILIENCE OF THE TRIANGLE QUERY decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a database $D$ with binary relations $R$, $S$, $T$, each a finite set of pairs of natural numbers, and a nonnegative integer deletion budget $k$. Question: does $D \models q_\triangle$ hold for the triangle query $q_\triangle \mathrel{:-} R(x, y), S(y, z), T(z, x)$, and is there a set $\Gamma$ of at most $k$ tuples of $D$ such that $D - \Gamma \not\models q_\triangle$?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RESILIENCE OF THE TRIANGLE QUERY belongs to NP](triangle-query-resilience-mem-np.md), and [3SAT reduces to RESILIENCE OF THE TRIANGLE QUERY](sat3-dec-poly-many-one-red-triangle-quer.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The RESILIENCE OF THE TRIANGLE QUERY decision problem](triangle-query-resilience-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RESILIENCE OF THE TRIANGLE QUERY belongs to NP](triangle-query-resilience-mem-np.md)
- [3SAT reduces to RESILIENCE OF THE TRIANGLE QUERY](sat3-dec-poly-many-one-red-triangle-quer.md)
- [3SAT is NP-complete](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. Freire, W. Gatterbauer, N. Immerman and A. Meliou, "The complexity of resilience and responsibility for self-join-free conjunctive queries", Proceedings of the VLDB Endowment 9(3) (2015), 180-191, doi:10.14778/2850583.2850592, Definition 2 (resilience) and Proposition 10 ($\mathrm{RES}(q_\triangle)$ is NP-complete).
- extended version arXiv:1507.00674, Definition 2.1 and Proposition 3.3 (reduction from 3SAT).
