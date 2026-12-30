# d-COLLAPSIBILITY is NP-complete

For every fixed natural number $d \ge 4$, the decision problem d-COLLAPSIBILITY belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [d-COLLAPSIBILITY belongs to NP for every fixed `d ≥ 4`](d-collapsibility-mem-np.md), and [SAT reduces to d-COLLAPSIBILITY for every fixed `d ≥ 4`](sat-dec-poly-many-one-red-d-collapsibili.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. Tancer, "d-collapsibility is NP-complete for d ≥ 4", Chicago Journal of Theoretical Computer Science 2010, Article 3, doi:10.4086/cjtcs.2010.003 (Theorem 1.1(ii)).
