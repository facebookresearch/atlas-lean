# MINIMUM K-CONNECTED SUBGRAPH for fixed K ≥ 2 is NP-complete

For every natural number $K$ with $2 \le K$, the decision problem MINIMUM K-CONNECTED SUBGRAPH
for fixed K ≥ 2 with that parameter is NP-complete: it belongs to NP, and every decision problem
in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [GT31], comment (Chung and Graham, 1977).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM K-CONNECTED SUBGRAPH belongs to NP for every fixed `K ≥ 2`](minimum-kconnected-subgraph-fixed-k-mem.md), and [SAT reduces to MINIMUM K-CONNECTED SUBGRAPH for every fixed `K ≥ 2`](sat-dec-poly-many-one-red-minimum-kconne.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
