# TILEPAINT is NP-complete

The decision problem TILEPAINT belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TILEPAINT belongs to NP](tilepaint-mem-np.md), and [SAT reduces to TILEPAINT](sat-dec-poly-many-one-red-tilepaint.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- C. Iwamoto and T. Ide, "Five Cells and Tilepaint are NP-complete", IEICE Transactions on Information and Systems E105-D(3) (2022), 508-516, doi:10.1587/transinf.2021FCP0001, Theorem 1.
