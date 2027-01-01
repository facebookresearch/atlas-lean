# FLOOD-IT is NP-complete

For every number of colors $c \ge 3$, the decision problem [FLOOD-IT with $c$
colors](flood-it-dec.md) belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FLOOD-IT belongs to NP for every fixed number of colors `c ≥ 3`](flood-it-mem-np.md), and [SAT reduces to FLOOD-IT for every fixed number of colors `c ≥ 3`](sat-dec-poly-many-one-red-flood-it.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- R. Clifford, M. Jalsenius, A. Montanaro, and B. Sach, "The complexity of flood filling games", Theory of Computing Systems 50(1) (2012), 72-92, doi:10.1007/s00224-011-9339-2 (arXiv:1001.4420, Theorem 1).
