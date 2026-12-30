# FIREFIGHTER on trees of maximum degree three is NP-complete

The decision problem FIREFIGHTER on trees of maximum degree three belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FIREFIGHTER on trees of maximum degree three belongs to NP](firefighter-max-degree-three-tree-mem-np.md), and [SAT reduces to FIREFIGHTER on trees of maximum degree three](sat-dec-poly-many-one-red-firefighter-ma.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- S. Finbow, A. King, G. MacGillivray and R. Rizzi, "The firefighter problem for graphs of maximum degree three", Discrete Mathematics 307 (2007), 2094-2105, doi:10.1016/j.disc.2005.12.053.
