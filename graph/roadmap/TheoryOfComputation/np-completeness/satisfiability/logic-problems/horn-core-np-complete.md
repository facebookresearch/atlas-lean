# HORN CORE is NP-complete

The decision problem HORN CORE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HORN CORE belongs to NP](horn-core-mem-np.md), and [SAT reduces to HORN CORE](sat-dec-poly-many-one-red-horn-core.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem MAXIMUM HORN CORE (decision version).
- D. Kavvadias, C. H. Papadimitriou and M. Sideri, "On Horn envelopes and hypergraph transversals", Algorithms and Computation (ISAAC 1993), Lecture Notes in Comput. Sci. 762, Springer (1993), 399-405, doi:10.1007/3-540-57568-5_271.
- G. Gogic, C. H. Papadimitriou and M. Sideri, "Incremental recompilation of knowledge", J. Artificial Intelligence Res. 8 (1998), 23-37, doi:10.1613/jair.380, Theorem 1.
