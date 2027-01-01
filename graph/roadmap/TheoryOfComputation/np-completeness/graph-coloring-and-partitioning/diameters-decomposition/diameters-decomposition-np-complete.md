# DIAMETERS DECOMPOSITION is NP-complete

The DIAMETERS DECOMPOSITION decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIAMETERS DECOMPOSITION belongs to NP](diameters-decomposition-mem-np.md), and [SAT reduces to DIAMETERS DECOMPOSITION](sat-dec-poly-many-one-red-diameters-deco.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- J. Plesník, "Complexity of decomposing graphs into factors with given diameters or radii", Mathematica Slovaca 32 (1982), 379-388, Theorem 1 and Section 5 (concluding remarks).
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), MINIMUM DIAMETERS DECOMPOSITION (citing Plesník).
