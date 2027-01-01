# KPLUMBER is NP-complete

The decision problem KPLUMBER is NP-complete: it belongs to NP, and every decision problem in NP
has a polynomial-time many-one reduction to it.

Source: Král', Majerech, Sgall, Tichý and Woeginger (2004).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [KPLUMBER belongs to NP](k-plumber-mem-np.md), and [SAT reduces to KPLUMBER](sat-dec-poly-many-one-red-k-plumber.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
