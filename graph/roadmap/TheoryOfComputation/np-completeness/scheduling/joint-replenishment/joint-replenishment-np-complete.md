# JOINT REPLENISHMENT (FINITE HORIZON) is NP-complete

The decision problem JOINT REPLENISHMENT (FINITE HORIZON) is NP-complete: it belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Arkin, Joneja, and Roundy (1989); Bienkowski et al. (2015).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [JOINT REPLENISHMENT (FINITE HORIZON) belongs to NP](joint-replenishment-mem-np.md), and [SAT reduces to JOINT REPLENISHMENT (FINITE HORIZON)](sat-dec-poly-many-one-red-joint-replenis.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
