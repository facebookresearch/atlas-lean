# RESOURCE-CONSTRAINED PROJECT SCHEDULING is NP-complete

The decision problem
RESOURCE-CONSTRAINED PROJECT SCHEDULING belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RESOURCE-CONSTRAINED PROJECT SCHEDULING belongs to NP](rcpsp-mem-np.md), and [SAT reduces to RESOURCE-CONSTRAINED PROJECT SCHEDULING](sat-dec-poly-many-one-red-rcpsp.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), BIN PACKING; Jacek Błażewicz, Jan Karel Lenstra, and Alexander H. G. Rinnooy Kan, "Scheduling subject to resource constraints: classification and complexity", Discrete Applied Mathematics 5 (1983), 11-24 (classification).
