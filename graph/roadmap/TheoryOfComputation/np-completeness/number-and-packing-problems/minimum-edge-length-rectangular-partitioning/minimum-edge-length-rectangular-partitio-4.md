# MINIMUM EDGE LENGTH RECTANGULAR PARTITIONING is NP-complete

The decision problem MINIMUM EDGE LENGTH RECTANGULAR PARTITIONING is NP-complete: it belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Lingas, Pinter, Rivest and Shamir (1982), Theorem 3.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM EDGE LENGTH RECTANGULAR PARTITIONING belongs to NP](minimum-edge-length-rectangular-partitio-4-2.md), and [SAT reduces to MINIMUM EDGE LENGTH RECTANGULAR PARTITIONING](sat-dec-poly-many-one-red-minimum-edge-l.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
