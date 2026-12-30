# MONROE MULTIWINNER (approval misrepresentation) is NP-complete

The decision problem MONROE MULTIWINNER (approval misrepresentation) is NP-complete: it belongs
to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Procaccia, Rosenschein and Zohar (2008); Betzler, Slinko and Uhlmann (2013), Theorem 1.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MONROE MULTIWINNER (approval misrepresentation) belongs to NP](monroe-approval-mem-np.md), and [SAT reduces to MONROE MULTIWINNER (approval misrepresentation)](sat-dec-poly-many-one-red-monroe-approva.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
