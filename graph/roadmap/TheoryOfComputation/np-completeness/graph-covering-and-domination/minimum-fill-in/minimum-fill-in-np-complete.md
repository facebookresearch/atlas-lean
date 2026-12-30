# MINIMUM FILL-IN (CHORDAL COMPLETION) is NP-complete

The decision problem
MINIMUM FILL-IN lies in NP, and every decision problem in NP has a polynomial-time many-one
reduction to MINIMUM FILL-IN.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM FILL-IN (CHORDAL COMPLETION) belongs to NP](minimum-fill-in-mem-np.md), and [SAT reduces to MINIMUM FILL-IN (CHORDAL COMPLETION)](sat-dec-poly-many-one-red-minimum-fill-i.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), MINIMUM FILL-IN; Mihalis Yannakakis, "Computing the minimum fill-in is NP-complete" (1981).
