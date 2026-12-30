# MINIMUM LINEAR ARRANGEMENT is NP-complete

The MINIMUM LINEAR ARRANGEMENT decision problem
lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM LINEAR ARRANGEMENT belongs to NP](minimum-linear-arrangement-mem-np.md), and [SAT reduces to MINIMUM LINEAR ARRANGEMENT](sat-dec-poly-many-one-red-minimum-linear.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), MINIMUM LINEAR ARRANGEMENT.
