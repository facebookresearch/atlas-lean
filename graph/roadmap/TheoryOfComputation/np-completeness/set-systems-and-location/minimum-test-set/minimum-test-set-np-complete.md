# MINIMUM TEST SET is NP-complete

The MINIMUM TEST SET decision problem lies in NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM TEST SET belongs to NP](minimum-test-set-mem-np.md), and [SAT reduces to MINIMUM TEST SET](sat-dec-poly-many-one-red-minimum-test-s-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), MINIMUM TEST COLLECTION.
