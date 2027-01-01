# 0-1 INTEGER PROGRAMMING FEASIBILITY is NP-complete

The decision problem 0-1 INTEGER
PROGRAMMING FEASIBILITY belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [0-1 INTEGER PROGRAMMING FEASIBILITY belongs to NP](zero-one-ilp-mem-np.md), and [SAT reduces to 0-1 INTEGER PROGRAMMING FEASIBILITY](sat-dec-poly-many-one-red-zero-one-ilp.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), 0-1 INTEGER PROGRAMMING; Richard M. Karp, "Reducibility among combinatorial problems" (1972).
