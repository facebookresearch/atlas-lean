# SERIAL BATCHING, WEIGHTED NUMBER OF LATE JOBS is NP-complete

The decision problem SERIAL BATCHING, WEIGHTED NUMBER OF LATE JOBS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SERIAL-BATCHING WEIGHTED NUMBER OF LATE JOBS (`1|s-batch|∑ w_i U_i`) belongs to NP](serial-batching-weighted-late-jobs-mem-n.md), and [SAT reduces to SERIAL-BATCHING WEIGHTED NUMBER OF LATE JOBS (`1|s-batch|∑ w_i U_i`)](sat-dec-poly-many-one-red-serial-batchin-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- P. Brucker and M. Y. Kovalyov, "Single machine batch scheduling to minimize the weighted number of late jobs", Mathematical Methods of Operations Research 43 (1996), 1-8, doi:10.1007/BF01303431.
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations*, Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9.
