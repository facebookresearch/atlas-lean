# BIN PACKING is NP-complete for every fixed number `K ≥ 2` of bins

For every `K : ℕ` with `2 ≤ K`, the decision problem [BIN PACKING](bin-packing-fixed-bins-dec.md) at `K` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BIN PACKING belongs to NP for every fixed number `K ≥ 2` of bins](bin-packing-fixed-bins-mem-np.md), and [PARTITION reduces to BIN PACKING for every fixed number `K ≥ 2` of bins](partition-dec-poly-many-one-red-bin-pack-2.md), a reduction in the direction from PARTITION to this problem. Since PARTITION is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Bin Packing Fixed Bins Dec](bin-packing-fixed-bins-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BIN PACKING belongs to NP for every fixed number `K ≥ 2` of bins](bin-packing-fixed-bins-mem-np.md)
- [PARTITION reduces to BIN PACKING for every fixed number `K ≥ 2` of bins](partition-dec-poly-many-one-red-bin-pack-2.md)
- [PARTITION is NP-complete](../../partition-subset-sum-and-knapsack-problems/partition-problem/partition-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR1] BIN PACKING, p. 226, comment: "NP-complete and solvable in pseudo-polynomial time for each fixed K ≥ 2".
- R. M. Karp, "Reducibility among combinatorial problems", in Complexity of Computer Computations (R. E. Miller and J. W. Thatcher, eds.), Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (PARTITION).
- J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X, Theorem 3(a).
