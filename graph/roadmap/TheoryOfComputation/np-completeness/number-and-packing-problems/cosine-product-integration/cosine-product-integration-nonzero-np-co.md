# COSINE PRODUCT INTEGRATION (nonzero form) is NP-complete

The COSINE PRODUCT INTEGRATION (nonzero form) decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COSINE PRODUCT INTEGRATION (nonzero form) belongs to NP](cosine-product-integration-nonzero-mem-n.md), and [PARTITION reduces to COSINE PRODUCT INTEGRATION (nonzero form)](partition-dec-poly-many-one-red-cosine-p.md), a reduction in the direction from PARTITION to this problem. Since PARTITION is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COSINE PRODUCT INTEGRATION (nonzero form) as a decision problem](cosine-product-integration-nonzero-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COSINE PRODUCT INTEGRATION (nonzero form) belongs to NP](cosine-product-integration-nonzero-mem-n.md)
- [PARTITION reduces to COSINE PRODUCT INTEGRATION (nonzero form)](partition-dec-poly-many-one-red-cosine-p.md)
- [PARTITION is NP-complete](../partition-subset-sum-and-knapsack-problems/partition-problem/partition-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN14] COSINE PRODUCT INTEGRATION (stated there with $= 0$; this is the nonzero form).
- D. A. Plaisted, "Some polynomial and integer divisibility problems are NP-hard", Proc. 17th Annual Symposium on Foundations of Computer Science (1976), 264-267, doi:10.1109/SFCS.1976.29; journal version SIAM Journal on Computing 7 (1978), 458-464, doi:10.1137/0207036.
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations*, Plenum (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (PARTITION).
- S. Rass, "Towards a physical oracle for the Partition problem using analogue computing", arXiv:1705.01826 (2017), Section 1 (the Fourier identity below and its link to PARTITION).
