# INTEGRAL K-MULTICOMMODITY FLOW ON TREES is NP-complete

The decision problem INTEGRAL K-MULTICOMMODITY FLOW ON TREES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTEGRAL K-MULTICOMMODITY FLOW ON TREES belongs to NP](integral-multi-commodity-flow-trees-mem.md), and [SAT reduces to INTEGRAL K-MULTICOMMODITY FLOW ON TREES](sat-dec-poly-many-one-red-integral-multi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- P. Crescenzi and V. Kann, *A compendium of NP optimization problems*, problem MAXIMUM INTEGRAL K-MULTICOMMODITY FLOW ON TREES.
- N. Garg, V. V. Vazirani and M. Yannakakis, "Primal-dual approximation algorithms for integral flow and multicut in trees", Algorithmica 18 (1997), 3-20, doi:10.1007/BF02523685.
