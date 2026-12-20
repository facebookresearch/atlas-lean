# BALANCED MINIMUM EVOLUTION is NP-complete

The BALANCED MINIMUM EVOLUTION decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BALANCED MINIMUM EVOLUTION belongs to NP](balanced-minimum-evolution-mem-np.md), and [3-COLOR reduces to BALANCED MINIMUM EVOLUTION](col3-dec-poly-many-one-red-balanced-mini.md), a reduction in the direction from 3-COLOR to this problem. Since 3-COLOR is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BALANCED MINIMUM EVOLUTION as a decision problem](balanced-minimum-evolution-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BALANCED MINIMUM EVOLUTION belongs to NP](balanced-minimum-evolution-mem-np.md)
- [3-COLOR reduces to BALANCED MINIMUM EVOLUTION](col3-dec-poly-many-one-red-balanced-mini.md)
- [3-COLOR is NP-complete](../../graph-coloring-and-partitioning/colorings-and-partitions-into-cliques-and-subgraphs/graph-3-coloring/part-09/col3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Fiorini and G. Joret, "Approximating the balanced minimum evolution problem", Operations Research Letters 40 (2012), 31-35, doi:10.1016/j.orl.2011.10.003 (arXiv:1104.1080), Theorem 3.1.
