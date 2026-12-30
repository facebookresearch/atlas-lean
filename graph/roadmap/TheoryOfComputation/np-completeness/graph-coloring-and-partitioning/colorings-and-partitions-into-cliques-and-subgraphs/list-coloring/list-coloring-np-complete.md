# LIST COLORING is NP-complete

The LIST COLORING decision problem belongs to NP, and every
decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LIST COLORING belongs to NP](list-coloring-mem-np.md), and [3-COLOR reduces to LIST COLORING](col3-dec-poly-many-one-red-list-coloring.md), a reduction in the direction from 3-COLOR to this problem. Since 3-COLOR is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Jan Kratochvíl and Zsolt Tuza, "Algorithmic complexity of list colorings", Discrete Applied Mathematics, 1994.
