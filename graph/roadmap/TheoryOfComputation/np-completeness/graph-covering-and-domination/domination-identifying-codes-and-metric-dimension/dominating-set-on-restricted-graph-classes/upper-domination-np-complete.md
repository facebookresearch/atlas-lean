# UPPER DOMINATION is NP-complete

The decision problem UPPER DOMINATION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UPPER DOMINATION belongs to NP](upper-domination-mem-np.md), and [SAT reduces to UPPER DOMINATION](sat-dec-poly-many-one-red-upper-dominati.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- G. A. Cheston, G. Fricke, S. T. Hedetniemi and D. P. Jacobs, "On the computational complexity of upper fractional domination", Discrete Applied Mathematics 27(3) (1990), 195-207, doi:10.1016/0166-218X(90)90065-K.
