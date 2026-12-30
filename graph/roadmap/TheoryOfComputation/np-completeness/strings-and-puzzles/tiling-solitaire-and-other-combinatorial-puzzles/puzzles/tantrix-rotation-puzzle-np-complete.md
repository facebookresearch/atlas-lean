# TANTRIX ROTATION PUZZLE is NP-complete

The decision problem TANTRIX ROTATION PUZZLE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TANTRIX ROTATION PUZZLE belongs to NP](tantrix-rotation-puzzle-mem-np.md), and [SAT reduces to TANTRIX ROTATION PUZZLE](sat-dec-poly-many-one-red-tantrix-rotati.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. Holzer and W. Holzer, "Tantrix rotation puzzles are intractable", Discrete Applied Mathematics 144 (2004), 345-358, doi:10.1016/j.dam.2003.11.011.
- D. Baumeister and J. Rothe, "The three-color and two-color Tantrix rotation puzzle problems are NP-complete via parsimonious reductions", Information and Computation 207 (2009), 1119-1139, doi:10.1016/j.ic.2009.03.001 (arXiv:0711.1827), Section 2.2 (the formal definition of the problem, following Holzer and Holzer).
