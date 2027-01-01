# ALGEBRAIC EQUATIONS OVER GF[2] is NP-complete

The decision problem ALGEBRAIC EQUATIONS OVER GF[2] belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ALGEBRAIC EQUATIONS OVER GF(2) belongs to NP](algebraic-equations-over-gf2-mem-np.md), and [SAT reduces to ALGEBRAIC EQUATIONS OVER GF(2)](sat-dec-poly-many-one-red-algebraic-equa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN9] ALGEBRAIC EQUATIONS OVER GF[2].
- A. S. Fraenkel and Y. Yesha, "Complexity of problems in games, graphs and algebraic equations", Discrete Applied Mathematics 1 (1979), 15-30, doi:10.1016/0166-218X(79)90012-X.
