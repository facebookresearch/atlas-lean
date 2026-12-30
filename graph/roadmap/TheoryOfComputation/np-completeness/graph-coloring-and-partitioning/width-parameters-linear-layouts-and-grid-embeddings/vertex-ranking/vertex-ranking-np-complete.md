# VERTEX RANKING is NP-complete

The decision problem VERTEX RANKING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [VERTEX RANKING (TREE-DEPTH) belongs to NP](vertex-ranking-mem-np.md), and [SAT reduces to VERTEX RANKING (TREE-DEPTH)](sat-dec-poly-many-one-red-vertex-ranking.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- H. L. Bodlaender, J. S. Deogun, K. Jansen, T. Kloks, D. Kratsch, H. Müller and Zs. Tuza, "Rankings of graphs", SIAM Journal on Discrete Mathematics 11(1) (1998), 168-181, doi:10.1137/S0895480195282550.
- A. Pothen, "The complexity of optimal elimination trees", Technical Report CS-88-13, Department of Computer Science, Pennsylvania State University (1988).
- I. Karpas, O. Neiman and S. Smorodinsky, "On vertex rankings of graphs and its relatives", Discrete Mathematics 338(8) (2015), 1460-1467, doi:10.1016/j.disc.2015.03.008, arXiv:1609.06111 (definition, Section 1).
