# MAXIMUM CUT ON CUBIC GRAPHS is NP-complete

The decision problem MAXIMUM CUT ON CUBIC GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMPLE MAX CUT on cubic graphs belongs to NP](simple-max-cut-cubic-mem-np.md), and [SAT reduces to SIMPLE MAX CUT on cubic graphs](sat-dec-poly-many-one-red-simple-max-cut-7.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- P. Berman and M. Karpinski, "On some tighter inapproximability results (extended abstract)", Automata, Languages and Programming (ICALP 1999), LNCS 1644 (1999), 200-209, doi:10.1007/3-540-48523-6_17 (approximating MAX CUT on 3-regular graphs within some constant factor below 1 is NP-hard).
- J. Díaz and G. B. Mertzios, "Minimum bisection is NP-hard on unit disk graphs", Information and Computation 256 (2017), 83-92, doi:10.1016/j.ic.2017.04.010, proof of Lemma 1 ("The Max-Cut problem is NP-hard, even when restricted to cubic graphs, i.e. to graphs G = (V, E) where |N(u)| = 3 for every vertex u ∈ V", citing M. Yannakakis, "Node- and edge-deletion NP-complete problems", STOC 1978, 253-264, doi:10.1145/800133.804355).
