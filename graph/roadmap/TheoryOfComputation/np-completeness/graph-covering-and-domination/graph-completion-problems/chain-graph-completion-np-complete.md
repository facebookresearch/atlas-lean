# CHAIN GRAPH COMPLETION is NP-complete

The decision problem CHAIN GRAPH COMPLETION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CHAIN GRAPH COMPLETION belongs to NP](chain-graph-completion-mem-np.md), and [SAT reduces to CHAIN GRAPH COMPLETION](sat-dec-poly-many-one-red-chain-graph-co.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. Yannakakis, "Computing the minimum fill-in is NP-complete", SIAM Journal on Algebraic and Discrete Methods 2 (1981), 77-79, doi:10.1137/0602010.
- A. Natanzon, R. Shamir and R. Sharan, "Complexity classification of some edge modification problems", Discrete Applied Mathematics 113 (2001), 109-128, doi:10.1016/S0166-218X(00)00391-7, Section 3.1.
