# COMMON SUBTREE is NP-complete

The decision problem COMMON SUBTREE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COMMON SUBTREE belongs to NP](common-subtree-mem-np.md), and [SAT reduces to COMMON SUBTREE](sat-dec-poly-many-one-red-common-subtree.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), entry MAXIMUM COMMON SUBTREE.
- T. Akutsu and M. M. Halldórsson, "On the approximation of largest common subtrees and largest common point sets", Theoretical Computer Science 233 (2000), 33-50, doi:10.1016/S0304-3975(97)00278-8 (conference version: Proc. ISAAC 1994, LNCS 834, 405-413, doi:10.1007/3-540-58325-4_205).
