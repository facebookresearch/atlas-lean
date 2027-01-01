# SOLITAIRE UNO is NP-complete

The decision problem SOLITAIRE UNO belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SOLITAIRE UNO belongs to NP](solitaire-uno-mem-np.md), and [SAT reduces to SOLITAIRE UNO](sat-dec-poly-many-one-red-solitaire-uno.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- E. D. Demaine, M. L. Demaine, N. J. A. Harvey, R. Uehara, T. Uno and Y. Uno, "UNO is hard, even for a single player", Theoretical Computer Science 521 (2014), 51-61, doi:10.1016/j.tcs.2013.11.023, Theorem 3 (Uno-1); arXiv:1003.2851.
