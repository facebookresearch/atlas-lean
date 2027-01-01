# KEMENY SCORE is NP-complete

The decision problem KEMENY SCORE is NP-complete: it belongs to NP, and every decision problem
in NP has a polynomial-time many-one reduction to it.

Source: Bartholdi, Tovey and Trick (1989); Dwork, Kumar, Naor and Sivakumar (2001), Theorem 11.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [KEMENY SCORE belongs to NP](kemeny-score-mem-np.md), and [SAT reduces to KEMENY SCORE](sat-dec-poly-many-one-red-kemeny-score.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
