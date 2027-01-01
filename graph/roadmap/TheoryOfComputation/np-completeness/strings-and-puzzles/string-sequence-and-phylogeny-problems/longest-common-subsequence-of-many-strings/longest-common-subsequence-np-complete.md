# LONGEST COMMON SUBSEQUENCE is NP-complete

The LONGEST COMMON SUBSEQUENCE decision
problem, over binary strings, belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LONGEST COMMON SUBSEQUENCE of a list of binary strings belongs to NP](longest-common-subsequence-mem-np.md), and [SAT reduces to LONGEST COMMON SUBSEQUENCE of a list of binary strings](sat-dec-poly-many-one-red-longest-common.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), LONGEST COMMON SUBSEQUENCE; David Maier, "The complexity of some problems on subsequences and supersequences" (1978).
