# SETH quadratic lower bound for Longest Common Subsequence

Computing the length of the Longest Common Subsequence (LCS) of two binary strings of length $n$ admits no $O(n^{2 - \varepsilon})$-time algorithm for any $\varepsilon > 0$ unless the Orthogonal Vectors Hypothesis and SETH fail.

## Statement

Assume the Strong Exponential Time Hypothesis (or the weaker Orthogonal Vectors Hypothesis). Then for every constant $\varepsilon > 0$, there is no algorithm solving Longest Common Subsequence on pairs of binary strings $x, y \in \{0, 1\}^n$ in time $O(n^{2 - \varepsilon})$.

## Proof

Given an Orthogonal Vectors instance consisting of two sets $A = \{a_1, \dots, a_N\}$ and $B = \{b_1, \dots, b_N\}$ of vectors in $\{0, 1\}^d$ with $d = O(\log N)$, construct coordinate gadgets $\mathrm{CG}_1(a_i[t]), \mathrm{CG}_2(b_j[t])$ over a constant (and ultimately binary) alphabet such that the LCS length between the encoded vector gadgets $\mathrm{VG}_1(a_i)$ and $\mathrm{VG}_2(b_j)$ equals a fixed value $C_1$ if $\langle a_i, b_j \rangle = 0$ and a strictly smaller value $C_0 < C_1$ if $\langle a_i, b_j \rangle \ge 1$. Combining the $N$ vector gadgets with separator padding (Bringmann–Künnemann's alignment-gadget framework) yields two strings of length $n = O(N \cdot \mathrm{poly}(d)) = N^{1 + o(1)}$ whose global LCS length exceeds a known threshold if and only if some pair $(a_i, b_j)$ is orthogonal. An $O(n^{2 - \varepsilon})$ LCS algorithm therefore solves OV in $O(N^{2 - \varepsilon + o(1)})$ time, refuting OVH and SETH.

## Depends on

- [SETH implies the Orthogonal Vectors hypothesis](../fine-grained-hypotheses/seth-implies-the-orthogonal-vectors-hypothesis.md)
- [Longest common subsequence by dynamic programming](../../../ComputerScience/algorithm-design-and-optimization/dynamic-programming/longest-common-subsequence/longest-common-subsequence.md)

## Proof depends on

- [SETH implies the Orthogonal Vectors hypothesis](../fine-grained-hypotheses/seth-implies-the-orthogonal-vectors-hypothesis.md)
- [Longest common subsequence by dynamic programming](../../../ComputerScience/algorithm-design-and-optimization/dynamic-programming/longest-common-subsequence/longest-common-subsequence.md)

## Background

- [Edit distance has no strongly subquadratic algorithm unless SETH fails](../fine-grained-hypotheses/edit-distance-has-no-strongly-subquadratic.md): Analogous SETH quadratic lower bound for Edit Distance.

## Sources

- A. Abboud, A. Backurs, and V. Vassilevska Williams, "Tight hardness results for LCS and other sequence similarity measures", *Proceedings of the 56th Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, pp. 59–78, 2015, Theorem 1 (alphabet of size 7), [https://doi.org/10.1109/FOCS.2015.14](https://doi.org/10.1109/FOCS.2015.14).
- K. Bringmann and M. Künnemann, "Quadratic conditional lower bounds for string problems and dynamic time warping", *Proceedings of the 56th Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, pp. 79–97, 2015, Theorem 1.2 (LCS is the case Edit(1, 1, 0, 2)) and the remark after Lemma 2.1, [https://doi.org/10.1109/FOCS.2015.15](https://doi.org/10.1109/FOCS.2015.15).
