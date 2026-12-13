# Truly Subquadratic Edit Distance and LCS

It is open whether the edit distance, or the length of a longest common subsequence, of two strings of length $n$ over a fixed finite alphabet can be computed in time $O(n^{2-\varepsilon})$ for some constant $\varepsilon > 0$. While ETH and SETH were refuted in late 2026, quadratic conditional barriers still hold under the Orthogonal Vectors Hypothesis.

Fix a finite alphabet $\Sigma$ with $|\Sigma| \ge 2$. For $x, y \in \Sigma^n$, the edit distance $\mathrm{ED}(x, y)$ is the least number of single-symbol insertions, deletions and substitutions that transform $x$ into $y$, and $\mathrm{LCS}(x, y)$ is the largest length of a string that is a subsequence of both. Computation is on a word-RAM with words of $\Theta(\log n)$ bits; algorithms may be deterministic or bounded-error randomized.

**Question.** Is there a constant $\varepsilon > 0$ and an algorithm that, for every $n$ and all $x, y \in \Sigma^n$, outputs $\mathrm{ED}(x, y)$ in time $O(n^{2-\varepsilon})$? The same question is asked for $\mathrm{LCS}(x, y)$.

The question concerns exact values, worst-case inputs and a constant $\varepsilon$ independent of $n$; strings of different lengths at most $n$ reduce to the equal-length case. For both measures the binary alphabet is already the hardest case in the conditional lower bounds below.

## Depends on

- [Length of a longest common subsequence](../../../Combinatorics/probabilistic-combinatorics/chv-tal-sankoff-constant/lcs-length.md)
- [The word-RAM model](../fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

None.

## What would settle it

A positive answer is an $O(n^{2-\varepsilon})$ algorithm for either measure. Because the cited reductions factor deterministically through Orthogonal Vectors, a deterministic (respectively, bounded-error randomized) subquadratic algorithm for either Edit Distance or LCS would refute the deterministic (respectively, randomized) Orthogonal Vectors Hypothesis (OVH). A negative answer needs an unconditional $n^{2-o(1)}$ lower bound in the word-RAM model; the cited sources give only conditional lower bounds.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. The Masek-Paterson method computes edit distance over a finite alphabet in time $O(n^2/\log n)$. Backurs and Indyk reduce Orthogonal Vectors deterministically to edit distance ([page](../fine-grained-hypotheses/edit-distance-has-no-strongly-subquadratic.md)), and Abboud, Backurs and Vassilevska Williams, and independently Bringmann and Künnemann, prove the analogous reduction for LCS already on binary strings ([page](../subcubic-and-conditional-equivalences/lcs-seth-quadratic-lower-bound.md)). In October–November 2026, deterministic $2^{o(n)}$-time `#k-SAT` algorithms (announced with machine-checked proofs and given an elementary human proof by Mazor and Pass, ECCC TR26-347, unrefereed) refuted ETH and SETH; as noted by the MIT Hardness Group (arXiv:2611.02650v2, unrefereed), the Orthogonal Vectors Hypothesis is not refuted by these algorithms and remains the active conditional barrier for both problems.

## Sources

- A. Backurs, P. Indyk, "Edit distance cannot be computed in strongly subquadratic time (unless SETH is false)", *SIAM Journal on Computing* 47(3) (2018) 1087-1097, [doi:10.1137/15M1053128](https://doi.org/10.1137/15M1053128); arXiv:1412.0348v4.
- A. Abboud, A. Backurs, V. Vassilevska Williams, "Tight hardness results for LCS and other sequence similarity measures", *FOCS 2015*, 59-78, [doi:10.1109/FOCS.2015.14](https://doi.org/10.1109/FOCS.2015.14).
- K. Bringmann, M. Künnemann, "Quadratic conditional lower bounds for string problems and dynamic time warping", *FOCS 2015*, 79-97, [doi:10.1109/FOCS.2015.15](https://doi.org/10.1109/FOCS.2015.15).
- W. J. Masek, M. S. Paterson, "A faster algorithm computing string edit distances", *Journal of Computer and System Sciences* 20(1) (1980) 18-31, [doi:10.1016/0022-0000(80)90002-1](https://doi.org/10.1016/0022-0000(80)90002-1).
- N. Mazor and R. Pass, "Counting from Geographic Information Retrieval: An Elementary Refutation of ETH", *ECCC* TR26-347 (November 2026, unrefereed), [ECCC TR26-347](https://eccc.weizmann.ac.il/report/2026/347/).
- MIT Hardness Group, J. Brunner, E. D. Demaine, F. Frei, T. Gomez, M. Hecher, J. Li, J. Lynch, "ETH is Dead, Long Live SH", unrefereed preprint, [arXiv:2611.02650v2](https://arxiv.org/abs/2611.02650v2).
