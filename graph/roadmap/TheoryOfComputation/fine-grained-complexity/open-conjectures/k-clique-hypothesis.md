# The k-Clique Hypothesis

Is the Nešetřil–Poljak matrix-multiplication algorithm for detecting $k$-cliques optimal? The $k$-Clique Hypothesis states that for every fixed $k \ge 3$ divisible by $3$ and every $\varepsilon > 0$, detecting a $k$-clique in an $n$-vertex graph takes more than $O(n^{(\omega/3-\varepsilon)k})$ time.

Computation is on the word-RAM with words of $O(\log n)$ bits, and randomized algorithms are included. For a fixed integer $k \ge 3$, $k$-Clique asks, given an undirected graph on $n$ vertices by its adjacency matrix, whether some $k$ distinct vertices are pairwise adjacent. Let $\omega$ be the exponent of square matrix multiplication over the rationals.

**Hypothesis.** For every fixed integer $k \ge 3$ divisible by $3$ and every $\varepsilon > 0$, no algorithm solves $k$-Clique in time $O(n^{(\omega/3-\varepsilon)k})$.

This page states the hypothesis only for $k$ divisible by $3$; for other $k$ the best known algorithms use rectangular matrix multiplication (Eisenbrand and Grandoni).

The *combinatorial* variant, a separate hypothesis, states that for every fixed $k \ge 3$ and $\varepsilon > 0$ no combinatorial algorithm solves $k$-Clique in time $O(n^{k-\varepsilon})$.

## Depends on

- [Matrix multiplication exponent](../../algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)
- [The word-RAM model](../fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

None.

## What would settle it

- An algorithm for $k$-Clique running in time $O(n^{(\omega/3-\varepsilon)k})$ for some fixed $k \ge 3$ divisible by $3$ and some $\varepsilon > 0$ would refute it.
- A proof would require time lower bounds of the form $n^{\Omega(k)}$ on the word-RAM; unconditional lower bounds of this kind are known only in restricted models.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Nešetřil and Poljak solve $k$-Clique in time $O(n^{\omega k/3})$ when $3$ divides $k$, and Eisenbrand and Grandoni extend this to all $k$ using rectangular matrix multiplication. Historically, Chen, Huang, Kanj and Xia derived an $f(k) \cdot n^{o(k)}$ lower bound from the Exponential Time Hypothesis; following the October–November 2026 refutations of ETH (Mazor and Pass, ECCC TR26-347, unrefereed), that exact ETH premise no longer holds, though the surviving Satisfiability Hypothesis (Weak ETH; MIT Hardness Group, arXiv:2611.02650v2, unrefereed) preserves $f(k) \cdot n^{\Omega(k^{1-\delta})}$ conditional bounds. For constant-depth circuits, Rossman proves that $k$-Clique needs size $\omega(n^{k/4})$. Abboud, Backurs and Vassilevska Williams derive lower bounds for context-free grammar parsing from the hypothesis. The best upper bounds on $\omega$, for example those of Vassilevska Williams, Xu, Xu and Zhou, are below $2.372$.

As of 2026-12-12, Vassilevska Williams and Zamir, in an unrefereed preprint (arXiv:2611.09764v1, listing read 2026-12-12), claim an algorithm that solves $k$-Clique on $n$-vertex graphs in time $n^{(\omega/3-c)k}$ for every large enough $k$, with $c > 0$ a constant independent of $\omega$ and $k$; if correct, this refutes the hypothesis above. The claimed bound is stated in terms of $\omega$, so it bears on this matrix-multiplication version and not on the combinatorial variant. This page does not rely on the claim.

## Sources

- J. Nešetřil and S. Poljak, "On the complexity of the subgraph problem", *Commentationes Mathematicae Universitatis Carolinae* 26(2) (1985), 415–419.
- F. Eisenbrand and F. Grandoni, "On the complexity of fixed parameter clique and dominating set", *Theoretical Computer Science* 326(1–3) (2004), 57–67, https://doi.org/10.1016/j.tcs.2004.05.009.
- A. Abboud, A. Backurs and V. Vassilevska Williams, "If the current clique algorithms are optimal, so is Valiant's parser", *SIAM Journal on Computing* 47(6) (2018), 2527–2555, https://doi.org/10.1137/16M1061771; arXiv:1504.01431v2.
- J. Chen, X. Huang, I. A. Kanj and G. Xia, "Strong computational lower bounds via parameterized complexity", *Journal of Computer and System Sciences* 72(8) (2006), 1346–1367, https://doi.org/10.1016/j.jcss.2006.04.007.
- B. Rossman, "On the constant-depth complexity of k-clique", *Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC 2008)*, 721–730, https://doi.org/10.1145/1374376.1374480.
- V. Vassilevska Williams and O. Zamir, "The k-Clique hypothesis is dead, for good", arXiv:2611.09764v1, https://arxiv.org/abs/2611.09764v1. The source is an unrefereed preprint.
- V. Vassilevska Williams, Y. Xu, Z. Xu and R. Zhou, "New bounds for matrix multiplication: from alpha to omega", *Proceedings of the 2024 ACM-SIAM Symposium on Discrete Algorithms (SODA 2024)*, 3792–3835, https://doi.org/10.1137/1.9781611977912.134.
- N. Mazor and R. Pass, "Counting from Geographic Information Retrieval: An Elementary Refutation of ETH", *ECCC* TR26-347 (November 2026, unrefereed), [ECCC TR26-347](https://eccc.weizmann.ac.il/report/2026/347/).
- MIT Hardness Group, J. Brunner, E. D. Demaine, F. Frei, T. Gomez, M. Hecher, J. Li, J. Lynch, "ETH is Dead, Long Live SH", unrefereed preprint, [arXiv:2611.02650v2](https://arxiv.org/abs/2611.02650v2).
