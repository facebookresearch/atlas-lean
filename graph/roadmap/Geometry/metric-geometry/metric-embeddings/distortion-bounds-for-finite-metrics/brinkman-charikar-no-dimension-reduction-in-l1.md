# Brinkman–Charikar: no dimension reduction in ℓ1

Some n-point subsets of l1 need dimension at least a fixed power n^(c/D^2) for any embedding with distortion D into a finite-dimensional l1 space, so l1 has no analogue of the Johnson–Lindenstrauss dimension reduction lemma.

**Theorem (Brinkman and Charikar, 2005; proof of Lee and Naor).** For an integer $d \ge 1$ let $\ell_1^d$ be $\mathbb{R}^d$ with the norm $\|x\|_1 = \sum_i |x_i|$. There is an absolute constant $c > 0$ such that for every integer $n \ge 1$ there is an $n$-point set $X \subset \ell_1^N$, for some finite $N$, with the following property: for every real $D \ge 1$ and every integer $d \ge 1$, if a map $f : X \to \ell_1^d$ satisfies $\|x - y\|_1 \le \|f(x) - f(y)\|_1 \le D\, \|x - y\|_1$ for all $x, y \in X$, then

$$
d \ge \tfrac{1}{4}\, n^{c/D^2}.
$$

Since every embedding of distortion at most $D$ into a normed space can be rescaled to this form, this says that for constant $D$ the dimension must be at least $n^{\Omega(1)}$, whereas in $\ell_2$ the Johnson–Lindenstrauss lemma gives dimension $O(\varepsilon^{-2} \log n)$ for distortion $1 + \varepsilon$. The sets $X$ are images of vertex sets of diamond graphs, which are series–parallel. Brinkman and Charikar also show that distortion $1 + \varepsilon$ requires dimension $n^{1/2 - O(\varepsilon \log(1/\varepsilon))}$; that refinement is not stated here.

## Expansion

*Diamond graphs.* $G_0$ is a single edge; $G_i$ is obtained from $G_{i-1}$ by replacing every edge $uv$ by a 4-cycle $u, a, v, b$, all edges of $G_i$ having length $2^{-i}$. Then $|E(G_i)| = 4^i$ and $|V(G_i)| = (2 \cdot 4^i + 4)/3$, so $|V(G_{i+1})| < 4|V(G_i)|$ and $|V(G_{i+1})| \le 4^{i+1}$. Their shortest-path metrics embed into $L_1$ with distortion at most an absolute constant $A$ (series–parallel graphs do, by Gupta, Newman, Rabinovich and Sinclair), and finite subsets of $L_1$ embed isometrically into some $\ell_1^N$. Given $n \ge 2$, let $i$ be maximal with $|V(G_i)| \le n$, so $n < 4^{i+1}$; let $X$ be the image of $V(G_i)$ under such an embedding together with $n - |V(G_i)|$ further distinct points of $\ell_1^N$ (for $n = 1$ the claim is trivial).

*Lee–Naor inequality.* For $1 < p \le 2$, every embedding of $G_i$ into $L_p$ has distortion at least $\sqrt{1 + (p - 1) i}$; this follows from the four-point inequality $\|y - z\|_p^2 + (p - 1)\|x - w\|_p^2 \le \|x - y\|_p^2 + \|y - w\|_p^2 + \|w - z\|_p^2 + \|z - x\|_p^2$ (a consequence of the 2-uniform convexity of $L_p$), summed over the 4-cycles of all levels so that intermediate edges telescope. *Counting.* If $X$ embeds into $\ell_1^d$ with distortion $D$, then $G_i$ embeds into $\ell_1^d$ with distortion $AD$, and hence into $\ell_p^d \subset L_p$ with distortion $AD\, d^{1 - 1/p}$, because $\|x\|_p \le \|x\|_1 \le d^{1-1/p} \|x\|_p$. Take $p = 1 + 1/\max(1, \ln d) \in (1, 2]$; then $d^{1-1/p} \le d^{1/\max(1, \ln d)} \le e$, so $\sqrt{1 + i/\max(1, \ln d)} \le eAD$ and $i < e^2 A^2 D^2 \max(1, \ln d)$. Put $c = 1/(e^2 A^2 \ln 4)$. If $\ln d \ge 1$, then $\ln d > i/(e^2 A^2 D^2) > (\log_4 n - 1)/(e^2 A^2 D^2)$, so $d \ge e^{-1/e^2} n^{c/D^2} \ge n^{c/D^2}/4$. If $\ln d < 1$, then $\log_4 n < i + 1 < e^2 A^2 D^2 + 1$, so $n^{c/D^2} < e^{1 + e^{-2}} < 4 \le 4d$. The original proof of Brinkman and Charikar instead uses linear programming duality: an $\ell_1^d$ metric is a nonnegative combination of cut metrics forming $d$ chains of nested threshold cuts, one chain per coordinate, and a dual weighting of edges and anti-edges of the diamond graph shows that few chains cannot achieve small distortion.

Key unstated prerequisites needed before this node is ready for formalization:

- Diamond graphs: recursive definition, vertex and edge counts, and their bi-Lipschitz embedding into $L_1$ via series–parallel graphs
- Finite subsets of $L_1$ embed isometrically into $\ell_1^N$
- The 2-uniform convexity inequality in $L_p$, $1 < p \le 2$, and the Lee–Naor distortion bound for diamond graphs
- Comparison of the $\ell_1^d$ and $\ell_p^d$ norms with $p = 1 + 1/\max(1, \ln d)$

## Depends on

- [A scaled random projection achieves the Johnson-Lindenstrauss bound with probability at least 1 - 1/n](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/johnson-lindenstrauss-lemma-for-finite-point-sets.md)
- [L1 distortion of a metric space](../doubling-and-bi-lipschitz-embeddings/c1.md)
- [Distortion of a metric embedding and the Euclidean dimension-reduction function](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/bi-lipschitz-distortion-of-metric-embeddings.md)

## Proof depends on

- [A scaled random projection achieves the Johnson-Lindenstrauss bound with probability at least 1 - 1/n](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/johnson-lindenstrauss-lemma-for-finite-point-sets.md)
- [L1 distortion of a metric space](../doubling-and-bi-lipschitz-embeddings/c1.md)
- [Distortion of a metric embedding and the Euclidean dimension-reduction function](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/bi-lipschitz-distortion-of-metric-embeddings.md)

## Sources

- B. Brinkman and M. Charikar, "On the impossibility of dimension reduction in ℓ1", *Journal of the ACM* 52(5) (2005), 766–788, [https://doi.org/10.1145/1089023.1089026](https://doi.org/10.1145/1089023.1089026) (main theorem, stated in the abstract: dimension $n^{\Omega(1/D^2)}$ for distortion $D$, proved for series–parallel graph metrics).
- J. R. Lee and A. Naor, "Embedding the diamond graph in $L_p$ and dimension reduction in $L_1$", *Geometric and Functional Analysis* 14(4) (2004), 745–747, [https://doi.org/10.1007/s00039-004-0473-8](https://doi.org/10.1007/s00039-004-0473-8) (Theorem 1.1, Lemmas 2.1–2.2 and Corollary 1.2).
