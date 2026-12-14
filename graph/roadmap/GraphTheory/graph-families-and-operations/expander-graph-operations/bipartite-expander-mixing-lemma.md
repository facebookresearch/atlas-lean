# Bipartite expander mixing lemma for regular bipartite multigraphs

A $D$-regular bipartite multigraph between finite sets $L$ and $R$ is given by a bijection between left darts $L \times [D]$ and right darts $R \times [D]$; for $D \ge 1$ this forces $|L| = |R| = N$, and $D \ge 1$ is assumed. Let $W_{\mathrm{left}}$ average a function on $R$ over the left neighbours, and let $\sigma_2$, the normalized nontrivial singular value, be the operator norm of $W_{\mathrm{left}}$ on mean-zero functions. Then for all $U \subseteq L$ and $T \subseteq R$, with $e(U, T)$ the number of edges between them counted with multiplicity (both sets may be empty),

$$\Bigl| e(U, T) - \frac{D\, |U|\, |T|}{N} \Bigr| \le \sigma_2\, D \sqrt{|U|\,|T|}.$$

## Sources

- S. De Winter, J. Schillewaert and J. Verstraete, "Large incidence-free sets in geometries", *Electronic Journal of Combinatorics* 19(4) (2012), P24, [§3.2, Lemma 8, p. 7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i4p24/pdf#page=7), state a density-corrected inequality for simple biregular bipartite graphs; the equal-degree multigraph form with parallel edges counted separately is derived here.
- S. Hoory, N. Linial, A. Wigderson, "Expander Graphs and Their Applications", Bulletin of the American Mathematical Society, 2006, [§2.4, Lemma 2.5, p. 454](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/HLW06/hlw06.pdf#page=16), give the mixing bound for two subsets of one regular graph; the dart-bijection form with a normalized singular value is derived here.
- S. Arora, B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009.
