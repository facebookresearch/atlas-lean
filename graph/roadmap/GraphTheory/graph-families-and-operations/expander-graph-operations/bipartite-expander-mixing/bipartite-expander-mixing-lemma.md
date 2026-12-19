# Bipartite expander mixing lemma for regular bipartite multigraphs

Let $L$ and $R$ be finite types, let $D\ge1$, and encode a
$D$-regular bipartite multigraph by a bijection $B$ from the left darts
$L\times\{0,\ldots,D-1\}$ to the right darts $R\times\{0,\ldots,D-1\}$. The two sides have the
same size $N$, possibly $0$. For any sets $U\subseteq L$ and $T\subseteq R$, write $e(U,T)$ for
the number of left darts $(x,i)$ with $x\in U$ whose right endpoint lies in $T$: the number of
edges between $U$ and $T$, counting parallel edges separately. Let $\sigma_2$ be the normalized
nontrivial singular value of $B$: the infimum of the reals $c\ge0$ with $\|Wf\|\le c\,\|f\|$ for
every function $f$ of mean zero on $R$, where $W$ sends $f$ to its averages over the darts at
each left vertex and both norms are root-mean-square norms. Then
$\left|e(U,T)-D|U|\,|T|/N\right|\le\sigma_2 D\sqrt{|U|\,|T|}$. Both sets may be empty; when
$N=0$, the quotient is interpreted as zero.

## Remarks

Other pages state these related results. [Nontrivial singular value of the bipartite walk](sigma.md)
defines $\sigma_2$ in full, and [Double cover of a regular multigraph](sigma-double-cover.md) states
that the bipartite double cover of a finite regular multigraph of positive degree has $\sigma_2$
equal to the absolute spectral expansion of that multigraph.

## Sources

- [S. De Winter, J. Schillewaert and J. Verstraete, *Large incidence-free sets in geometries* (§3.2, Lemma 8, p. 7)](<https://www.combinatorics.org/ojs/index.php/eljc/article/view/v19i4p24>) state a density-corrected inequality for simple biregular bipartite graphs (every left vertex of degree $a$, every right vertex of degree $b$). The equal-degree multigraph form with parallel edges counted separately is proved here.
- [S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications* (§2.4, Lemma 2.5, p. 454)](<https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/HLW06/hlw06.pdf>) give the mixing bound for two subsets of one regular graph, using the absolute nontrivial adjacency eigenvalue. The dart-bijection form with a normalized singular value, equal side sizes and the empty case is not stated in the cited lemma and is proved here.
- [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (web draft of 8 January 2007, §7.B.2, Lemma 7.37, p. 141)](<https://theory.cs.princeton.edu/complexity/book.pdf>) give the bound $\left||E(S,T)|-d|S|\,|T|/n\right|\le\lambda d\sqrt{|S|\,|T|}$ for two subsets $S,T$ of one $d$-regular $n$-vertex graph whose parameter $\lambda(G)$, the norm of the normalized adjacency matrix on vectors orthogonal to the uniform distribution (§7.A.1, Definition 7.25, p. 135), is at most $\lambda<1$ (Definition 7.31, p. 139). The dart-bijection form for two vertex types, with equal side sizes and the empty case, is not stated in the cited lemma and is proved here.
