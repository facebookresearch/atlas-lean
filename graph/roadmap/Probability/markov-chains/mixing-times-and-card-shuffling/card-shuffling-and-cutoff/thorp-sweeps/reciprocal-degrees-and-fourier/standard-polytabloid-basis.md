# The standard polytabloid basis of a Specht module

Throughout, $\lambda$ is a partition of $n$, $M^\lambda$ is the complex permutation module on the row tabloids of shape $\lambda$ with the Hermitian inner product making the tabloids orthonormal, $C(t)$ is the column stabilizer of a $\lambda$-tableau $t$, $b_t=\sum_{h\in C(t)}\operatorname{sgn}(h)h$, the polytabloid is $e(t)=\{t\}b_t$, and $S^\lambda\subseteq M^\lambda$ is their span, as in [the Specht subrepresentation](../../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/specht-subrepresentation.md), where the span is written `Specht`. Write $\lambda'$ for the conjugate partition, so that $\lambda'_i$ is the length of column $i$, and $S^\lambda_{\mathbb Z}$ for the integral Specht module, the $\mathbb Z$-span of the polytabloids in the integral permutation module. The source states this theorem over an arbitrary field; only the complex case is recorded here.

The polytabloids of the standard $\lambda$-tableaux, those whose entries increase along rows and down columns, form a basis of $S^\lambda$. Hence $\dim S^\lambda$ is the number $f^\lambda$ of [standard $\lambda$-tableaux](../../../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/syt-count.md).

Its two halves are proved differently.

For the independence, order the tabloids by declaring $\{t\}>\{s\}$ when the greatest number lying in different rows of the two lies in a lower row of $\{t\}$ than of $\{s\}$; this is a total order. For a standard $t$, every non-identity $h\in C(t)$ gives $\{t\}>\{th\}$, so $\{t\}$ is the greatest tabloid occurring in $e(t)$, and distinct standard tableaux are row standard and so give distinct tabloids. A non-trivial dependency among standard polytabloids therefore has a greatest tabloid occurring in exactly one of them, with a non-zero coefficient, which contradicts the independence of the tabloids.

For the spanning, work in $S^\lambda_{\mathbb Z}$. For a $\lambda$-tableau $t$, a set $X$ of entries of column $i$ and a set $Y$ of entries of column $i+1$ with $|X|+|Y|>\lambda'_i$, write $S_{X\cup Y}=\bigsqcup_j(S_X\times S_Y)g_j$ and let $G_{X,Y}=\sum_j\operatorname{sgn}(g_j)\,g_j$ be the corresponding Garnir element; then $e(t)G_{X,Y}=0$. Order the column standard tableaux by declaring $t\succ s$ when the greatest number lying in different columns of the two lies in a column further to the right in $t$ than in $s$. Induction on that order, with the Garnir relation applied to a row that fails to increase, rewrites each $e(s)$ as an integral combination of standard polytabloids.

## Depends on

- [Tabloid space](../../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/tabloid-space.md), for $M^\lambda$
- [Polytabloid](../../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/polytabloid.md), for $e(t)$
- [Specht subrepresentation](../../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/specht-subrepresentation.md), for $S^\lambda$
- [Standard Young tableaux](../../../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/syt-count.md), for $f^\lambda$

## Sources

- M. Wildon, [*Representation theory of the symmetric group*](https://www.ma.rhul.ac.uk/~uvah099/Maths/Sym/SymGroup2014.pdf), lecture notes dated first term 2011/12 and revised October 2013, in the file `SymGroup2014.pdf` whose PDF was produced on 5 April 2018; read 12 December 2026: Theorem 6.2, the Standard Basis Theorem, with §6.1 and Definition 6.3 for the independence; Definition 6.6, Theorem 6.8 with its hypothesis $|X|+|Y|>\lambda'_i$, Definition 6.9 and Lemma 6.10 for the Garnir relations and the straightening; and Corollary 6.13 for the dimension.
