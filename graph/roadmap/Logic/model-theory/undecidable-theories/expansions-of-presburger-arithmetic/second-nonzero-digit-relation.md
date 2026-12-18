# The second nonzero digit relation for powers of two bases

Let $\mathbb N=\{0,1,2,\ldots\}$ and let $k,\ell\ge 2$ be multiplicatively independent integers. For $b\in\{k,\ell\}$ put $b^{\mathbb N}=\{b^j:j\in\mathbb N\}$. Define $S\subseteq\mathbb N^2$ by

$$
(x,y)\in S\quad\Longleftrightarrow\quad x\in k^{\mathbb N},\quad y\in\ell^{\mathbb N},\quad \exists z\in k^{\mathbb N}\;(x<z\ \land\ z+x\le y<z+kx).
$$

Here $kx$ is the sum of $k$ copies of $x$, $a\le b$ abbreviates $\exists t\in\mathbb N\,(a+t=b)$, and $a<b$ means $a\le b$ and $a\ne b$. For $x\in k^{\mathbb N}$, write $S(x)=\{y\in\ell^{\mathbb N}:(x,y)\in S\}$. In the usual base-$k$ expansion of $y$, the test requires leading digit $1$ at place value $z$ and the next nonzero digit at place value $x$. A number with only one nonzero digit therefore belongs to no fiber.

## Depends on

- [Multiplicatively independent bases](../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/bases-multiplicatively-independent.md)

## Proof depends on

None.

## Sources

- P. Hieronymi and C. Schulz, "A strong version of Cobham's theorem", Proceedings of STOC 2022 (2022), pp. 1172–1179, doi:10.1145/3519935.3519958; arXiv:2110.11858v2, Section 1, footnote 1, and Section 3, Definition 3.1 and Lemma 3.3, p. 8.
