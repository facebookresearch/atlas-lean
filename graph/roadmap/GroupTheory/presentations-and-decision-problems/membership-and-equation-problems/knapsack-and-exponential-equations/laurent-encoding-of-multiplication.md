# Encoding integer multiplication by Laurent polynomial divisibility

Let $R=\mathbb{Z}[X,X^{-1}]$ be the ring of finite integer linear combinations of powers $X^j$, $j\in\mathbb{Z}$, of an indeterminate $X$, and interpret $p\mid q$ as $q\in pR$. For arbitrary integers $z_1,z_2,z_3$, one has $z_3=z_1z_2$ if and only if there exist integers $z_4,\ldots,z_{12}$ satisfying all seven conditions:

$$
\begin{aligned}
(X-1)^3 &\mid X^{z_1}+(1-X)X^{z_4}+X^{z_{10}}+X-3,\\
(X-1)^3 &\mid X^{z_2}+(1-X)X^{z_5}+X^{z_{11}}+X-3,\\
(X-1)^2 &\mid X^{z_4}+X^{z_5}-X^{z_6}-1,\\
(X-1)^2 &\mid X^{z_1}+X^{z_2}-X^{z_7}-1,\\
(X-1)^3 &\mid X^{z_7}+(1-X)X^{z_8}+X^{z_{12}}+X-3,\\
(X-1)^2 &\mid 2X^{z_3}-X^{z_9}-1,\\
(X-1)^2 &\mid X^{z_6}+X^{z_9}-X^{z_8}-1.
\end{aligned}
$$

Here $pR=\{pr:r\in R\}$.

## Depends on

None.

## Proof depends on

- [Encoding integer squaring by Laurent polynomial divisibility](laurent-encoding-of-squaring.md)
- [Encoding integer addition by Laurent polynomial divisibility](laurent-encoding-of-addition.md)

## Sources

- R. Dong, "Linear equations with monomial constraints and decision problems in abelian-by-cyclic groups", Proceedings of the 2025 Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2025), SIAM (2025), doi:10.1137/1.9781611978322.59; arXiv:2406.08480v3, Lemma 3.4, equations (7)–(13), p. 7.
