# Laurent divisibility encodes integer multiplication

Let $R=\mathbb{Z}[X,X^{-1}]$ be the ring of finite sums of integer multiples of $X^r$, with $r\in\mathbb{Z}$, coefficientwise addition, and $X^rX^s=X^{r+s}$. Write $p\mid F$ when $F=pH$ for some $H\in R$. For any integers $z_1,z_2,z_3$, the equality $z_3=z_1z_2$ holds if and only if there are integers $z_4,\ldots,z_{12}$ satisfying all seven conditions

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

## Depends on

None.

## Proof depends on

- [Laurent divisibility encodes squaring and negation](laurent-divisibility-encodes-square.md)
- [Laurent divisibility encodes integer addition](laurent-divisibility-encodes-addition.md)

## Sources

- R. Dong, "Linear equations with monomial constraints and decision problems in abelian-by-cyclic groups", Proceedings of the 2025 Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2025), SIAM (2025), doi:10.1137/1.9781611978322.59; arXiv:2406.08480v3, Section 3, Lemma 3.4, equations (7)–(13), p. 7.
