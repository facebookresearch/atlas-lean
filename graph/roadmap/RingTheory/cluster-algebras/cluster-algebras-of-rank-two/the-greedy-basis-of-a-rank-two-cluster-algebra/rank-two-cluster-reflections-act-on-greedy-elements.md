# Rank-two cluster reflections act on greedy elements

**Theorem (Lee–Li–Zelevinsky, Proposition 1.8).** Let $b,c$ be positive integers. In the coefficient-free rank-two cluster algebra $\mathcal A(b,c)$, write $x[a_1,a_2]$ for the greedy element at $(a_1,a_2)\in\mathbb Z^2$ relative to the initial cluster $\{x_1,x_2\}$. Index the cluster variables $(x_m)_{m\in\mathbb Z}$ so that $x_0x_2=1+x_1^b$ and $x_1x_3=1+x_2^c$. For each integer $r$, let $\sigma_r$ be the involutive algebra automorphism given by $\sigma_r(x_m)=x_{2r-m}$.

Every $\sigma_r$ preserves the set of greedy elements. Writing $[t]_+=\max(t,0)$, the two reflections $\sigma_1$ and $\sigma_2$ act on the labels by

$$
\begin{aligned}
\sigma_1(x[a_1,a_2])&=x[a_1,c[a_1]_+-a_2],\\
\sigma_2(x[a_1,a_2])&=x[b[a_2]_+-a_1,a_2].
\end{aligned}
$$

## Depends on

- [Existence and uniqueness for the greedy coefficient recurrence](pointed-coefficients-determine-a-greedy-element.md)
- [Rank-two exchange recurrence](../rank-two-seq.md)

## Sources

- Kyungyong Lee, Li Li and Andrei Zelevinsky, [*Greedy elements in rank 2 cluster algebras*](https://doi.org/10.1007/s00029-012-0115-1), *Selecta Mathematica (N.S.)* **20** (2014), no. 1, 57–82. [arXiv:1208.2391v3](https://arxiv.org/pdf/1208.2391v3), §1, the paragraph preceding Proposition 1.8 and Proposition 1.8, (1.8), p. 4.
