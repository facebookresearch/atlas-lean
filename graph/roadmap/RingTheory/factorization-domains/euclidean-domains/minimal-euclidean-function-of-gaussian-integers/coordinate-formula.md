# A coordinate formula for the least Euclidean function on the Gaussian integers

Let $z=a+bi$ be a nonzero Gaussian integer, with $a,b\in\mathbb Z$ and $i^2=-1$. Write $\phi(z)$ for the pointwise minimum at $z$ of the Euclidean functions on $\mathbb Z[i]$. Here a Euclidean function assigns a nonnegative integer to each nonzero Gaussian integer. For nonzero $u,v$ it must admit a division $u=qv+r$ in $\mathbb Z[i]$ with $r=0$ or with the value at $r$ strictly less than the value at $v$.

Let $j$ be the greatest nonnegative integer such that $2^j$ divides both $a$ and $b$. Define $w_{2k}=3\cdot 2^k$ and $w_{2k+1}=4\cdot 2^k$ for every $k\ge0$. Let $m$ be the least nonnegative integer satisfying

$$
\frac{\max\{|a|,|b|\}}{2^j}\le w_m-2.
$$

Then the minimal Euclidean function is given by

$$
\phi(a+bi)=
\begin{cases}
m+2j & \text{if } (|a|+|b|)/2^j\le w_{m+1}-3,\\
m+2j+1 & \text{if } (|a|+|b|)/2^j>w_{m+1}-3.
\end{cases}
$$

## Depends on

- [Euclidean division in the Gaussian integers](../gaussian-euclidean.md), for the ring and an example of a Euclidean function, not the value of the minimum.
- [A natural-number Euclidean function on an integral domain](../euclidean-division.md), for division with smaller remainder. Graves uses the division condition alone, not multiplicative monotonicity as a separate hypothesis.

## Proof depends on

- [Units of the Gaussian integers](../../../../NumberTheory/algebraic-number-theory/quadratic-fields/gaussian-primes/gaussian-int-is-unit-iff.md), for the nonzero digits. Lenstra’s characterization, as recalled by Graves in (1), v1 p. 1, identifies the nonzero elements of value at most $n$ with the nonzero sums of $(1+i)^s$ for $0\le s\le n$ with coefficients in $\{0,1,-1,i,-i\}$.
- Graves, Definition 2.1 and Theorem 2.2 (v1, p. 2): after removing the largest common power of two from the coordinates, membership in a digit stage is described by bounds on both the larger absolute coordinate and the sum of the absolute coordinates. The disjoint decomposition in Theorem 2.2 shifts the stage by $2j$.
- Graves, §3 (v1, pp. 6–7), tests the sum of the normalized coordinates against $w_{m+1}-3$ to distinguish the first possible stage from the next one, using $w_{m+2}=2w_m$.

## Expansion

Use the digit stages and their coordinate bounds to identify the first stage containing the given nonzero element, as in the proof of Theorem 1.2.

## Related results

- [The first division stage gives the least Euclidean norm](https://github.com/facebookresearch/atlas-lean/blob/b5a91411d74e9af8269a28b58477a0ec963e1dd6/graph/roadmap/RingTheory/factorization-domains/euclidean-domains/minimal-euclidean-norms-and-their-order-types/first-entry-in-the-division-stages.md), for the general stage characterization rather than the Gaussian coordinate formula.

## Sources

- Hester Graves, [*The minimal Euclidean function on the Gaussian integers*](https://doi.org/10.1016/j.indag.2022.09.005), *Indagationes Mathematicae* **34** (2023), no. 1, 78–88. Locators refer to [arXiv:2110.13112v1](https://arxiv.org/pdf/2110.13112v1): §1, Definition 1.1 and Theorem 1.2, p. 2; proof in §3, pp. 6–7. As recalled on p. 1, the pointwise-minimum theorem is due to Motzkin and the Gaussian digit-stage characterization is due to H. W. Lenstra Jr.; the coordinate formula above is Graves’s.
