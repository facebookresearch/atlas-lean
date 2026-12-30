# The quantum greedy recurrence: uniqueness, bar invariance and the value at one

Let $b,c$ be positive integers, $(a_1,a_2)\in\mathbb Z^2$, $D=\mathbb Z[v^{\pm1}]$ and $[s]_+=\max(s,0)$. An array $e:\mathbb Z_{\ge0}^2\to D$ satisfies the *quantum greedy recurrence* at $(a_1,a_2)$ if $e(0,0)=1$ and, for every $(p,q)\ne(0,0)$, with the [symmetric binomial coefficients](../../../../Combinatorics/symmetric-functions-q-analogues/gaussian-binomial-coefficients/symmetric-gaussian-binomial.md),

$$
e(p,q)=\sum_{k=1}^p(-1)^{k-1}e(p-k,q)\binom{[a_2-cq]_++k-1}k_{\!v^b}^{\mathrm{sym}}\quad\text{if }ca_1q\le ba_2p,
$$

$$
e(p,q)=\sum_{k=1}^q(-1)^{k-1}e(p,q-k)\binom{[a_1-bp]_++k-1}k_{\!v^c}^{\mathrm{sym}}\quad\text{if }ca_1q\ge ba_2p .
$$

Empty sums are $0$, and both equations are required if $ca_1q=ba_2p$.

1. There is at most one such array.
2. Its entries do not change when $v$ is replaced by $v^{-1}$. Suppose that it has finite support. In the quantum torus over $D$ with the invertible generators $X_1,X_2$ and $X_2X_1=v^2X_1X_2$ put $X^{(i,j)}=v^{ij}X_1^iX_2^j$. Then the element $\sum_{p,q}e(p,q)X^{(-a_1+bp,\,-a_2+cq)}$ is fixed by the bar involution, which fixes $X_1,X_2$, sends $v$ to $v^{-1}$ and reverses products.
3. The integers $e(p,q)|_{v=1}$ satisfy the same recurrence with the ordinary binomial coefficients in place of the symmetric ones, and they form the only integer array that does and has the value $1$ at $(0,0)$.

The existence of the array is not part of the statement.

The two sums at $v=1$ are those of the [greedy coefficient rule](../the-greedy-basis-of-a-rank-two-cluster-algebra/greedy-coefficient-rule.md), which takes their maximum. So the array at $v=1$ is that of the commutative greedy element at $(a_1,a_2)$ if the maximum there is attained by the first sum whenever $ca_1q\le ba_2p$ and by the second one whenever $ca_1q\ge ba_2p$. This property of the commutative array is not proved here.

## Depends on

- [Symmetric normalization of the Gaussian binomial coefficient](../../../../Combinatorics/symmetric-functions-q-analogues/gaussian-binomial-coefficients/symmetric-gaussian-binomial.md)

## Proof depends on

- [Symmetric normalization of the Gaussian binomial coefficient](../../../../Combinatorics/symmetric-functions-q-analogues/gaussian-binomial-coefficients/symmetric-gaussian-binomial.md), items 2 and 3
- [Well-founded induction](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md), on $p+q$

## Expansion

- Compare the recurrence with Definition 1.6 and Theorem 1.7 of the article cited below.
- Give the two branches of the commutative greedy array a page, from (1.18) of K. Lee, L. Li and A. Zelevinsky, *Greedy elements in rank 2 cluster algebras*, arXiv:1208.2391v3.

## Sources

- Kyungyong Lee, Li Li, Dylan Rupel and Andrei Zelevinsky, *The existence of greedy bases in rank 2 quantum cluster algebras*, *Advances in Mathematics* **300** (2016), 360–389, DOI `10.1016/j.aim.2016.03.022`; in [arXiv:1405.2414v1](https://arxiv.org/abs/1405.2414v1), Definition 1.6, (1.5) and Theorem 1.7, p. 5, for the recurrence.
- The three items and their proofs are derived here.
