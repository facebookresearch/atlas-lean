# Three-cluster positivity bounds pointed coefficients

**Lemma (Lee–Li–Zelevinsky, Proposition 1.5).** Let $b,c$ be positive integers and let $(x_m)_{m\in\mathbb Z}$ be the cluster variables of the coefficient-free rank-two cluster algebra $\mathcal A(b,c)$, indexed so that $x_0x_2=1+x_1^b$ and $x_1x_3=1+x_2^c$. Suppose $f\in\mathcal A(b,c)$ is pointed at $(a_1,a_2)\in\mathbb Z^2$, meaning that its Laurent expansion in $\{x_1,x_2\}$ has the form

$$
f=x_1^{-a_1}x_2^{-a_2}\sum_{p,q\ge0} e(p,q)x_1^{bp}x_2^{cq},
$$

where the integer coefficients have finite support and $e(0,0)=1$. Assume that the Laurent coefficients of $f$ are nonnegative in each of $\{x_0,x_1\}$, $\{x_1,x_2\}$, and $\{x_2,x_3\}$. For all nonnegative integers $p,q$ with $(p,q)\ne(0,0)$,

$$
e(p,q)\ge\max\left\{\sum_{k=1}^{p}(-1)^{k-1}e(p-k,q)\binom{a_2-cq+k-1}{k},\;\sum_{k=1}^{q}(-1)^{k-1}e(p,q-k)\binom{a_1-bp+k-1}{k}\right\}.
$$

An empty sum is zero, and $\binom{n}{k}=0$ unless $0\le k\le n$.

## Depends on

- [Rank-two exchange recurrence](../rank-two-seq.md)

## Sources

- Kyungyong Lee, Li Li and Andrei Zelevinsky, [*Greedy elements in rank 2 cluster algebras*](https://doi.org/10.1007/s00029-012-0115-1), *Selecta Mathematica (N.S.)* **20** (2014), no. 1, 57–82. [arXiv:1208.2391v3](https://arxiv.org/pdf/1208.2391v3), §1, Definition 1.2 and the binomial convention preceding Definition 1.3, p. 3; Proposition 1.5 and (1.6), pp. 3–4.
