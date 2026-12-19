# Greedy coefficient rule in rank two

Let $b,c$ be positive integers and $(a_1,a_2)\in\mathbb Z^2$. An integer array $e$ on $\mathbb Z_{\ge0}^2$ satisfies the **greedy coefficient rule** if $e(0,0)=1$ and, for every $(p,q)\ne(0,0)$,

$$e(p,q)=\max\!\left\{\sum_{k=1}^p(-1)^{k-1}e(p-k,q)\binom{a_2-cq+k-1}{k},\quad \sum_{k=1}^q(-1)^{k-1}e(p,q-k)\binom{a_1-bp+k-1}{k}\right\}.$$

An empty sum is zero. For integers $N,k$, use the ordinary binomial coefficient if $0\le k\le N$ and zero otherwise, including when $N<0$.

An element of the coefficient-free rank-two cluster algebra $\mathcal A(b,c)$ is **greedy** at $(a_1,a_2)$ if it has a pointed Laurent expansion at that pair whose array satisfies this rule. The rule alone makes sense for arrays without a support restriction.

## Depends on

- [Pointed Laurent expansion in a rank-two cluster algebra](pointed-laurent-expansion.md)
- [Integer binomial coefficient](../../../../Combinatorics/binomial-coefficients/binomial-sums/dixon-s-identity/int-binom.md), with the same zero convention and the integral value viewed in $\mathbb Z$.

## Proof depends on

None. This is a definition.

## Sources

- Kyungyong Lee, Li Li and Andrei Zelevinsky, [*Greedy elements in rank 2 cluster algebras*](https://arxiv.org/pdf/1208.2391v3), arXiv:1208.2391v3 (2012), §1, Definitions 1.2–1.3, (1.4)–(1.5) and the conventions before Definition 1.3, p. 3. The acknowledgments on p. 23 credit the greedy definition to an unpublished manuscript by Paul Sherman and Andrei Zelevinsky (not read; unverified).
- Kyungyong Lee, Li Li and Andrei Zelevinsky, [*Greedy elements in rank 2 cluster algebras*](https://doi.org/10.1007/s00029-012-0115-1), *Selecta Mathematica (N.S.)* **20** (2014), no. 1, 57–82 (not read; unverified).
