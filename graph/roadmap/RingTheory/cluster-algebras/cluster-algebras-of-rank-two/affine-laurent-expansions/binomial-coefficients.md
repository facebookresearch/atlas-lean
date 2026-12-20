# Binomial coefficients in the affine rank-two Laurent expansions

In the coefficient-free rank-two cluster algebra over $\mathbb Z$ with exchange exponents $b=c=2$, start with independent variables $x_1,x_2$ in the field $\mathbb Q(x_1,x_2)$. The cluster variables are indexed by $m\in\mathbb Z$ and satisfy $x_{m-1}x_{m+1}=1+x_m^2$. Define $s_0=1$, $s_1=x_0x_3-x_1x_2$ and $s_n=s_1s_{n-1}-s_{n-2}$ for $n\ge2$.

For every integer $n\ge0$ the two expansions are

$$x_{n+3}=\frac{1}{x_1^{n+1}x_2^n}\left(x_2^{2(n+1)}+\sum_{\substack{q,r\ge 0\\ q+r\le n}}\binom{n-r}{q}\binom{n+1-q}{r}x_1^{2q}x_2^{2r}\right),$$

$$s_n=\frac{1}{x_1^n x_2^n}\sum_{\substack{q,r\ge 0\\ q+r\le n}}\binom{n-r}{q}\binom{n-q}{r}x_1^{2q}x_2^{2r}.$$

Both sums are indexed by integers. Only the numerator for $x_{n+3}$ has the separate monomial $x_2^{2(n+1)}$; its exponents are outside the indicated sum.

## Depends on

- [Initial cluster of the ambient field](../../seed-mutation-and-the-laurent-phenomenon/initial-cluster.md)
- [Rank-two exchange recurrence](../rank-two-seq.md), for the exchange relation in the initial variables.
- [Laurent polynomials in the initial cluster](../../seed-mutation-and-the-laurent-phenomenon/laurent-subalgebra.md)
- [The auxiliary sequence in affine rank two](the-auxiliary-sequence-in-affine-rank-two.md) for the sequence $s_n$.
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md) for the ordinary binomial coefficients.

## Proof depends on

- [Coupled recurrences in affine rank two](coupled-recurrences-in-affine-rank-two.md)
- [Pascal's rule for binomial coefficients](../../../../NumberTheory/linear-recurrences/fibonacci-lucas-numbers/binomial-sums-of-fibonacci-and-lucas-numbers/choose-succ-int.md), for the identity relating adjacent binomial coefficients.
- [Well-founded induction](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md), for induction on $n$.

## Expansion

Prove the coupled recurrences for $n\ge1$, with initial values $s_0=1$ and $x_3=(1+x_2^2)/x_1$:

$$x_1x_{n+3}=s_n+x_2x_{n+2},\qquad x_2s_n=x_{n+2}+x_1s_{n-1}.$$

## Related results

- [Cluster monomials are the canonical positive basis in finite rank two](https://github.com/facebookresearch/atlas-lean/blob/dd43897ee1d37e1f21534399f80657189b129e72/graph/roadmap/RingTheory/cluster-algebras/cluster-algebras-of-rank-two/cluster-monomials-as-a-positive-basis-in-finite-rank-two.md), the positive basis in finite types, not this affine Laurent expansion.

## Sources

- Andrei Zelevinsky, [*Semicanonical basis generators of the cluster algebra of type $A_1^{(1)}$*](https://doi.org/10.37236/1005), *Electronic Journal of Combinatorics* **14** (2007), no. 1, N4. Locators refer to [arXiv:math/0606775v1](https://arxiv.org/abs/math/0606775v1): setup (1)–(2), p. 1; Theorem 2.2, (7)–(8), p. 2; proof in §4, pp. 3–4. Zelevinsky credits these formulas to Caldero–Zelevinsky, Theorems 4.1 and 5.2, and gives the proof here.
