# Convex hull of the joint necklace density profile

Let $\ell\ge 2$ and let $\mathcal U$ be any class of bounded symmetric measurable kernels $W:[0,1]^2\to\mathbb R$ that contains all kernels with range $\{0,1\}$. For $c\ge 3$ and $q\ge 2$, let $N_{c,q}$ be the cycle of length $c$ with each edge enlarged to a $q$-clique by adjoining $q-2$ private vertices. For a kernel $W\in\mathcal U$ with $t(N_{4,q},W)\ne 0$ for every $2\le q\le\ell$, form the tuple of pairs $(x_q(W),y_q(W))_{q=2}^{\ell}$, where

$$
x_q(W)=\frac{t(N_{8,q},W)}{t(N_{4,q},W)^2},\qquad
 y_q(W)=\frac{t(N_{12,q},W)}{t(N_{4,q},W)^3}.
$$

Here $t$ is the [homomorphism-density integral](../../../random-graphs/graph-limits/graphon-hom-density.md). Let $D_\ell(\mathcal U)$ be the Euclidean closure of the set of these tuples. Put

$$
R=\operatorname{conv}\bigl(\{(0,0)\}\cup\{(1/n,1/n^2):n=1,2,\ldots\}\bigr).
$$

Then $\operatorname{conv}D_\ell(\mathcal U)=R^{\ell-1}$, the Cartesian product of $\ell-1$ copies of $R$. The theorem does not assert that the profile itself is convex.

## Proof sketch

For every admissible $W$ and each $q$, normalize the fourth powers of the eigenvalues from the necklace power-sum formula by their sum. The resulting nonnegative sequence has sum $1$, and its second and third power sums are $x_q(W)$ and $y_q(W)$. The moment bound of Claim 2.11, used in Claim 2.12, puts this pair in $R$. Since $R$ is closed and convex, this gives the inclusion in $R^{\ell-1}$ even after taking the closure and convex hull.

Conversely, every tuple of positive reciprocal points is a limit along Boolean step graphons in $\mathcal U$. Closedness also admits tuples with any of those points replaced by $(0,0)$, by sending the corresponding reciprocal indices to infinity. Convex combinations then give the product: express each coordinate pair as a convex combination of these generators and use the products of the coordinate weights for the tuples.

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Homomorphism density in a graphon](../../../random-graphs/graph-limits/graphon-hom-density.md), using the same integral for signed kernels.

## Proof depends on

- [Necklace densities as eigenvalue power sums](necklace-density-power-sums.md)
- [The region bounded by reciprocal parabola secants](reciprocal-parabola-region.md), for closedness.
- [Second and third power sums of probability sequences](probability-power-sum-region.md)
- [Boolean graphons approximate independent necklace ratios](boolean-necklace-ratio-limits.md)

## Sources

- G. Blekherman, A. Raymond and F. Wei, “Undecidability of polynomial inequalities in weighted graph homomorphism densities”, *Forum of Mathematics, Sigma* 12 (2024), e40, [doi:10.1017/fms.2024.19](https://doi.org/10.1017/fms.2024.19), pp. 5–9: Theorem 1.6, Definitions 2.6 and 2.13–2.14, Lemma 2.9, Claims 2.10–2.12 and Proposition 2.15. Theorem 1.6 is Theorem 1.5 in [arXiv:2207.12378v1](https://arxiv.org/abs/2207.12378v1).
