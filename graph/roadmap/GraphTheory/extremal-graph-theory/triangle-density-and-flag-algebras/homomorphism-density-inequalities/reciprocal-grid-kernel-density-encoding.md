# Encoding a reciprocal-grid sign test by kernel densities

Let $\ell\ge 2$ and $p\in\mathbb Z[x_2,\ldots,x_\ell]$. One can effectively construct a quantum graph $f_p$, a finite formal linear combination of finite simple graphs with integer coefficients, such that the following are equivalent:

1. $p(x_2,\ldots,x_\ell)<0$ for some $x_2,\ldots,x_\ell\in\{1/n:n=1,2,\ldots\}$.
2. $t(f_p,W)<0$ for some step graphon $W$ of a nonempty finite simple graph, with range $\{0,1\}$.
3. $t(f_p,W)<0$ for some bounded symmetric measurable kernel $W:[0,1]^2\to\mathbb R$.

For a graph $H$, $t(H,W)$ is the [homomorphism-density integral](../../../random-graphs/graph-limits/graphon-hom-density.md), extended linearly to quantum graphs.

## Proof sketch

Take the penalty polynomial $\bar p$ and let $A_q=t(N_{4,q},W)$, $B_q=t(N_{8,q},W)$ and $C_q=t(N_{12,q},W)$ for the necklaces with $q$-cliques. Substitute $x_q=B_q/A_q^2$, $y_q=C_q/A_q^3$ and clear denominators *before* evaluating on kernels. More explicitly, write

$$
\bar p(x,y)=\sum_{\alpha,\beta} b_{\alpha,\beta}\prod_{q=2}^{\ell}x_q^{\alpha_q}y_q^{\beta_q},\qquad
P(A,B,C)=\sum_{\alpha,\beta} b_{\alpha,\beta}
\prod_{q=2}^{\ell} A_q^{D-2\alpha_q-3\beta_q} B_q^{\alpha_q} C_q^{\beta_q}.
$$

The sums are over the finitely many nonzero coefficients, indexed by tuples of nonnegative exponents. Choose an integer $D>2\alpha_q+3\beta_q$ for every term and coordinate (take $D=1$ when $\bar p=0$). The strict inequality leaves a factor $A_q$ in every term. The coefficients are integers. A product of homomorphism densities is the density of the disjoint union of the source graphs, so expanding $P$ gives $f_p$.

If some $A_q=0$, its extra factor gives $t(f_p,W)=0$. Otherwise all $A_q$ are positive by the power-sum formula, and $t(f_p,W)=\bar p(x,y)\prod_q A_q^D$ has the sign of $\bar p(x,y)$. All these pairs lie in the reciprocal parabola region by the necklace profile theorem, so a negative value implies a negative grid value by the penalty lemma. In the other direction, a negative grid value gives a strictly negative value of $\bar p$ at the tuple with $y_q=x_q^2$. The Boolean approximation and continuity give a finite-graph step graphon for which $\bar p$ is still negative. Its nonzero fourth necklace densities, including that of the plain four-cycle at $q=2$, require at least one edge, while the diagonal vertex squares have value $0$. So its range is exactly $\{0,1\}$.

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Homomorphism density in a graphon](../../../random-graphs/graph-limits/graphon-hom-density.md), using the same integral for signed kernels.

## Proof depends on

- [A penalty polynomial for the reciprocal parabola region](reciprocal-parabola-penalty.md)
- [Necklace densities as eigenvalue power sums](necklace-density-power-sums.md)
- [Convex hull of the joint necklace density profile](necklace-profile-convex-hull.md)
- [Boolean graphons approximate independent necklace ratios](boolean-necklace-ratio-limits.md)

## Sources

- G. Blekherman, A. Raymond and F. Wei, “Undecidability of polynomial inequalities in weighted graph homomorphism densities”, *Forum of Mathematics, Sigma* 12 (2024), e40, [doi:10.1017/fms.2024.19](https://doi.org/10.1017/fms.2024.19), pp. 2, 6, 9–12: disjoint-union multiplication, Definition 2.4, Proposition 2.15 and Lemmas 2.23–2.24. The clearing exponent is chosen from the monomials of $\bar p$ rather than the printed $3\deg(p)$ in (2.5), which does not account for the sixth powers in the penalty construction.
