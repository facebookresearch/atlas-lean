# Undecidability of linear kernel homomorphism density inequalities

Fix any class $\mathcal U$ of kernels that contains every kernel with range $\{0,1\}$. A kernel is a bounded symmetric measurable function $W:[0,1]^2\to\mathbb R$. Given a positive integer $k$, finite simple graphs $H_1,\ldots,H_k$, and rational coefficients $c_1,\ldots,c_k$ given by signed numerators and positive denominators, no algorithm decides whether

$$
\sum_{i=1}^k c_i\,t(H_i,W)\ge 0 \qquad\text{for every }W\in\mathcal U.
$$

Here $t(H,W)$ is the Lebesgue integral over $[0,1]^{V(H)}$ of the product of $W(x_u,x_v)$ over the edges $\{u,v\}$ of $H$. It uses the same formula as [homomorphism density in a graphon](../../../random-graphs/graph-limits/graphon-hom-density.md), without the restriction to nonnegative weights. The theorem applies even to integer inputs for the coefficients.

In particular the problem is undecidable for all kernels, all [graphons](../../../random-graphs/finitely-forcible-graphons/is-graphon.md), and the class $\mathcal W_a=\{W:\|W\|_\infty\le a\}$ for each fixed $a>0$. For the bound $a$, fix a positive rational $b\le a$. Test the original instance on the class of kernels $U$ with $bU\in\mathcal W_a$, which contains every kernel with range $\{0,1\}$. Since $t(H,bU)=b^{|E(H)|}t(H,U)$, that test is equivalent to testing the coefficients $c_i b^{-|E(H_i)|}$ on $\mathcal W_a$. Using a rational $b$ keeps the transformed input rational.

## Proof sketch

Apply the reciprocal-grid undecidability result to the polynomial obtained by substituting $1-x_i$ for every $x_i$. This changes the grid $\{1-1/n:n=1,2,\ldots\}$ into $\{1/n:n=1,2,\ldots\}$ and preserves integral coefficients and the number of variables, which is part of the input. The kernel-density construction turns each polynomial into an integer-coefficient inequality. A negative grid value gives a negative witness already among Boolean step graphons, whereas no negative grid value means the inequality holds for all kernels. Both implications therefore hold for every class $\mathcal U$ as in the statement. The paper states Theorem 1.3 with real coefficients; the reduction uses integral coefficients and gives the finite-input version above.

## Remarks

On graphons this is the graphon form of [Hatami and Norine's undecidability theorem for finite graphs](linear-graph-density-undecidability.md); the kernel theorem also allows negative weights. Products of densities are densities of disjoint unions, so rational polynomial inequalities and rational linear inequalities give equivalent decision problems. See also the [sums-of-squares certificate consequences](README.md#sums-of-squares-certificates-for-kernels).

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Graphon](../../../random-graphs/finitely-forcible-graphons/is-graphon.md), for the graphon specialization.
- [Homomorphism density in a graphon](../../../random-graphs/graph-limits/graphon-hom-density.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of polynomial nonnegativity on the reciprocal grid](reciprocal-grid-nonnegativity.md)
- [Encoding a reciprocal-grid sign test by kernel densities](reciprocal-grid-kernel-density-encoding.md)

## Sources

- G. Blekherman, A. Raymond and F. Wei, “Undecidability of polynomial inequalities in weighted graph homomorphism densities”, *Forum of Mathematics, Sigma* 12 (2024), e40, [doi:10.1017/fms.2024.19](https://doi.org/10.1017/fms.2024.19), pp. 2–3 and 11–12: the kernel classes, Theorem 1.3 and its rescaling paragraph, Lemmas 2.21–2.24, and the discussion of Problem 1.2 and Corollary 1.4. See also the fixed preprint [arXiv:2207.12378v1](https://arxiv.org/abs/2207.12378v1), §1 and §2.3.
