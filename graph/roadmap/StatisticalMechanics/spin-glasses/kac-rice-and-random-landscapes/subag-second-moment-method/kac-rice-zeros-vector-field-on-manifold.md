# Kac–Rice formula for zeros of a vector field on a manifold

The expected number of points where a random vector field attains a fixed level, subject to an auxiliary mark, is an integral of the level density times a conditional absolute Jacobian determinant.

Let $M$ be a compact, oriented, $N$-dimensional $C^1$ manifold equipped with a $C^1$ Riemannian metric $g$. Let

$$
f:M\to\mathbb R^N,
\qquad
h:M\to\mathbb R^K
$$

be random fields, let $B\subset\mathbb R^K$ be open with boundary of dimension $K-1$, and fix $u\in\mathbb R^N$. Choose an orthonormal frame $E=(E_i)_{i=1}^N$, and write $\nabla f_E(t)=(E_i f^j(t))_{i,j=1}^N$. Assume Adler–Taylor's hypotheses:

1. $f$, $\nabla f_E$, and $h$ are almost surely continuous and have finite variances.
2. The marginal density $p_t(x)$ of $f(t)$ is continuous at $x=u$.
3. The conditional density of $f(t)$ given $(\nabla f_E(t),h(t))$ is bounded above and continuous at $u$, uniformly in $t$.
4. The conditional density of $\det\nabla f_E(t)$ given $f(t)=x$ is continuous for determinant values $z$ and levels $x$ in neighborhoods of $0$ and $u$, respectively, uniformly in $t\in M$.
5. The conditional density of $h(t)$ given $f(t)=x$ is continuous for every $z\in\mathbb R^K$ and for $x$ in a neighborhood of $u$, uniformly in $t\in M$.
6. The derivative moments obey

    $$
    \sup_{t\in M}\max_{1\le i,j\le N}\mathbb E|E_i f^j(t)|^N<\infty.
    $$

7. For each component of $h$, each component of $f$, and each derivative $E_i f^j$, let $\omega(\eta)$ be its modulus of continuity at scale $\eta$ with respect to the canonical metric induced by $g$. For every $\varepsilon>0$, each such modulus satisfies

    $$
    \mathbb P\{\omega(\eta)>\varepsilon\}=o(\eta^N)
    \qquad(\eta\downarrow0).
    $$

**Theorem (Adler–Taylor, 2007, Theorem 12.1.1).** If

$$
N_u=\#\{t\in M:f(t)=u,\ h(t)\in B\},
$$

then

$$
\mathbb E[N_u]
=\int_M p_t(u)\,
\mathbb E\!\left[|\det\nabla f_E(t)|\,\mathbf1_{\{h(t)\in B\}}\mid f(t)=u\right]
\,d\operatorname{vol}_g(t).
$$

The case $u=0$ is the zero-counting form used in Kac–Rice arguments.

## Depends on

- [Hausdorff measure](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md): the Hausdorff dimension of $\partial B$

## Proof depends on

- [Adler–Taylor Euclidean Kac–Rice expectation formula](../../../../Probability/random-fields/adler-taylor-euclidean-kac-rice-expectation-formula.md): the Euclidean theorem applied chart by chart

## Sources

- R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics, Springer, 2007, Theorem 12.1.1, pp. 302–303, [doi:10.1007/978-0-387-48116-6](https://doi.org/10.1007/978-0-387-48116-6).
- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), §4.1 and Appendix III, which adapt and verify the hypotheses for the paired-gradient field on Subag's manifold with boundary.
