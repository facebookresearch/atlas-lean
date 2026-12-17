# Adler–Taylor Euclidean Kac–Rice expectation formula

The expected number of points where a sufficiently regular random vector field on a compact Euclidean parameter set attains a fixed level, subject to an auxiliary mark, is the integral of the level density times a conditional absolute Jacobian determinant.

Let $N,K\ge1$. Let $T\subset\mathbb R^N$ be compact, with $\partial T$ of finite $(N-1)$-dimensional Hausdorff measure, and let $B\subset\mathbb R^K$ be open, with $\partial B$ of Hausdorff dimension $K-1$. Let

$$
f:T\to\mathbb R^N,
\qquad
g:T\to\mathbb R^K
$$

be random fields, fix $u\in\mathbb R^N$, and assume the first derivatives of $f$ exist almost surely. Write $\nabla f(t)=(\partial f^i(t)/\partial t_j)_{i,j=1}^N$. Suppose:

1. Every component of $f$, $\nabla f$, and $g$ is almost surely continuous on $T$ and has finite variance.
2. For every $t\in T$, the marginal density $p_t(x)$ of $f(t)$ exists and is continuous at $x=u$.
3. The conditional density of $f(t)$ given $(\nabla f(t),g(t))$ exists, is bounded above, and is continuous at $u$, uniformly in $t\in T$.
4. The conditional density of $\det\nabla f(t)$ given $f(t)=x$ is continuous for determinant values in a neighborhood of $0$ and levels $x$ in a neighborhood of $u$, uniformly in $t\in T$.
5. The conditional density of $g(t)$ given $f(t)=x$ is continuous for every value in $\mathbb R^K$ and for $x$ in a neighborhood of $u$, uniformly in $t\in T$.
6. The derivative moments satisfy

    $$
    \sup_{t\in T}\max_{1\le i,j\le N}
    \mathbb E\left|\frac{\partial f^i(t)}{\partial t_j}\right|^N<\infty.
    $$

7. For every $\varepsilon>0$, the Euclidean moduli of continuity $\omega(\eta)$ of every component of $f$, $\nabla f$, and $g$ satisfy

    $$
    \mathbb P\{\omega(\eta)>\varepsilon\}=o(\eta^N)
    \qquad(\eta\downarrow0).
    $$

**Theorem (Adler–Taylor, 2007, Theorem 11.2.1).** If

$$
N_u=\#\{t\in T:f(t)=u,\ g(t)\in B\},
$$

then

$$
\mathbb E[N_u]
=\int_T p_t(u)\,
\mathbb E\!\left[
|\det\nabla f(t)|\,\mathbf 1_{\{g(t)\in B\}}
\mid f(t)=u
\right]dt.
$$

## Depends on

- [Hausdorff measure](../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md): $\mathcal H^{N-1}(\partial T)<\infty$ and the Hausdorff dimension of $\partial B$

## Proof depends on

None.

## Sources

- R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics, Springer, 2007, Theorem 11.2.1, pp. 266–267, [doi:10.1007/978-0-387-48116-6](https://doi.org/10.1007/978-0-387-48116-6).
