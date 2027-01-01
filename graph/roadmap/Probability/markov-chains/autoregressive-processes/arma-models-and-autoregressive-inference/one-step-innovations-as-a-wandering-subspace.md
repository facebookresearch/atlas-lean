# One-step innovations as a wandering subspace

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$ and let $(X_t)_{t\in\mathbb Z}$ be a centered weakly stationary process on a probability space $(\Omega,\mathcal F,\mathbb P)$. Thus $X_t\in L^2(\mathbb P;\mathbb K)$, $\mathbb E X_t=0$, and $\mathbb E[X_t\overline{X_s}]$ depends only on $t-s$. Use the inner product $\langle Y,W\rangle=\mathbb E[\overline Y W]$, linear in the second argument. All equalities of random variables are in $L^2$.

For each integer $t$, let $M_t$ be the closed $\mathbb K$-linear span of the $X_s$ with $s\le t$. Write $P_M$ for orthogonal projection onto a closed subspace $M$. The one-step innovation is

$$
Z_t=X_t-P_{M_{t-1}}X_t.
$$

The backward shift $B_t:M_t\to M_t$ sending $X_s$ to $X_{s-1}$ for $s\le t$ is a linear isometry with range $M_{t-1}$. It satisfies $B_t Z_t=Z_{t-1}$. Its wandering subspace is the orthogonal complement of its range within $M_t$. More precisely,

$$
M_t\cap M_{t-1}^{\perp}=\mathbb K Z_t,\qquad M_t=M_{t-1}\oplus\mathbb K Z_t.
$$

Here $M_{t-1}^{\perp}$ is taken in $L^2$. In particular $Z_t\in M_t$ and $Z_t\perp M_{t-1}$. The summand $\mathbb K Z_t$ is the zero subspace if $X_t\in M_{t-1}$.

## Depends on

- [Past spaces and the backward shift of a weakly stationary process](stationary-past-spaces-and-backward-shift.md)
- [The inner product in $L^2$](../../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md)
- [Closed subspaces as ranges of orthogonal projections](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md) and [orthogonal complement](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Wandering subspace of an isometry](../../../../Analysis/operator-theory/bounded-operators/wold-decomposition/wandering-sub.md)

## Proof depends on

- [A complete subspace has an orthogonal projection](../../../../Analysis/hilbert-spaces/of-complete-space.md)
- [Wandering subspace and range are complementary](../../../../Analysis/operator-theory/bounded-operators/wold-decomposition/is-compl-wandering.md)
- [Finite-dimensional subspaces are complete](../../../../Topology/topological-modules/complete-of-finite-dimensional.md) for the span of the residual

## Sources

The wandering subspace description and the shift identity are derived here.

- For context only, on the white-noise property of innovations of positive variance: P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, Springer, 1991, Theorem 5.7.1, <https://doi.org/10.1007/978-1-4419-0320-4> (not read; unverified).
