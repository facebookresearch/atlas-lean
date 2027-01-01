# Innovation covariance and constant lag pairings

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$. On a probability space $(\Omega,\mathcal F,\mathbb P)$ let $(X_t)_{t\in\mathbb Z}$ be centered and weakly stationary: each $X_t$ belongs to $L^2(\mathbb P;\mathbb K)$, has mean zero, and $\mathbb E[X_t\overline{X_s}]$ depends only on $t-s$. Use $\langle Y,W\rangle=\mathbb E[\overline Y W]$.

Write $M_t$ for the closed $\mathbb K$-linear span of the observations $X_s$ with $s\le t$, and $P_{M_t}$ for the orthogonal projection onto $M_t$. Put

$$
Z_t=X_t-P_{M_{t-1}}X_t,\qquad \sigma^2=\mathbb E|Z_0|^2.
$$

For all integers $s,t$, the innovations satisfy

$$
\mathbb E Z_t=0,\qquad
\mathbb E[Z_t\overline{Z_s}]=
\begin{cases}
\sigma^2 & s=t,\\
0 & s\ne t.
\end{cases}
$$

If $\sigma^2>0$, this is white noise in the second-moment sense, with no independence requirement. If $\sigma^2=0$, every $Z_t$ is zero in $L^2$.

For every integer $j\ge 0$, the pairing

$$
\mathbb E[X_t\overline{Z_{t-j}}]=\langle Z_{t-j},X_t\rangle
$$

is independent of $t\in\mathbb Z$. Its value at $j=0$ is $\sigma^2$.

## Depends on

- [Past spaces and the backward shift of a weakly stationary process](stationary-past-spaces-and-backward-shift.md)
- [The inner product in $L^2$](../../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md)
- [Closed subspaces as ranges of orthogonal projections](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)

## Proof depends on

- [One-step innovations as a wandering subspace](one-step-innovations-as-a-wandering-subspace.md)
- [Powers of an isometry preserve inner products](../../../../Analysis/operator-theory/bounded-operators/wold-decomposition/inner-pow-pullback.md) and [orthogonality of pushed-forward wandering vectors](../../../../Analysis/operator-theory/bounded-operators/wold-decomposition/inner-pow-wandering.md)
- [Cauchy–Schwarz inequality](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) for continuity of expectation

## Sources

The lag identities and the zero-variance case are derived here.

- For the white-noise property when $\sigma^2>0$: P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, Springer, 1991, Theorem 5.7.1, <https://doi.org/10.1007/978-1-4419-0320-4> (not read; unverified).
