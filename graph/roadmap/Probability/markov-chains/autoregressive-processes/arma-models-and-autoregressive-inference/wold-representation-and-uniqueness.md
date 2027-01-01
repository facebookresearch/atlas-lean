# Wold decomposition and uniqueness for weakly stationary processes

Let $(X_t)_{t\in\mathbb Z}$ be a centered weakly stationary process on a probability space with values in
$\mathbb K=\mathbb R$ or $\mathbb C$. Thus each $X_t$ is square integrable with mean zero and
$\mathbb E[X_t\overline{X_s}]$ depends only on $t-s$.
Let $M_t$ be the closed $\mathbb K$-linear span of $\{X_s:s\le t\}$ in $L^2$,
$M_{-\infty}=\bigcap_{s\in\mathbb Z}M_s$ and $P_M$ the orthogonal projection onto a closed subspace $M$.
Assume the one-step prediction error variance $\sigma^2=\mathbb E|X_0-P_{M_{-1}}X_0|^2$ is positive.

There is a unique triple of scalar coefficients $(\psi_j)_{j\ge 0}$ in $\mathbb K$ and $\mathbb K$-valued
processes $(Z_t)_{t\in\mathbb Z}$ and $(V_t)_{t\in\mathbb Z}$ on the same probability space, up to equality in
$L^2$ of the random variables, with the following properties:

- $\psi_0=1$ and $\sum_{j\ge 0}|\psi_j|^2<\infty$.
- $Z_t\in M_t$ and the $Z_t$ are white noise: they have mean zero, variance $\sigma^2$ and
  $\mathbb E[Z_s\overline{Z_t}]=0$ whenever $s\ne t$.
- $V_t\in M_{-\infty}$, meaning that the deterministic part is linearly predictable from every past.
  For all integers $s,t$, $\mathbb E[Z_s\overline{V_t}]=0$.
- For every integer $t$ the representation holds in mean square:

    $$
    X_t=\sum_{j=0}^{\infty}\psi_j Z_{t-j}+V_t.
    $$

The noise is the innovation $Z_t=X_t-P_{M_{t-1}}X_t$, and $V_t=P_{M_{-\infty}}X_t$.
For each integer $j\ge 0$ the coefficient is given at any time $t$ by

$$
\psi_j=\frac{\mathbb E[X_t\overline{Z_{t-j}}]}{\sigma^2}.
$$

The moving average is $P_{M_t\ominus M_{-\infty}}X_t$, the projection onto the part of $M_t$ orthogonal to the remote past.
It is uncorrelated with $V_s$ for every $s$.

## Depends on

- [Past spaces and the backward shift of a weakly stationary process](stationary-past-spaces-and-backward-shift.md)
- [Innovation covariance and constant lag pairings](innovation-covariance-and-constant-lag-pairings.md)
- [Innovation basis of the past orthogonal to the remote past](innovation-basis-of-the-past.md)

## Proof depends on

- [Projection onto the complementary orthogonal summand](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/projection-onto-the-complementary-summand.md) in $M_t$
- [Cauchy–Schwarz inequality](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

The uniqueness questions concern the noise under the unit leading coefficient convention and the coefficients for a fixed innovation sequence.

## Sources

- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Theorem 5.7.1, <https://doi.org/10.1007/978-1-4419-0320-4>.
