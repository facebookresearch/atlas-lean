# One-step innovations and their lag covariances

Let $(X_t)_{t\in\mathbb Z}$ be a centered weakly stationary process on a probability space with values in
$\mathbb K=\mathbb R$ or $\mathbb C$: the variables are square integrable, have mean zero and
$\mathbb E[X_t\overline{X_s}]$ depends only on $t-s$.
Let $M_t$ be the closed $\mathbb K$-linear span of $\{X_s:s\le t\}$ in $L^2$ and $P_M$ the orthogonal projection onto a closed subspace $M$.
The **innovation** at time $t$ is the error of the one-step linear prediction from the past:

$$
Z_t=X_t-P_{M_{t-1}}X_t.
$$

For every integer $t$, let $B_t:M_t\to M_t$ be the linear isometry sending $X_s$ to $X_{s-1}$ for $s\le t$.
Its wandering subspace is
$M_t\cap M_{t-1}^{\perp}=\mathbb K Z_t$, and $B_t Z_t=Z_{t-1}$.
In particular $Z_t\in M_t$ and $Z_t\perp M_{t-1}$.

Put $\sigma^2=\mathbb E|Z_0|^2$. The innovations have mean zero and satisfy

$$
\mathbb E[Z_t\overline{Z_s}]=
\begin{cases}
\sigma^2 & s=t,\\
0 & s\ne t.
\end{cases}
$$

For $\sigma^2>0$ this is white noise in the second-moment sense, without an independence requirement.
For $\sigma^2=0$ all innovations vanish in $L^2$.
For each integer $j\ge 0$, the cross-covariance $\mathbb E[X_t\overline{Z_{t-j}}]$ is independent of $t$;
its value at lag zero is $\sigma^2$.

## Depends on

- [Past spaces and the backward shift of a weakly stationary process](stationary-past-spaces-and-backward-shift.md)
- [Closed subspaces as ranges of orthogonal projections](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [Wandering subspace of an isometry](../../../../Analysis/operator-theory/bounded-operators/wold-decomposition/wandering-sub.md)

## Proof depends on

- [A complete subspace has an orthogonal projection](../../../../Analysis/hilbert-spaces/of-complete-space.md)
- [Powers of an isometry preserve inner products](../../../../Analysis/operator-theory/bounded-operators/wold-decomposition/inner-pow-pullback.md)

## Expansion

The two projection facts to separate are the change of a closed span when one observation is added and the behaviour of the projection under a surjective linear isometry.

## Sources

For the white-noise property of the innovations when $\sigma^2>0$:

- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Theorem 5.7.1, <https://doi.org/10.1007/978-1-4419-0320-4>.

The wandering subspace description, the shift identity and the zero-variance case are derived here.
