# Planar Gamma time-constant norm on lattice directions

Give each unoriented nearest-neighbor edge of $\mathbb Z^2$ an independent measurable passage time with Gamma law of shape $a>0$ and rate $b>0$. For lattice points $x,y$, write $T(x,y)$ for the infimum of the summed weights over finite nearest-neighbor walks from $x$ to $y$, including the empty walk when $x=y$ and counting a repeated edge each time it is traversed.

There is a deterministic norm $\mu$ on $\mathbb R^2$ such that, for each $z\in\mathbb Z^2$,

$$
\frac{T(0,nz)}{n}\longrightarrow\mu(z)
$$

almost surely and in $L^1$ as $n$ tends to infinity through the positive integers. In particular $\mu(z)>0$ for nonzero $z$; the assertion is not a summability bound for the deviations.

## Depends on

- [Gamma Environment](../gamma-environment.md)
- [Passage Time](../passage-time.md)

## Proof depends on

- [Passage-time triangle inequality](../passage-time-triangle.md)
- [Kingman's subadditive ergodic theorem (nonnegative case)](../../../../Dynamics/ergodic-theory/kingman-s-subadditive-ergodic-theorem/kingman-subadditive.md), for almost-sure convergence of the subadditive passage-time sequence.

For each nonzero lattice direction, the corresponding translation of the independent environment is ergodic, which makes the shift-invariant limit constant almost surely. The source also uses the $L^1$ conclusion of the subadditive ergodic theorem, the positivity criterion, and continuous extension from rational directions.

## Sources

- A. Auffinger, M. Damron and J. Hanson, *50 Years of First-Passage Percolation*, AMS University Lecture Series 68 (2017); [authors’ copy dated 8 November 2015](https://sites.math.northwestern.edu/~auffing/FPPSurvey.pdf), §2.1, Theorems 2.1–2.2 (pp. 8–9), the extension in (2.4) and Theorems 2.5–2.6 (p. 11). The independent Gamma law has finite mean and no atom at zero, so the moment and positivity hypotheses apply.
