# Kalai-Lehrer rational learning leads to Nash equilibrium

Kalai and Lehrer proved that subjective expected-utility maximizers in an infinitely repeated game, whose beliefs contain a grain of truth, eventually play in a way that is almost indistinguishable from an approximate Nash equilibrium.

**Setting.** Finitely many players with finite stage action sets play an infinitely repeated game with perfect monitoring; player $i$ discounts with factor $\lambda_i\in(0,1)$. Each player $i$ uses a behavior strategy $f_i$ and holds a belief $f^i=(f^i_1,\dots,f^i_n)$ about the profile, with $f^i_i=f_i$ and $f_i$ a best response to $f^i_{-i}$. Let $\mu_f$ and $\mu_{f^i}$ be the distributions on infinite play paths induced by $f$ and $f^i$, and for a time-$t$ history $h$ let $\mu_f(\cdot\mid h)$ be the induced distribution of continuation play. Two such distributions are $\varepsilon$-close if they differ by at most $\varepsilon$ on every measurable event.

**Theorem (Kalai and Lehrer 1993).** If $\mu_f$ is absolutely continuous with respect to $\mu_{f^i}$ for every $i$, then for every $\varepsilon>0$ and $\mu_f$-almost every play path $z$ there is a time $T$ such that for all $t\ge T$ there exists an $\varepsilon$-Nash equilibrium $\hat f$ of the repeated game with $\mu_f(\cdot\mid z(t))$ and $\mu_{\hat f}(\cdot\mid z(t))$ $\varepsilon$-close, where $z(t)$ is the time-$t$ history of $z$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Blackwell-Dubins merging: absolute continuity implies that, along almost every path, each player's conditional forecasts of all future events converge uniformly to the true conditional distribution.
- Hence play eventually forms a subjective $\varepsilon$-equilibrium: everyone best responds to beliefs that are accurate on the play path.
- Modify strategies off the realized path to turn the subjective equilibrium into an objective $\varepsilon$-Nash equilibrium inducing nearly the same continuation play.

## Sources

- Kalai, E., and Lehrer, E. (1993). Rational learning leads to Nash equilibrium. Econometrica 61, 1019-1045. [doi:10.2307/2951492](https://doi.org/10.2307/2951492)
