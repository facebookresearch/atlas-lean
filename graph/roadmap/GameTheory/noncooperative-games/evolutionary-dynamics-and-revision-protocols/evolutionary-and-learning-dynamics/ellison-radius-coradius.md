# Ellison's radius-coradius theorem

Ellison's radius-coradius theorem gives a checkable sufficient condition for stochastic stability: if escaping a set's basin costs more mutations than reaching it step by step from anywhere, the set contains all stochastically stable states, with an explicit waiting-time order.

**Setting.** A model of evolution with noise is a family of transition matrices $P(\varepsilon)$ on a finite set $\Omega$, ergodic for $\varepsilon>0$, with $P(\varepsilon)\to P(0)$, and a cost function $c$ with $0<\lim_{\varepsilon\to 0}P(\varepsilon)(\omega,\omega')/\varepsilon^{c(\omega,\omega')}<\infty$ whenever the transition is possible ($c=\infty$ otherwise). Path cost is the sum of step costs. Limit sets are the recurrent classes of $P(0)$. For a union $\hat\Omega$ of limit sets, its basin $D(\hat\Omega)$ is the set of states from which $P(0)$ reaches $\hat\Omega$ with probability one. The radius $R(\hat\Omega)$ is the least cost of a path from $\hat\Omega$ to a state outside $D(\hat\Omega)$. For a path passing successively through limit sets $L_1,\dots,L_r$, its modified cost subtracts $\sum_{i=2}^{r-1}R(L_i)$ from its cost, and the modified coradius is

$$
CR^*(\hat\Omega)=\max_{x\notin\hat\Omega}\ \min\{\text{modified cost of a path from }x\text{ to }\hat\Omega\}.
$$

**Theorem (Ellison 2000).** If $R(\hat\Omega)>CR^*(\hat\Omega)$, then every stochastically stable state lies in $\hat\Omega$, and for every $y\notin\hat\Omega$ the expected waiting time to reach $\hat\Omega$ from $y$ is $O(\varepsilon^{-CR^*(\hat\Omega)})$ as $\varepsilon\to 0$.

## Depends on

- [Stochastically stable state](stochastically-stable-state.md)

## Proof depends on

- [Young's evolution of conventions](young-stochastic-stability-trees.md)

## Expansion

- From an intermediate limit set $L_i$ the process stays about $\varepsilon^{-R(L_i)}$ periods and then leaves along a cheapest route; subtracting $R(L_i)$ accounts for this step-by-step progress and bounds the waiting time.
- Escaping the basin of $\hat\Omega$ takes expected time of order at least $\varepsilon^{-R(\hat\Omega)}$.
- When $R>CR^*$, the fraction of time spent outside $\hat\Omega$ vanishes as $\varepsilon\to 0$, so stationary mass concentrates on $\hat\Omega$; tree surgery gives the same conclusion.

## Sources

- Ellison, G. (2000). Basins of attraction, long-run stochastic stability, and the speed of step-by-step evolution. Review of Economic Studies 67, 17-45. [doi:10.1111/1467-937x.00119](https://doi.org/10.1111/1467-937x.00119)
