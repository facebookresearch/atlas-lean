# Replicator dynamic

The replicator dynamic is the basic deterministic selection dynamic of evolutionary game theory: the population share of each pure strategy grows at a rate equal to that strategy's payoff minus the population's average payoff.

**Setting.** A single population plays a game with finitely many pure strategies $S=\{1,\dots,n\}$, $n\ge 1$. Population states are points of the simplex $\Delta=\{x\in\mathbb{R}^n_{\ge 0}:\sum_{i=1}^n x_i=1\}$. Payoffs are given by a locally Lipschitz map $F:\Delta\to\mathbb{R}^n$, where $F_i(x)$ is the payoff to strategy $i$ at state $x$; for a symmetric two-player game with payoff matrix $A$ one takes $F(x)=Ax$. The average payoff is $\bar F(x)=\sum_{j=1}^n x_jF_j(x)$.

**Definition (Taylor and Jonker 1978).** The replicator dynamic is the ordinary differential equation

$$
\dot x_i=x_i\bigl(F_i(x)-\bar F(x)\bigr),\qquad i=1,\dots,n,
$$

on $\Delta$. For finitely many populations $p=1,\dots,P$ with strategy sets $S^p$, simplices $\Delta^p$ and payoffs $F^p$, the multi-population replicator dynamic is $\dot x^p_i=x^p_i\bigl(F^p_i(x)-\bar F^p(x)\bigr)$ for $i\in S^p$, where $\bar F^p(x)=\sum_{j\in S^p}x^p_jF^p_j(x)$.

**Conventions.** Since $\sum_i\dot x_i=\bar F(x)\bigl(1-\sum_i x_i\bigr)$ vanishes on $\Delta$ and $\dot x_i=0$ whenever $x_i=0$, the simplex, its relative interior and each of its faces are invariant, and solutions exist and are unique for all $t\in\mathbb{R}$. Unused strategies are never introduced. Rest points are exactly the states at which all strategies in the support earn the same payoff; they include every pure state and every Nash equilibrium.

## Depends on

None.

## Proof depends on

None.

## Sources

- Taylor, P. D., and Jonker, L. B. (1978). Evolutionary stable strategies and game dynamics. Mathematical Biosciences 40, 145-156. [doi:10.1016/0025-5564(78)90077-9](https://doi.org/10.1016/0025-5564(78)90077-9)
