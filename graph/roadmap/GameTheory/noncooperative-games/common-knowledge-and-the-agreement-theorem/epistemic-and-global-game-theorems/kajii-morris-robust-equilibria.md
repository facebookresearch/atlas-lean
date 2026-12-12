# Kajii-Morris robustness to incomplete information

An equilibrium is robust if every slight incomplete-information perturbation of the game has a nearby equilibrium; unique correlated equilibria and p-dominant equilibria with small p are robust, while strict equilibria need not be.

**Setting.** A finite game $G=(I,(A_i),(g_i))$. An elaboration consists of a countable $\Omega$, a common prior $P$, partitions $\Pi_i$ with cells of positive probability, and bounded payoffs $u_i:A\times\Omega\to\mathbb{R}$ measurable with respect to $\Pi_i$ in $\omega$. It is an $\varepsilon$-elaboration if

$$
P\big(\{\omega:u_i(\cdot,\omega)=g_i\ \text{for all}\ i\}\big)\ge 1-\varepsilon.
$$

A distribution $\mu\in\Delta(A)$ is robust if for every $\delta>0$ there is $\bar\varepsilon>0$ such that every $\varepsilon$-elaboration with $\varepsilon\le\bar\varepsilon$ has a Bayes-Nash equilibrium whose induced distribution on $A$ is within $\delta$ of $\mu$ in the sup norm. A profile is robust if its point mass is.

**Theorem (Kajii-Morris 1997).**

- If $G$ has a unique correlated equilibrium $\mu$, then $\mu$ is robust.
- If $a^*$ is a [p-dominant equilibrium](p-dominant-equilibrium.md) with $\sum_{i\in I}p_i<1$, then $a^*$ is robust; in particular a strictly risk-dominant equilibrium of a $2\times 2$ game is robust.
- Robustness can fail: there are games with a strict Nash equilibrium that is not robust.

## Depends on

- [p-dominant equilibrium](p-dominant-equilibrium.md)
- [Common p-belief](common-p-belief.md)

## Proof depends on

- [Monderer-Samet approximating common knowledge with common beliefs](monderer-samet-common-p-belief.md)

## Expansion

- Critical path result: if the event where payoffs are those of $G$ has prior probability near one and $\sum_ip_i<1$, then with high probability it is common $p$-belief.
- On that event players play $a^*$ in a constructed equilibrium of the elaboration, by $p$-dominance and a fixed-point argument on the remaining types.
- Unique correlated equilibrium: limits of equilibrium distributions of vanishing elaborations are correlated equilibria of $G$, hence equal $\mu$.
- A modification of the electronic mail game supplies a strict equilibrium that is not robust.

## Sources

- Kajii, A., and Morris, S. (1997). The robustness of equilibria to incomplete information. Econometrica 65, 1283-1309. [doi:10.2307/2171737](https://doi.org/10.2307/2171737)
