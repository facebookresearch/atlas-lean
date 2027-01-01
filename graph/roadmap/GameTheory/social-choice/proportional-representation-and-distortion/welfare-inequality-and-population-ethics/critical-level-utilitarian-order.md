# Critical-level utilitarian ordering

Critical-level utilitarianism compares populations of possibly different sizes by summing each person's utility minus a fixed critical level, so adding a person improves matters exactly when that person's utility exceeds the critical level.

**Setting.** Utilities are lifetime utilities normalized so that $0$ is the level of a neutral life. The set of utility distributions is $\Omega=\bigcup_{n\ge 1}\mathbb{R}^n$, where $u\in\mathbb{R}^n$ describes a population of $n$ people.

**Definition (critical-level utilitarian ordering).** Fix $c\in\mathbb{R}$. For $u\in\mathbb{R}^n$ and $v\in\mathbb{R}^m$ with $n,m\ge 1$,

$$
u\succeq_c v\iff \sum_{i=1}^n (u_i-c)\ \ge\ \sum_{j=1}^m (v_j-c).
$$

**Generalized form.** For a continuous strictly increasing $g:\mathbb{R}\to\mathbb{R}$, critical-level generalized utilitarianism uses $\sum_i\big(g(u_i)-g(c)\big)$ instead.

**Conventions.** For the linear form and each fixed $n$ the restriction to $\mathbb{R}^n$ is classical utilitarianism. The case $c=0$ is total utilitarianism; adding a person at utility exactly $c$ leaves the distribution equally good, so $c$ is the critical level. With $c>0$ the Repugnant Conclusion is avoided but adding a person with utility in $(0,c)$ is ranked worse than adding no one.

## Depends on

None.

## Proof depends on

None.

## Sources

- Blackorby, C., Bossert, W., Donaldson, D. (1995). [Intertemporal Population Ethics: Critical-Level Utilitarian Principles](https://doi.org/10.2307/2171771). Econometrica 63, 1303.
