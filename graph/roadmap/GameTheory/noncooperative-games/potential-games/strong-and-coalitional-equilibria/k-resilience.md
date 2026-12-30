# k-resilience

Let each player $i$ in a set $I$ have a strategy set $S_i$ and a cost function $c_i : \prod_{j\in I} S_j \to \mathbb{R}$. Fix a nonnegative integer $k$. A pure profile $s \in \prod_{j\in I} S_j$ is *$k$-resilient* (a *$k$-strong equilibrium*) if no nonempty finite coalition $C \subseteq I$ with $|C| \le k$ can switch to a profile $t$ with

$$
t_j = s_j \quad (j \notin C), \qquad c_i(t) < c_i(s) \quad (i \in C).
$$

At $k = 0$ or with no players, there is no such coalition, so every profile is $k$-resilient.

## Sources

- For the finite-game convention with $k \ge 1$: Amir Epstein, Michal Feldman and Yishay Mansour, [*Strong Equilibrium in Cost Sharing Connection Games*](https://doi.org/10.1016/j.geb.2008.07.002), Games and Economic Behavior 67 (2009), §2.1, p. 54 (not read; unverified).
