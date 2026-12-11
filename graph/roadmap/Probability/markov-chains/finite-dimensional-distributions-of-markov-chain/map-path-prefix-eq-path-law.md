# Uniqueness of the finite-horizon laws

Let the set $S$ of states be finite, with the
discrete σ-algebra, let the reward measures $q(s', s)$ be finite, and let $\mu$ be a finite
measure on paths `ℕ → S × ℝ` whose cylinder sets have the measures of the chain started
at $s$: for every $n$, states $x_0, \dots, x_n$ and measurable sets $B_0, \dots, B_{n-1}$, the
measure under $\mu$ of the paths that visit $x_0, \dots, x_n$ with each reward $r_t$ in $B_t$
is $[x_0 = s] \prod_{t\lt n} P(x_{t+1}, x_t) \, q(x_{t+1}, x_t)(B_t)$, with $P(x_{t+1}, x_t)$
read as $0$ when it is negative. Then for every $n$ the law of the states $x_0, \dots, x_n$
and the rewards $r_0, \dots, r_{n-1}$ under $\mu$ is `pathLaw P q n s`.

## Sources

- derived here, from the uniqueness of finite measures that agree on a π-system generating the σ-algebra.
