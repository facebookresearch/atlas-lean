# Adaptive discrete critical values are nondecreasing

Let
$F_1, \dots, F_m : \mathbb{R} \to \mathbb{R}$ be arbitrary functions, $A$ a finite set of reals and
$\alpha$ a level; division by zero is taken as zero. Let $\tau_m$ be the maximum of $0$ and all
$t \in A$ with every $F_i(t) < 1$ and $\frac1m\sum_iF_i(t)/(1 - F_i(t)) \le \alpha$, and $\tau_k$
the maximum of $0$ and all $t \in A$ with $t \le \tau_m$ and
$\frac1m\sum_iF_i(t)/(1 - F_i(\tau_m)) \le \alpha k/m$ (the discrete Benjamini–Hochberg critical
values). The adaptive critical value $\tilde\tau_k$ is the maximum of $0$ and all $t \in A$ with
$t \le \tau_m$ and
$\frac1m\Sigma_{m \mathbin{\dot-} k + 1}\big((F_i(t)/(1 - F_i(\tau_m)))_i\big) \le \alpha k/m$,
where $\Sigma_r(x)$ is the largest value of $\sum_{i \in S}x_i$ over sets $S$ of at most $r$
coordinates and $m \mathbin{\dot-} k + 1 = \max(m - k, 0) + 1$ uses truncated subtraction of natural
numbers. If $\alpha \ge 0$, then $k \mapsto \tilde\tau_k$ is nondecreasing.
