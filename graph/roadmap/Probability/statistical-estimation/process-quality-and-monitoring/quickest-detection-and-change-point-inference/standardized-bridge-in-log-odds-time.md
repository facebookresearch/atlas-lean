# The standardized Brownian bridge in log-odds time

Let $W$ be a standard real Brownian motion with continuous paths and let $B(t)=W(t)-tW(1)$ for $0\le t\le1$. Fix $0<a<b<1$. Write

$$
s_a=\log\frac{a}{1-a},\qquad s_b=\log\frac{b}{1-b},\qquad
t(s)=\frac{e^s}{1+e^s}.
$$

On $s_a\le s\le s_b$, the process

$$
X_s=\frac{B(t(s))}{\sqrt{t(s)(1-t(s))}}
$$

is centered, stationary and Gaussian, with $\mathbb E[X_s X_v]=e^{-|s-v|/2}$ for $s,v\in[s_a,s_b]$. In the clock $r=(s-s_a)/2$, the process $Z_r=X_{s_a+2r}$ is a stationary Ornstein–Uhlenbeck process of rate $1$ and noise amplitude $\sqrt{2}$ on $[0,(s_b-s_a)/2]$. For every $h>0$,

$$
\mathbb P\!\left(\sup_{a\le t\le b}\frac{|B(t)|}{\sqrt{t(1-t)}}\le h\right)
=\mathbb P\!\left(\sup_{0\le r\le (s_b-s_a)/2}|Z_r|\le h\right).
$$

## Depends on

- [Pinned unit Brownian bridge](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/brownian-bridge-clock/pinned-unit-bridge.md)
- [Stationary Ornstein–Uhlenbeck process](../../../stochastic-calculus/ornstein-uhlenbeck-process/is-stationary-ornstein-uhlenbeck.md)
- [Joint Gaussian laws at finite sets of times](../../../stochastic-processes/gaussian-processes/joint-gaussian-laws-at-finite-sets-of-times.md)

## Proof depends on

- [Brownian motion recovered from a unit bridge](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/brownian-bridge-clock/from-pinned-unit-bridge.md)
- [Doob's construction of the stationary Ornstein–Uhlenbeck process](../../../stochastic-calculus/ornstein-uhlenbeck-process/is-stationary-ornstein-uhlenbeck-ou-stat.md)

## Sources

- R. Chicheportiche and J.-P. Bouchaud, *Weighted Kolmogorov-Smirnov test: Accounting for the tails*, Physical Review E 86 (2012), 041115, [arXiv:1207.7308v2](https://arxiv.org/abs/1207.7308v2), (2)–(5) and the time changes and survival probabilities in §III, pp. 2–3. Their Brownian time is $e^s$ and their Ornstein–Uhlenbeck time $\tau$ is $r$, not $s$. The arXiv listing records publication in Physical Review E (listing read 2026-12-22).
