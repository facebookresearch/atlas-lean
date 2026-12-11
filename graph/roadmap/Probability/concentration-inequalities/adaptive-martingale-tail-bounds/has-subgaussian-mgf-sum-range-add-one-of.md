# Partial sums of conditionally sub-Gaussian increments are sub-Gaussian

Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure, and let $X_0, X_1, \dots$ be real random variables with each $X_n$ strongly
$\mathcal F_n$-measurable. Suppose that for every $i$, $X_{i+1}$ is conditionally sub-Gaussian
given $\mathcal F_i$ with variance proxy $c \ge 0$: $e^{s X_{i+1}}$ is integrable and
$\mathbb E[e^{s X_{i+1}} \mid \mathcal F_i] \le e^{c s^2 / 2}$ almost surely, for every
real $s$. Then for every $n$, $S_n = X_1 + \dots + X_n$ ($S_0 = 0$) has a sub-Gaussian
moment-generating function with parameter $n c$: $e^{s S_n}$ is integrable and
$\mathbb E[e^{s S_n}] \le e^{n c s^2 / 2}$ for every real $s$. The variable $X_0$
plays no role beyond its measurability.

## Sources

- derived here.
