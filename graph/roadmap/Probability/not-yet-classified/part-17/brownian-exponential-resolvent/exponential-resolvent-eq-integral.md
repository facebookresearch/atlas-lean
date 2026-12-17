# Time-Laplace representation of the Brownian resolvent

Let $B$ be standard real Brownian motion, $x\in\mathbb R$, and $V$ a locally bounded nonnegative
Borel potential. The process $A_t=\int_0^t V(x+B_s)\,ds$ has almost surely continuous,
nondecreasing paths. For bounded Borel $f:\mathbb R\to\mathbb R$ and every $t\ge0$, the payoff
$f(x+B_t)e^{-A_t}$ is integrable and its expectation $u(x,t)=\mathbb E[f(x+B_t)e^{-A_t}]$
satisfies $|u(x,t)|\le\|f\|_\infty$, where $\|f\|_\infty=\sup_y|f(y)|$.
For $\alpha>0$, the time-Laplace integral converges absolutely and satisfies

$$
w_\alpha(x)=\int_0^\infty e^{-\alpha t}u(x,t)\,dt
=\mathbb E\!\left[\int_0^\infty e^{-\alpha t-A_t}f(x+B_t)\,dt\right].
$$

The integral inside the expectation converges absolutely on almost every path, and
$|w_\alpha(x)|\le\|f\|_\infty/\alpha$.

## Sources

- Fitzsimmons and Pitman, *Kac’s moment formula and the Feynman–Kac formula for additive functionals of a Markov process*, [§4, (33)–(34), p. 127](https://www.stat.berkeley.edu/~pitman/kac.pdf#page=11). The path regularity, exchange of integrations and bounds for signed bounded $f$ are proved here.
