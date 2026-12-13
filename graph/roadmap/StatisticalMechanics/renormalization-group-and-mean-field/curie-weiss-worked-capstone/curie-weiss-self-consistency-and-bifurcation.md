# Curie–Weiss mean-field equation m = tanh(beta m) and pitchfork bifurcation

Every maximizer of $\Phi_\beta(m) = \frac{\beta m^2}{2} - I(m)$ on $[-1, 1]$ lies in $(-1, 1)$ and solves $m = \tanh(\beta m)$: it is uniquely $m = 0$ for $0 < \beta \le 1$, and splits into symmetric spontaneous magnetizations $\pm m^*(\beta) \neq 0$ for $\beta > 1$.

Fix $\beta > 0$ and let $\Phi_\beta(m) = \frac{\beta m^2}{2} - I(m)$ on $[-1, 1]$, where $I(m) = \frac{1+m}{2}\log(1+m) + \frac{1-m}{2}\log(1-m)$ with $0\log 0 = 0$.

**Theorem.**

1. (Interiority and mean-field self-consistency equation.) Because $\Phi_\beta$ is continuous on $[-1, 1]$ and $\Phi_\beta'(m) = \beta m - \operatorname{artanh}(m)$ satisfies $\lim_{m \uparrow 1} \Phi_\beta'(m) = -\infty$ and $\lim_{m \downarrow -1} \Phi_\beta'(m) = +\infty$, no maximizer occurs at $m = \pm 1$. Every maximizer lies in $(-1, 1)$ and satisfies the critical-point equation $\operatorname{artanh}(m) = \beta m$, equivalently

$$
m = \tanh(\beta m).
$$

2. (Paramagnetic regime, $0 < \beta \le 1$.) Define $g_\beta(m) = \tanh(\beta m) - m$. Since $g_\beta$ is odd, $g_\beta(0) = 0$, $g_\beta'(0) = \beta - 1 \le 0$, and $g_\beta''(m) = -2\beta^2 \tanh(\beta m) / \cosh^2(\beta m) < 0$ on $(0, \infty)$, $g_\beta(m) < 0$ for all $m > 0$. Hence $m = 0$ is the unique root of $m = \tanh(\beta m)$ and the unique global maximizer of $\Phi_\beta$ on $[-1, 1]$, giving $p(\beta) = \Phi_\beta(0) = 0$.

3. (Ferromagnetic regime, $\beta > 1$.) For $\beta > 1$, $g_\beta'(0) = \beta - 1 > 0$, $g_\beta(1) = \tanh(\beta) - 1 < 0$, and $g_\beta$ is strictly concave on $(0, \infty)$. Thus $m = \tanh(\beta m)$ has exactly three real solutions: $0$ (a local minimum of $\Phi_\beta$ since $\Phi_\beta''(0) = \beta - 1 > 0$) and $\pm m^*(\beta)$ for a unique $m^*(\beta) \in (0, 1)$. The global maximizers of $\Phi_\beta$ are precisely $+m^*(\beta)$ and $-m^*(\beta)$, with strictly positive pressure

$$
p(\beta) = \frac{\beta\, m^*(\beta)^2}{2} - I\big(m^*(\beta)\big) = \log\cosh\big(\beta\, m^*(\beta)\big) - \frac{\beta\, m^*(\beta)^2}{2} > 0.
$$

## Depends on

- [Binary Cramér rate function and magnetization-shell bounds](binary-cramer-rate-function-and-shell-bounds.md): derivatives and boundary slopes of $I(m)$ on $(-1, 1)$
- [Exact infinite-volume pressure of the Curie–Weiss model](curie-weiss-infinite-volume-pressure.md): variational pressure functional $\Phi_\beta(m)$ and dual representation
- [Curie–Weiss mean-field magnet](../../spin-models/curie-weiss-mean-field-magnet.md): general $(J, h)$ Curie–Weiss self-consistency theorem specialized to $J = 1, h = 0$

## Proof depends on

- [Binary Cramér rate function and magnetization-shell bounds](binary-cramer-rate-function-and-shell-bounds.md): identity $I'(m) = \operatorname{artanh}(m)$ and boundary blow-up
- [Exact infinite-volume pressure of the Curie–Weiss model](curie-weiss-infinite-volume-pressure.md): global maximum representation of $p(\beta)$ and $y$-dual identity
- [Curie–Weiss mean-field magnet](../../spin-models/curie-weiss-mean-field-magnet.md): uniqueness of $m^*(\beta) \in (0, 1)$ for $\beta > 1$

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 2, §2.2, Eq. (2.12), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
- R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Springer, 1985, Theorem IV.4.1, [doi:10.1007/978-1-4613-8533-2](https://doi.org/10.1007/978-1-4613-8533-2).
