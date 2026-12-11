# Rockafellar–Rüschendorf theorem on $c$-cyclical monotonicity

For a real-valued cost $c : X \times Y \to \mathbb{R}$, a nonempty subset $\Gamma \subseteq X \times Y$ is $c$-cyclically monotone if and only if it is contained in the $c$-superdifferential $\partial^c \psi$ of some proper $c$-concave potential $\psi$.

**Theorem (Rockafellar, 1966; Rüschendorf, 1996).** Let $X$ and $Y$ be nonempty sets, let $c : X \times Y \to \mathbb{R}$ be a real-valued cost function, and let $\Gamma \subseteq X \times Y$ be nonempty. The following are equivalent:

1. $\Gamma$ is [$c$-cyclically monotone](c-cyclical-monotonicity.md).
2. There exists a [$c$-concave function](c-transform-and-c-concave-functions.md) $\psi : X \to \mathbb{R} \cup \{-\infty\}$ (not identically $-\infty$) such that $\Gamma \subseteq \partial^c \psi$, that is, $\psi(x) + \psi^{\bar{c}}(y) \le c(x, y)$ for all $(x, y) \in X \times Y$ with equality for every $(x, y) \in \Gamma$.

**Proof.** If $\Gamma \subseteq \partial^c \psi$, then for any $(x_1, y_1), \dots, (x_N, y_N) \in \Gamma$, $\sum_{i=1}^N c(x_i, y_i) = \sum_{i=1}^N (\psi(x_i) + \psi^{\bar{c}}(y_i)) = \sum_{i=1}^N (\psi(x_i) + \psi^{\bar{c}}(y_{i+1})) \le \sum_{i=1}^N c(x_i, y_{i+1})$. Conversely, assume $\Gamma$ is $c$-cyclically monotone and fix $(x_0, y_0) \in \Gamma$. Define $\psi : X \to \mathbb{R} \cup \{-\infty\}$ by

$$
\psi(x) := \inf \left\{ c(x, y_m) - c(x_m, y_m) + \sum_{i=1}^m \bigl(c(x_i, y_{i-1}) - c(x_{i-1}, y_{i-1})\bigr) : m \ge 1,\ (x_1, y_1), \dots, (x_m, y_m) \in \Gamma \right\}
$$

(with $\psi(x_0) \le c(x_0, y_0) - c(x_0, y_0) = 0$ and $\psi(x_0) \ge 0$ by $c$-cyclical monotonicity, so $\psi(x_0) = 0$ is finite). By construction, $\psi$ is an infimum of functions $x \mapsto c(x, y) - \lambda_y$, hence $c$-concave, and for every $(x', y') \in \Gamma$, $\psi(x) \le \psi(x') + c(x, y') - c(x', y')$ for all $x \in X$, which rearranges to $\psi^{\bar{c}}(y') \ge c(x', y') - \psi(x')$; combined with $\psi(x') + \psi^{\bar{c}}(y') \le c(x', y')$ this yields $(x', y') \in \partial^c \psi$.

## Depends on

- [The $c$-transform, $c$-concave functions, and $c$-superdifferentials](c-transform-and-c-concave-functions.md)
- [$c$-cyclical monotonicity of transport supports](c-cyclical-monotonicity.md)

## Proof depends on

- [The $c$-transform, $c$-concave functions, and $c$-superdifferentials](c-transform-and-c-concave-functions.md)
- [$c$-cyclical monotonicity of transport supports](c-cyclical-monotonicity.md)

## Sources

- R. T. Rockafellar, [*Characterization of the subdifferentials of convex functions*](https://doi.org/10.2140/pjm.1966.17.497), Pacific J. Math. 17(3) (1966), 497–510: Theorem 1.
- L. Rüschendorf, [*On $c$-optimal random variables*](https://doi.org/10.1016/0167-7152(95)00078-X), Statist. Probab. Lett. 27(3) (1996), 267–270.
- C. Villani, [*Optimal Transport: Old and New*](https://doi.org/10.1007/978-3-540-71050-9), Springer, 2009: Chapter 5, Theorem 5.26 (p. 78).
