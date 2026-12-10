# Comparison of rerouted absolute-value costs

Let $y^- < y^+$, let $x, y' \in\, ]y^-, y^+[$, and let $\lambda \in\, ]0, 1[$ with $y' = \lambda y^+ + (1 - \lambda) y^-$. For $x' \in \mathbb R$ let

$$A = \lambda |x - y^+| + (1 - \lambda) |x - y^-| + |x' - y'|, \qquad B = \lambda |x' - y^+| + (1 - \lambda) |x' - y^-| + |x - y'| .$$

1. If $y' < x$, there is $x_0 \in\, ]y^-, y'[$ such that, as a function of $x'$, $A - B$ vanishes exactly at $x_0$ and $x$, is positive outside $[x_0, x]$ and negative inside $]x_0, x[$; explicitly $x_0 = y' + s(y^- - y')$ where $x = y' + s(y^+ - y')$.
2. If $y' > x$, there is $x_1 \in\, ]y', y^+[$ such that $A - B$ vanishes exactly at $x$ and $x_1$, is positive outside $[x, x_1]$ and negative inside $]x, x_1[$.
3. If $y' = x$, then $A - B \ge 0$, with equality exactly at $x' = x$.

## Depends on

- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md)

## Proof depends on

- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md)

## Proof

Let $f(t) = \lambda |t - y^+| + (1 - \lambda) |t - y^-| - |t - y'|$, so that $A - B = f(x) - f(x')$. For $t \le y^-$, $f(t) = \lambda y^+ + (1 - \lambda) y^- - y' = 0$, and likewise $f = 0$ on $[y^+, \infty[$. On $[y^-, y']$, $f(t) = 2(1 - \lambda)(t - y^-)$, increasing from $0$ to $f(y') = 2(1 - \lambda)(y' - y^-) = 2\lambda(1 - \lambda)(y^+ - y^-)$; on $[y', y^+]$, $f(t) = 2\lambda(y^+ - t)$, decreasing back to $0$. So $f$ is a tent on $[y^-, y^+]$, positive inside, with its peak at $y'$.

If $y' < x < y^+$, then $0 < f(x) < f(y')$, and the level set $\{f = f(x)\}$ consists of $x$ and the point $x_0 \in\, ]y^-, y'[$ with $2(1 - \lambda)(x_0 - y^-) = 2\lambda(y^+ - x)$; $f(x') < f(x)$ exactly for $x'$ outside $[x_0, x]$, and $f(x') > f(x)$ inside $]x_0, x[$. Writing $x = y' + s(y^+ - y')$ and using $y^+ - y' = (1 - \lambda)(y^+ - y^-)$ gives $x_0 = y^- + \lambda (1 - s)(y^+ - y^-) = y' + s(y^- - y')$. The case $y^- < x < y'$ is symmetric, and if $x = y'$, $f(x)$ is the strict maximum of $f$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 7.4, Lemma 7.5 and its proof.
