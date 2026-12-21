# Pointwise ramp approximation with unit essential-supremum error

Use Lebesgue measure on $\mathbb R$. For each integer $k\ge1$, let $f_k(x)=\min\{1,\max\{0,kx\}\}$, and let $f$ be $1$ on $(0,\infty)$ and $0$ elsewhere. Then $f_k(x)\to f(x)$ for every $x$. Yet for every $k$,

$$
\|f_k\|_\infty=\|f\|_\infty=1,\qquad \|f_k-f\|_\infty=1,
$$

where the norms are essential-supremum norms.

## Depends on

- [Essential supremum of a function](../ess-sup.md)
- [Lebesgue measure on the real line](../../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Measurable characteristic function as a bounded function](../../../measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator.md)

## Proof depends on

- [Lebesgue measure of a half-open interval](../../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md): for $0<\varepsilon<1$, on $(0,\varepsilon/(2k)]$ the gap $1-kx$ is strictly greater than $1-\varepsilon$. This interval has positive length and the gap is nowhere greater than one.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§1.5, Example 1.53, p. 26](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=29) (pointwise convergence, equal norms and norm error).
- Kinnunen, [§1.5, Definition 1.40, pp. 21–22](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=24) (essential supremum norm).
