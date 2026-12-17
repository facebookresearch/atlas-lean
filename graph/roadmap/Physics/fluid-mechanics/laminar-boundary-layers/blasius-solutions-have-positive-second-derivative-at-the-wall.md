# Every solution of the Blasius problem has $f''(0) > 0$

On any interval $[0, T)$, a solution of the Blasius equation with $f(0) = f'(0) = 0$ and $f''(0) \le 0$ is either identically zero or concave and negative away from the origin; so a solution on the whole half-line whose derivative has a positive limit at infinity has $f''(0) > 0$.

Let $0 < T \le \infty$ and let $f : [0, T) \to \mathbb{R}$ be three times differentiable, with one-sided derivatives at $0$, such that

$$
f''' + \tfrac12 f f'' = 0 \ \text{on } [0, T), \qquad f(0) = 0, \quad f'(0) = 0.
$$

**Lemma.**

1. If $f''(0) = 0$, then $f(\eta) = 0$ for every $\eta \in [0, T)$.
2. If $f''(0) < 0$, then $f''(\eta) < 0$ for every $\eta \in [0, T)$ and $f(\eta) < 0$ for every $\eta \in (0, T)$.

Consequently, if $T = \infty$ and $f'(\eta)$ tends to a limit $\beta > 0$ as $\eta \to \infty$, then $f''(0) > 0$. In particular every solution of the Blasius boundary-value problem, the case $T = \infty$ and $\beta = 1$, has $f''(0) > 0$.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md): uniqueness for the first-order system satisfied by $(f, f', f'')$, which gives item 1 because the zero function solves the problem.
- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the derivative of $\eta \mapsto \frac12 \int_0^\eta f$, which is $\frac12 f(\eta)$; at the origin, where $f$ is defined only on the right, in its one-sided form (`intervalIntegral.integral_hasDerivWithinAt_right` in Mathlib).
- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the derivative of $E(\eta) = \exp\big(\frac12 \int_0^\eta f\big)$, which is $\frac12 f(\eta) E(\eta)$, the real exponential being its own derivative (`Real.hasDerivAt_exp` in Mathlib); at the origin in its form for derivatives within $[0, T)$ (`HasDerivWithinAt.comp`).
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): $f'' E$ has derivative $\big(f''' + \frac12 f f''\big) E = 0$ (at the origin within $[0, T)$, `HasDerivWithinAt.mul` in Mathlib).
- [Zero derivative within a closed interval gives a constant function](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): $f'' E$ is constant on each $[0, \eta]$ with $\eta < T$, so $f''(\eta) = f''(0)/E(\eta)$, which has the sign of $f''(0)$ because $E(\eta) > 0$ (`Real.exp_pos` in Mathlib).
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md): the signs of $f'$ and $f$ in item 2 and in the consequence.

## Sources

- G. Andrzejczak, M. Nockowska-Rosiak and B. Przeradzki, A note on Blasius type boundary value problems, *Opuscula Mathematica* 33 (2013) 5–17, [doi.org](https://doi.org/10.7494/OpMath.2013.33.1.5), for the equation $x''' + c x^p x'' = 0$ with $p = 1$ and $c = \tfrac12$: Section 2, first paragraph, p. 6 (a negative second derivative at the origin gives a solution that is concave and negative wherever it is defined and cannot solve their problem (1.1), whose limiting slope is positive; a zero one gives the zero solution), and the proof of Lemma 2.1, pp. 6–7 (its argument that the second derivative never vanishes applies whenever the second derivative at the origin is not zero).
