# Monotonicity and limits of the Blasius shooting solution

For $a > 0$, the solution of the Blasius equation with $f(0) = f'(0) = 0$ and $f''(0) = a$ has a derivative $f'$ that increases to a finite positive limit and a second derivative $f''$ that decreases to zero.

For $a > 0$, let $f_a : [0, \infty) \to \mathbb{R}$ be the solution of the shooting problem

$$
f''' + \tfrac12 f f'' = 0, \qquad f(0) = 0, \quad f'(0) = 0, \quad f''(0) = a,
$$

which exists on the whole half-line and is unique ([Global solution of the Blasius shooting problem](global-solution-of-the-blasius-shooting-problem.md)).

**Theorem.** Let $a > 0$.

1. $f_a'''(\eta) < 0$ for every $\eta > 0$, so $f_a''$ is strictly decreasing on $[0, \infty)$, and $f_a''(\eta) \to 0$ as $\eta \to \infty$.
2. $f_a'$ is strictly increasing on $[0, \infty)$ and has a finite positive limit

    $$
    h(a) = \lim_{\eta \to \infty} f_a'(\eta), \qquad 0 < h(a) < \infty,
    $$

    so that $0 \le f_a'(\eta) < h(a)$ for every $\eta \ge 0$.
3. $f_a(\eta) \to \infty$ as $\eta \to \infty$.

## Depends on

- [Global solution of the Blasius shooting problem](global-solution-of-the-blasius-shooting-problem.md)

## Proof depends on

- [Global solution of the Blasius shooting problem](global-solution-of-the-blasius-shooting-problem.md): the positivity of $f_a$, $f_a'$ and $f_a''$ away from the origin, and the formula for $f_a''$, which bounds $f_a'$ once $\frac12 f_a > 1$.
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): $f_a'(\eta) = \int_0^\eta f_a''$.
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): the bound on $f_a'$, the source's (2.6). Take $R > 0$ with $\frac12 f_a > 1$ on $[R, \infty)$, which exists because $f_a \to \infty$. By the formula for $f_a''$, with $\int_0^s f_a$ split at $R$ for $s \ge R$, and the monotonicity of the exponential (`Real.exp_le_exp` in Mathlib), $f_a'' \le a$ on $[0, R]$ and $f_a''(s) \le a e^{-(s - R)}$ for $s \ge R$. Comparing integrals then gives $f_a'(\eta) \le a\eta \le aR$ for $0 \le \eta \le R$, and, splitting $\int_0^\eta f_a''$ at $R$, $f_a'(\eta) \le aR + a \int_R^\eta e^{-(s - R)}\,ds$ for $\eta \ge R$. Both splittings use additivity of the integral over adjacent intervals (`intervalIntegral.integral_add_adjacent_intervals` in Mathlib), the integrands being continuous and hence integrable on bounded intervals (`ContinuousOn.intervalIntegrable`).
- [Integral of exponential decay](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integral-exp-decay.md): after the shift $s \mapsto s - R$ (`intervalIntegral.integral_comp_sub_right` in Mathlib), $\int_R^\eta e^{-(s - R)}\,ds = 1 - e^{-(\eta - R)} \le 1$ for $\eta \ge R$; with the bound on $[0, R]$, $f_a'(\eta) \le a(R + 1)$ for every $\eta \ge 0$.
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): the strict monotonicity in items 1 and 2, the growth of $f_a$ in item 3, and, applied to $f_a''$ on $[\eta, \eta + 1]$ once its limit is known to exist, the contradiction showing that this limit is $0$. The limits of $f_a''$, which is decreasing and positive, and of $f_a'$, which is increasing and bounded, exist because bounded monotone functions converge (`tendsto_atTop_ciInf` and `tendsto_atTop_ciSup` in Mathlib).

## Sources

- G. Andrzejczak, M. Nockowska-Rosiak and B. Przeradzki, A note on Blasius type boundary value problems, *Opuscula Mathematica* 33 (2013) 5–17, [doi.org](https://doi.org/10.7494/OpMath.2013.33.1.5), Section 2, Lemma 2.2 with its proof and the bound (2.6), pp. 7–8, for the equation $x''' + c x^p x'' = 0$ with $p = 1$ and $c = \tfrac12$; the bound $x_a' < h(a)$ also underlies the function $v_a$ on $[0, h(a)^2)$ that they introduce for Theorem 3.2 (pp. 11–12).
