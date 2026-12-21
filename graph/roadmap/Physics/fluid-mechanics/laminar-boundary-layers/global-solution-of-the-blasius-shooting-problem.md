# Global solution of the Blasius shooting problem

For every $a > 0$, the Blasius equation with $f(0) = f'(0) = 0$ and $f''(0) = a$ has exactly one solution. It is defined on the whole half-line $[0, \infty)$, where $f''$ is positive, and $f$ and $f'$ are positive away from the origin.

For a real number $a$, the **Blasius shooting problem** with parameter $a$ is the initial-value problem

$$
f''' + \tfrac12 f f'' = 0, \qquad f(0) = 0, \quad f'(0) = 0, \quad f''(0) = a.
$$

A solution on an interval $[0, T)$, where $0 < T \le \infty$, is a three times differentiable function $f : [0, T) \to \mathbb{R}$, with one-sided derivatives at $0$, that satisfies the equation at every point of $[0, T)$ and the three initial conditions.

**Theorem.** Let $a > 0$.

1. The shooting problem with parameter $a$ has a solution $f_a$ on $[0, \infty)$, and every solution on an interval $[0, T)$ is the restriction of $f_a$ to $[0, T)$.
2. For every $\eta \ge 0$,

    $$
    f_a''(\eta) = a \exp\Big(-\frac12 \int_0^\eta f_a(s)\,ds\Big),
    $$

    where $\int_0^\eta$ is the interval integral for Lebesgue measure.

3. For every $\eta > 0$,

    $$
    0 < f_a(\eta) < \tfrac12 a\eta^2, \qquad 0 < f_a'(\eta) < a\eta, \qquad 0 < f_a''(\eta) < a.
    $$

## Depends on

- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the integral in item 2, for Lebesgue measure.
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): the measure of that integral.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md): local existence for the first-order system satisfied by $(f, f', f'')$, whose right-hand side is polynomial. For the uniqueness in item 1, two solutions on $[0, T)$ agree on every $[0, t]$ with $t < T$: on $[0, t]$ both trajectories stay in a common closed bounded box, on which the polynomial field is Lipschitz, and solutions of a Lipschitz system with the same value at the left endpoint agree on the whole interval (`ODE_solution_unique_of_mem_Icc_right` in Mathlib).
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md): for the first-order system in $(f, f', f'')$, whose right-hand side is defined on all of $\mathbb{R} \times \mathbb{R}^3$. If the maximal solution had a finite right endpoint $T$, the bounds of item 3, which hold on its interval, would keep $(\eta, f_a(\eta), f_a'(\eta), f_a''(\eta))$ for $0 \le \eta < T$ in the closed bounded box $[0, T] \times [0, \frac12 aT^2] \times [0, aT] \times [0, a]$ of $\mathbb{R}^4$, contradicting the theorem's exit from this compact set; so the maximal solution is defined on all of $[0, \infty)$.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): that box is compact, and so is the box of the uniqueness step.
- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the derivative of $\eta \mapsto \frac12 \int_0^\eta f_a$, which is $\frac12 f_a(\eta)$; at the origin, where $f_a$ is defined only on the right, in its one-sided form (`intervalIntegral.integral_hasDerivWithinAt_right` in Mathlib).
- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the derivative of $E(\eta) = \exp\big(\frac12 \int_0^\eta f_a\big)$, which is $\frac12 f_a(\eta) E(\eta)$, the real exponential being its own derivative (`Real.hasDerivAt_exp` in Mathlib); at the origin in its form for derivatives within $[0, \infty)$ (`HasDerivWithinAt.comp`).
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): $f_a'' E$ has derivative $\big(f_a''' + \frac12 f_a f_a''\big) E = 0$ (at the origin within $[0, \infty)$, `HasDerivWithinAt.mul` in Mathlib).
- [Zero derivative within a closed interval gives a constant function](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): $f_a'' E$ is constant on each $[0, \eta]$, so $f_a''(\eta) = a/E(\eta)$, dividing by $E(\eta) > 0$ (`Real.exp_pos` in Mathlib); this is item 2, since $1/E(\eta) = \exp\big(-\frac12 \int_0^\eta f_a\big)$ (`Real.exp_neg`).
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrating item 2 twice writes $f_a'$ and $f_a$ as integrals of $f_a''$ and $f_a'$ from $0$.
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): the strict bounds of item 3 on the maximal interval of existence, before the global continuation. Item 2 gives $f_a'' > 0$, so $f_a' > 0$ and $f_a > 0$ away from the origin. The equation then gives $f_a''' = -\frac12 f_a f_a'' < 0$ there, so $f_a'' < a$. Comparing $f_a'$ with $a\eta$ and $f_a$ with $\frac12 a\eta^2$, whose differences vanish at the origin and have negative derivatives away from it, gives the two remaining upper bounds.

## Sources

- G. Andrzejczak, M. Nockowska-Rosiak and B. Przeradzki, A note on Blasius type boundary value problems, *Opuscula Mathematica* 33 (2013) 5–17, [doi.org](https://doi.org/10.7494/OpMath.2013.33.1.5), Section 2, the definition of $x_a$ (p. 6) and Lemma 2.1 with its proof, eqs. (2.1)–(2.3) and the a priori estimates that follow them (pp. 6–7), for the equation $x''' + c x^p x'' = 0$ with $p = 1$ and $c = \tfrac12$.
- H. Weyl, Concerning the differential equations of some boundary layer problems, *Proceedings of the National Academy of Sciences of the United States of America* 27 (1941) 578–583, [doi.org](https://doi.org/10.1073/pnas.27.12.578), Section I, pp. 579–580: for the equation $w''' + 2ww'' = 0$ and second derivative $1$ at the origin, the integral equation for the second derivative and its solution on the whole half-line by successive approximations.
