# Scaling symmetry of the Blasius equation

Stretching the independent variable of a solution of the Blasius equation by a factor $k > 0$, and multiplying its values by the same factor, gives another solution; applied to the solution with $f(0) = f'(0) = 0$ and $f''(0) = 1$, it multiplies the second derivative at the origin by $k^3$ and the limiting slope by $k^2$.

Let $f : [0, \infty) \to \mathbb{R}$ be three times differentiable, with one-sided derivatives at $0$, and satisfy the Blasius equation

$$
f'''(\eta) + \tfrac12 f(\eta) f''(\eta) = 0 \qquad (\eta \ge 0).
$$

**Lemma.** Let $k > 0$, and define $g : [0, \infty) \to \mathbb{R}$ by $g(\eta) = k f(k\eta)$.

1. $g$ is three times differentiable, with one-sided derivatives at $0$, and satisfies $g'''(\eta) + \tfrac12 g(\eta) g''(\eta) = 0$ for every $\eta \ge 0$.
2. If moreover $f(0) = f'(0) = 0$, $f''(0) = 1$, and $f'(\eta)$ tends to a limit $L > 0$ as $\eta \to \infty$, then $g(0) = g'(0) = 0$, $g''(0) = k^3$, and $g'(\eta)$ tends to $k^2 L$ as $\eta \to \infty$.

## Depends on

None.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the derivatives of $\eta \mapsto f(k\eta)$, $g^{(j)}(\eta) = k^{j+1} f^{(j)}(k\eta)$ for $j \le 3$. At the origin only right derivatives exist, so the rule is used in its form for derivatives within $[0, \infty)$, which $k\eta$ maps into itself (`HasDerivWithinAt.comp` in Mathlib). The limit in item 2 uses that $k\eta \to \infty$ as $\eta \to \infty$ and that a constant multiple of a convergent function converges to the multiple of its limit (`Filter.Tendsto.const_mul_atTop` and `Filter.Tendsto.const_mul` in Mathlib).

## Sources

- H. Weyl, Concerning the differential equations of some boundary layer problems, *Proceedings of the National Academy of Sciences of the United States of America* 27 (1941) 578–583, [doi.org](https://doi.org/10.1073/pnas.27.12.578), Section I, p. 578, and p. 580, for the equation $w''' + 2ww'' = 0$: the same symmetry, $w(z) \mapsto \beta w(\beta z)$ for every constant $\beta > 0$ (p. 578); and, for the solution $f$ with $f(0) = f'(0) = 0$, $f''(0) = 1$ and limiting slope $a > 0$ (eq. (2)), the function $\beta f(\beta z)$ has limiting slope $\beta^2 a$ (eq. (3)) and second derivative $\beta^3$ at the origin (p. 580).
- G. Andrzejczak, M. Nockowska-Rosiak and B. Przeradzki, A note on Blasius type boundary value problems, *Opuscula Mathematica* 33 (2013) 5–17, [doi.org](https://doi.org/10.7494/OpMath.2013.33.1.5), Section 1, p. 6: the symmetry for the Blasius equation $x''' + \tfrac12 x x'' = 0$ of their problem (1.2).
