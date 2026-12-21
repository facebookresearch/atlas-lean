# Scaling law of the Blasius shooting solutions

For every positive parameter, the solution of the Blasius shooting problem is a rescaling of the one with second derivative $1$ at the origin, so the limiting slope grows like the $2/3$ power of the parameter, and exactly one positive parameter gives limiting slope $1$.

For $a > 0$, let $f_a : [0, \infty) \to \mathbb{R}$ be the solution of the shooting problem

$$
f''' + \tfrac12 f f'' = 0, \qquad f(0) = 0, \quad f'(0) = 0, \quad f''(0) = a
$$

([Global solution of the Blasius shooting problem](global-solution-of-the-blasius-shooting-problem.md)), and let $h(a) = \lim_{\eta \to \infty} f_a'(\eta)$, which is finite and positive ([Monotonicity and limits of the Blasius shooting solution](monotonicity-and-limits-of-the-blasius-shooting-solution.md)).

**Theorem.** For every $a > 0$,

$$
f_a(\eta) = a^{1/3} f_1\big(a^{1/3} \eta\big) \quad (\eta \ge 0), \qquad h(a) = a^{2/3}\, h(1).
$$

In particular $h(a) = 1$ exactly when $a = h(1)^{-3/2}$.

## Depends on

- [Global solution of the Blasius shooting problem](global-solution-of-the-blasius-shooting-problem.md)
- [Monotonicity and limits of the Blasius shooting solution](monotonicity-and-limits-of-the-blasius-shooting-solution.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): the powers $a^{1/3}$, $a^{2/3}$ and $h(1)^{-3/2}$.

## Proof depends on

- [Scaling symmetry of the Blasius equation](scaling-symmetry-of-the-blasius-equation.md): with $k = a^{1/3}$, the function $\eta \mapsto k f_1(k\eta)$ solves the shooting problem with parameter $k^3 = a$, and its derivative tends to $k^2 h(1)$.
- [Global solution of the Blasius shooting problem](global-solution-of-the-blasius-shooting-problem.md): uniqueness identifies that function with $f_a$.
- [Monotonicity and limits of the Blasius shooting solution](monotonicity-and-limits-of-the-blasius-shooting-solution.md): $h(1)$ is finite and positive.
- [Real powers of a positive number are positive](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-pos-of-pos.md): $k = a^{1/3} > 0$, and $h(1)^{-3/2} > 0$.
- [Real power with a natural exponent](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-nat-cast.md): $k^3$ and $k^2$ as real powers of $k$.
- [Real power with a product exponent](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-mul.md): $k^3 = a^{(1/3) \cdot 3}$ and $k^2 = a^{2/3}$, and $\big(h(1)^{-3/2}\big)^{2/3} = h(1)^{-1}$; conversely, raising $a^{2/3} = h(1)^{-1}$ to the power $3/2$ gives $a = h(1)^{-3/2}$.
- [Real power with exponent one](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-one.md): $a^{(1/3) \cdot 3} = a^1 = a$.
- [Real power with a negated exponent](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-neg.md): $h(1)^{-1} = 1/h(1)$, so $a^{2/3} h(1) = 1$ exactly when $a = h(1)^{-3/2}$.

## Sources

- H. Weyl, Concerning the differential equations of some boundary layer problems, *Proceedings of the National Academy of Sciences of the United States of America* 27 (1941) 578–583, [doi.org](https://doi.org/10.1073/pnas.27.12.578), Section I, p. 578, eqs. (2)–(3), and p. 580: for the equation $w''' + 2ww'' = 0$, with $f$ the solution having $f(0) = f'(0) = 0$, $f''(0) = 1$ and limiting slope $a$ (eq. (2)), the function $w(z) = \beta f(\beta z)$ has limiting slope $\beta^2 a$, which equals a prescribed $V > 0$ for the constant $\beta$ of eq. (3), and $w''(0) = \beta^3$.
- G. Andrzejczak, M. Nockowska-Rosiak and B. Przeradzki, A note on Blasius type boundary value problems, *Opuscula Mathematica* 33 (2013) 5–17, [doi.org](https://doi.org/10.7494/OpMath.2013.33.1.5), Section 1, p. 6: for the Blasius problem (1.2), whose equation is $x''' + \tfrac12 x x'' = 0$, the scaling symmetry reduces the problem to the initial condition $x(0) = x'(0) = 0$, $x''(0) = 1$, the method they credit to Weyl.
