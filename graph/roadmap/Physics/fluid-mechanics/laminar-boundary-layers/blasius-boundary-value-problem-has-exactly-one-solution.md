# The Blasius boundary-value problem has exactly one solution

The similarity equation of the steady laminar boundary layer on a flat plate, with no slip at the wall and the free-stream speed far from it, has exactly one solution; its velocity profile $f'$ rises from $0$ towards $1$ and its shear $f''$ decreases from a positive value at the wall to $0$.

The [Blasius similarity reduction](blasius-similarity-reduction.md) turns Prandtl's boundary-layer equations for uniform flow past a semi-infinite flat plate into the **Blasius boundary-value problem**: find a three times differentiable function $f : [0, \infty) \to \mathbb{R}$, with one-sided derivatives at $0$, such that

$$
f''' + \tfrac12 f f'' = 0 \ \text{on } [0, \infty), \qquad f(0) = f'(0) = 0, \qquad f'(\eta) \to 1 \ \text{as } \eta \to \infty.
$$

**Theorem.** The Blasius boundary-value problem has exactly one solution $f$. It satisfies $f''(\eta) > 0$ for every $\eta \ge 0$; $f''$ is decreasing on $[0, \infty)$ and $f''(\eta) \to 0$ as $\eta \to \infty$; and $0 \le f'(\eta) < 1$ for every $\eta \ge 0$.

## Depends on

None.

## Proof depends on

- [Every solution of the Blasius problem has $f''(0) > 0$](blasius-solutions-have-positive-second-derivative-at-the-wall.md): a solution solves the shooting problem with the parameter $a = f''(0) > 0$.
- [Global solution of the Blasius shooting problem](global-solution-of-the-blasius-shooting-problem.md): uniqueness for the shooting problem gives $f = f_a$, and $f_a''$ is positive.
- [Monotonicity and limits of the Blasius shooting solution](monotonicity-and-limits-of-the-blasius-shooting-solution.md): the monotonicity of $f_a'$ and $f_a''$, and their limits $h(a)$ and $0$.
- [Scaling law of the Blasius shooting solutions](scaling-law-of-the-blasius-shooting-solutions.md): $f_a$ solves the boundary-value problem exactly when $h(a) = 1$, that is, exactly when $a = h(1)^{-3/2}$.

## Remarks

The source's claims beyond the statement above. Andrzejczak, Nockowska-Rosiak and Przeradzki (Section 1, p. 6) credit a proof of existence and uniqueness to Weyl's 1942 paper in the *Annals of Mathematics*, by a method resting on the scaling symmetry of the equation. They prove existence and uniqueness for the more general problem $x''' + c x^p x'' = 0$, $x(0) = x'(0) = 0$, $x'(t) \to \beta$, with constants $p \ge 1$, $c > 0$ and any $\beta \ge 0$ (Theorems 3.1 and 3.2, pp. 11–13), where for non-integral $p$ they consider only nonnegative solutions (Section 2, p. 6) and where Weyl's method does not apply as simply (p. 6).

## Sources

- G. Andrzejczak, M. Nockowska-Rosiak and B. Przeradzki, A note on Blasius type boundary value problems, *Opuscula Mathematica* 33 (2013) 5–17, [doi.org](https://doi.org/10.7494/OpMath.2013.33.1.5), Theorem 3.1 (existence, p. 11) and Theorem 3.2 (uniqueness, pp. 12–13), with $p = 1$, $c = \tfrac12$ and $\beta = 1$, which give the Blasius problem (1.2) (Section 1, p. 5); the properties of $f''$ and $f'$ from Lemmas 2.1 and 2.2 and their proofs (pp. 6–8).
- H. Weyl, Concerning the differential equations of some boundary layer problems. II, *Proceedings of the National Academy of Sciences of the United States of America* 28 (1942) 100–102, [doi.org](https://doi.org/10.1073/pnas.28.3.100), the Theorem on p. 102, case $\lambda = 0$, for the equation $w''' + 2ww'' = 0$ and the limiting slope $k > 0$: a solution whose derivative increases from $0$ to $k$ and whose second derivative decreases to $0$.
- H. Weyl, On the differential equations of the simplest boundary-layer problems, *Annals of Mathematics* 43 (1942) 381–407 (not read; unverified).
- R. L. Panton, *Incompressible Flow*, 4th edition, Wiley, 2013, for the flat-plate boundary layer (not read; unverified).
