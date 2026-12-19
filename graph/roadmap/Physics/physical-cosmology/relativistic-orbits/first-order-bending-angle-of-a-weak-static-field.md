# First-order bending angle of a weak static spherically symmetric field

If a static, spherically symmetric metric in standard form has $A = 1 - 2a_1M/r + \dots$ and $B = 1 + 2b_1M/r + \dots$, a light ray with impact parameter $b$ is bent by $2(a_1+b_1)M/b + O(M^2/b^2)$.

Work in geometric units with $M>0$. Let

$$ds^2 = -A(r)\,dt^2 + B(r)\,dr^2 + r^2\,d\Omega^2$$

be a static, spherically symmetric, asymptotically flat metric, as on [the bending-integral page](bending-integral-of-a-static-spherically-symmetric-metric.md). Suppose its coefficients are series in $M/r$ with fixed coefficients,

$$A(r) = 1 - 2a_1\frac Mr + O\Big(\frac{M^2}{r^2}\Big),\qquad B(r) = 1 + 2b_1\frac Mr + O\Big(\frac{M^2}{r^2}\Big).$$

For a light ray with impact parameter $b$ that comes from and returns to infinity, let $\alpha(b)$ be its bending angle, the integral of that page. Then, as $M/b\to0$ with the coefficients fixed,

$$\alpha(b) = 2(a_1+b_1)\,\frac Mb + O\Big(\frac{M^2}{b^2}\Big).$$

## Remarks

For the [Schwarzschild metric](../black-holes/schwarzschild-metric.md), $a_1 = b_1 = 1$ (Keeton and Petters, Eq. (41)). So the first-order angle is $4M/b$, their coefficient $A_1 = 4$ in Eqs. (24)–(25). This is the first-order term on [Deflection of light by a spherical mass](light-deflection-by-a-spherical-mass.md).

See also on main: [Images and magnifications of a point-mass lens](../../astrophysics/gravitational-lensing/point-mass-lens.md).

## Depends on

- [Bending integral of a static spherically symmetric metric](bending-integral-of-a-static-spherically-symmetric-metric.md), for the bending angle

## Proof depends on

- [Bending integral of a static spherically symmetric metric](bending-integral-of-a-static-spherically-symmetric-metric.md), for the integral that is expanded

## Sources

- C. R. Keeton and A. O. Petters, Formalism for testing theories of gravity using lensing by compact objects: Static, spherically symmetric case, *Physical Review D* 72 (2005) 104006, [arXiv:gr-qc/0511019v1](https://arxiv.org/abs/gr-qc/0511019v1), §III.C, pp. 6–7 of the arXiv version, in that version's numbering. The pages give: the series (26)–(28) for the coefficients; the impact parameter in terms of the closest approach and its inverse (42)–(44); the bending integral (15) with these coefficients, expanded in $h = M/r_0$ (45)–(46); and the series in $M/b$ with first-order coefficient $A_1 = 2(a_1+b_1)$ (47)–(48). Eqs. (24)–(25) and (41) give the Schwarzschild case. [doi:10.1103/PhysRevD.72.104006](https://doi.org/10.1103/PhysRevD.72.104006).
