# First-order coefficients of the standard and isotropic forms of a weak static field

A static, spherically symmetric weak field can be written in isotropic form, with first-order Eddington–Robertson parameters $\alpha'$ and $\gamma'$, or in standard form, with first-order coefficients $a_1$ and $b_1$. These satisfy $a_1 = \alpha'$ and $b_1 = \gamma'$, and the Schwarzschild metric has all four equal to $1$.

Work in geometric units with $M > 0$. Let a static, spherically symmetric, asymptotically flat metric be written both in isotropic form

$$ds^2 = -A'(r')\,dt^2 + B'(r')\big(dr'^2 + r'^2\,d\Omega^2\big)$$

and in standard form

$$ds^2 = -A(r)\,dt^2 + B(r)\,dr^2 + r^2\,d\Omega^2 .$$

The two radial coordinates are related by

$$A(r) = A'(r'),\qquad r^2 = B'(r')\,r'^2,\qquad B(r)\,dr^2 = B'(r')\,dr'^2,$$

with $r'/r\to1$ as $r\to\infty$. Suppose that, as $M/r'\to0$ and $M/r\to0$,

$$A'(r') = 1 - 2\alpha'\frac M{r'} + O\Big(\frac{M^2}{r'^2}\Big),\qquad B'(r') = 1 + 2\gamma'\frac M{r'} + O\Big(\frac{M^2}{r'^2}\Big),$$

$$A(r) = 1 - 2a_1\frac Mr + O\Big(\frac{M^2}{r^2}\Big),\qquad B(r) = 1 + 2b_1\frac Mr + O\Big(\frac{M^2}{r^2}\Big).$$

Then $a_1 = \alpha'$ and $b_1 = \gamma'$.

For the [Schwarzschild metric](../black-holes/schwarzschild-metric.md), whose standard form is $A = 1 - 2M/r$, $B = (1-2M/r)^{-1}$, the coefficients are $a_1 = b_1 = 1$. The Eddington–Robertson parameters are normalized so that it has $\alpha' = \gamma' = 1$.

## Depends on

- [Schwarzschild metric](../black-holes/schwarzschild-metric.md), for the values $a_1 = b_1 = \alpha' = \gamma' = 1$

## Proof depends on

None.

## Sources

- C. R. Keeton and A. O. Petters, Formalism for testing theories of gravity using lensing by compact objects: Static, spherically symmetric case, *Physical Review D* 72 (2005) 104006, [arXiv:gr-qc/0511019v1](https://arxiv.org/abs/gr-qc/0511019v1), §III.C.1, pp. 5–6 of the arXiv version, in that version's numbering. The pages give: the standard-form series (26)–(28); the isotropic form (29) and its Eddington–Robertson series (30)–(31); the Schwarzschild values of the parameters (32); the relations between the two forms (33)–(34), fixing the constant so that $r'/r\to1$; the correspondence $a_1 = \alpha'$, $b_1 = \gamma'$ (35)–(36); and the Schwarzschild coefficients $a_1 = b_1 = 1$ (41). [doi:10.1103/PhysRevD.72.104006](https://doi.org/10.1103/PhysRevD.72.104006).
