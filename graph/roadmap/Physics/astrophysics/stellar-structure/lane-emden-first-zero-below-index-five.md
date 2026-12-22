# Lane–Emden solutions have a first zero below index 5

For $0 \le n < 5$ the Lane–Emden initial-value problem has a unique solution, which decreases strictly and reaches zero at a finite $\xi_1$ with negative slope; this is what gives polytropes of these indices a finite radius.

Let $n \ge 0$ be real. Consider the singular initial-value problem

$$
\theta'' + \frac{2}{\xi}\theta' + \theta^n = 0, \qquad \theta(0) = 1, \quad \theta'(0) = 0,
$$

understood through the equivalent integral equation $\theta(\xi) = 1 - \int_0^\xi s\,(1 - s/\xi)\,\theta(s)^n\,ds$ while $\theta > 0$.

**Theorem.**

1. For every $n \ge 0$ there is a unique solution on a maximal interval $[0, \xi_1)$ on which $\theta > 0$; it is strictly decreasing there, with $\theta(\xi) = 1 - \xi^2/6 + n\xi^4/120 + O(\xi^6)$.
2. If $0 \le n < 5$, then $\xi_1 < \infty$ and $\theta(\xi)\to0$ as $\xi\uparrow\xi_1$. Its one-sided derivative has a finite strictly negative limit, so $\omega_n:=-\xi_1^2\theta'(\xi_1^-)>0$.
3. If $n=5$, the regular solution stays positive for every finite $\xi$, so $\xi_1=\infty$.

Part 2 is what defines the radius $R = \alpha\xi_1$ and the mass constant $\omega_n$ used in the [polytropic mass–radius relation](polytrope-mass-radius-relation.md); numerical values for $n = 1.5$ and $n = 3$ come from integrating the problem.

## Depends on

- [Lane–Emden equation of a polytropic star](lane-emden-equation.md)

## Proof depends on

- [Lane–Emden equation of a polytropic star](lane-emden-equation.md)
- [Subcritical Hénon–Lane–Emden nonexistence off the origin](../../../Analysis/partial-differential-equations/elliptic-equations/elliptic-rigidity-extrema-and-inverse-problems/subcritical-henon-lane-emden-nonexistence.md): use its unweighted three-dimensional case for $0<n<5$.

## Expansion

A formalization needs the following steps:

1. **Regular centre and continuation.** Obtain local uniqueness and the central series from the integral equation near $\theta=1$. Away from the centre continue the solution while it stays positive. At a finite positive endpoint, a positive limiting value would allow continuation by the regular ODE.
2. **Monotonicity and surface slope.** The integral identity $-\xi^2\theta'(\xi)=\int_0^\xi s^2\theta(s)^n\,ds$ makes the slope negative on the positive interval. At a finite first zero the integral has a finite positive limit, giving the strictly negative one-sided derivative without assuming uniqueness at $\theta=0$ for fractional $n$.
3. **Subcritical indices.** If the regular solution stayed positive on $[0,\infty)$ for $0<n<5$, put $u(x)=v(x)=\theta(|x|)$ on $\mathbb R^3$. The central conditions give continuity at the origin, and the radial Laplacian gives $-\Delta u=u^n$ off it. Apply the linked nonexistence result with weights $A=B=0$ and exponents $p=q=n$: its strict inequality is $6/(n+1)>1$. For $n=0$ the cited nonexistence result does not apply; directly integrating $(\xi^2\theta')'=-\xi^2$ gives the first zero at $\sqrt{6}$.
4. **Critical index.** The strict subcritical inequality does not apply at $n=5$. On this page verify directly that $f(\xi)=(1+\xi^2/3)^{-1/2}$ satisfies $(\xi^2 f')'=-\xi^2 f^5$ and both central conditions. Since $f>0$ on $[0,\infty)$, local uniqueness and continuation from step 1 identify it with the regular solution for all finite $\xi$. This argument uses no result from the closed-form solutions page.

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), Section 4.1 (statement that solutions for $n < 5$ have a finite zero and those for $n \ge 5$ have infinite radius) and Table 4.1.
- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, University of Chicago Press (1939), Chapter IV.
