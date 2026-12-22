# Falkner–Skan similarity reduction for a power-law outer flow

When the outer inviscid speed is a power of the distance along the wall, $U(x) = u_1x^m$, a similarity stream function reduces Prandtl's steady boundary-layer equations to the third-order Falkner–Skan equation $\varphi''' + \varphi\varphi'' + \beta(1 - \varphi'^2) = 0$ with $\beta = 2m/(m+1)$, and the wall and matching conditions to conditions on $\varphi$ at $0$ and at infinity.

Let $u_1 > 0$, $\nu > 0$ and $m > -1$, put $\beta = \frac{2m}{m+1}$, and let the outer speed be $U(x) = u_1x^m$ for $x > 0$, so that $U(x)U'(x) = mu_1^2x^{2m-1}$. The steady [Prandtl boundary-layer equations](prandtl-laminar-boundary-layer-equations.md) with this outer speed, on $x > 0$, $y > 0$, are

$$\frac{\partial u}{\partial x} + \frac{\partial v}{\partial y} = 0, \qquad u\frac{\partial u}{\partial x} + v\frac{\partial u}{\partial y} = U(x)U'(x) + \nu\frac{\partial^2 u}{\partial y^2},$$

together with the wall conditions $u(x, 0) = v(x, 0) = 0$ and the matching condition $u(x, y) \to U(x)$ as $y \to \infty$, for every $x > 0$.

Let $\varphi \in C^3([0, \infty); \mathbb R)$. For $x > 0$ and $y \ge 0$ define the similarity variable and the stream function

$$\xi(x, y) = \sqrt{\frac{(m+1)\,u_1}{2\nu}}\;x^{(m-1)/2}\,y, \qquad \psi(x, y) = \sqrt{\frac{2\nu u_1}{m+1}}\;x^{(m+1)/2}\,\varphi\big(\xi(x, y)\big),$$

and the velocity $u = \partial\psi/\partial y$, $v = -\partial\psi/\partial x$; with $\xi = \xi(x, y)$ it is

$$u(x, y) = U(x)\,\varphi'(\xi), \qquad v(x, y) = -\sqrt{\frac{2\nu u_1}{m+1}}\;x^{(m-1)/2}\Big(\frac{m+1}{2}\,\varphi(\xi) + \frac{m-1}{2}\,\xi\,\varphi'(\xi)\Big).$$

Then $(u, v)$ satisfies the continuity equation at every point with $x > 0$, $y > 0$, and:

1. it satisfies the momentum equation at every point with $x > 0$, $y > 0$ if and only if $\varphi$ satisfies the **Falkner–Skan equation**

    $$\varphi'''(\xi) + \varphi(\xi)\,\varphi''(\xi) + \beta\big(1 - \varphi'(\xi)^2\big) = 0 \qquad \text{for every } \xi > 0;$$

2. it satisfies the wall conditions for every $x > 0$ if and only if $\varphi(0) = \varphi'(0) = 0$;
3. it satisfies the matching condition for every $x > 0$ if and only if $\varphi'(\xi) \to 1$ as $\xi \to \infty$.

So $(u, v)$ solves the boundary-layer problem exactly when $\varphi$ solves the Falkner–Skan boundary-value problem formed by the equation in item 1 and the conditions in items 2 and 3. Its solutions are the subject of [Existence and uniqueness of the convex Falkner–Skan solution for a favourable pressure gradient](convex-falkner-skan-solution-for-a-favourable-pressure-gradient.md) for $m > 0$, that is $0 < \beta < 2$, and of [Falkner–Skan solutions for an adverse pressure gradient](falkner-skan-solutions-for-an-adverse-pressure-gradient.md) for $-\frac15 < m < 0$, that is $-\frac12 < \beta < 0$.

## Depends on

- [Prandtl two-dimensional laminar boundary-layer equations](prandtl-laminar-boundary-layer-equations.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the class $C^3([0, \infty); \mathbb R)$ of the statement.

## Proof depends on

- [Derivatives and integrals of power laws](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): $(x^r)' = rx^{r-1}$ for real $r$ and $x > 0$, used for $U'$, $\xi_x$ and $v = -\psi_x$ (equations (9.78)–(9.81) of the source).
- [Fréchet derivative of a composition](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): the chain rule for $\varphi\big(\xi(x, y)\big)$ and its derivatives in $x$ and in $y$, in $u$, $v$ and the derivatives of $u$ (equations (9.80)–(9.81)).
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): the product rule for $x^{(m+1)/2}\varphi(\xi)$ and for the products of powers of $x$ with $\varphi'(\xi)$ and $\varphi''(\xi)$ in the same equations.

## Remarks

The source's claims beyond the statement above. Schlichting credits the reduction to Falkner and Skan (NACA TM 1217, Chapter IX e, p. 79). He reads $m > 0$ as an accelerated and $m < 0$ as a retarded outer flow, the point $x = 0$ being a stagnation point when $m > 0$ (p. 80), and he works out two special cases (pp. 82–83): $m = 1$, $\beta = 1$ is plane stagnation-point flow, and for the flat plate, $m = 0$ and $\beta = 0$, the substitution $\varphi = f/\sqrt2$, $\xi = \eta/\sqrt2$ turns the equation into Blasius's equation $2f''' + ff'' = 0$ in the variables of the [Blasius similarity reduction](blasius-similarity-reduction.md). Tong uses instead the unscaled variable $\eta = y/\delta(x)$ with $\delta(x) = \sqrt{\nu x/U(x)}$ and the stream function $U(x)\,\delta(x)\,f(\eta)$, in which the equation becomes $f''' + \frac{m+1}{2}ff'' + m(1 - f'^2) = 0$ (Section 3.5.3, pp. 102–103). He notes that the outer pressure falls downstream, $dP/dx < 0$, when $m > 0$ and rises when $m < 0$, and that compared with the flat plate the layer gets thinner downstream in an accelerating flow and thicker in a decelerating one (p. 102).

## Sources

- H. Schlichting, *Lecture Series "Boundary Layer Theory", Part I: Laminar Flows*, NACA Technical Memorandum 1217 (April 1949), translation of the lecture series of the winter semester 1941/42, Chapter IX, Section e, "The Boundary Layer for the Potential Flow $U = u_1x^m$", equations (9.77)–(9.83) and the special cases, pp. 79–83; [NASA Technical Reports Server](https://ntrs.nasa.gov/citations/20040021320).
- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, PDF version dated 10 June 2026, Section 3.5.3, "Boundary Layers with Pressure Gradients", equations (3.47)–(3.48) and the reduced ordinary differential equation, pp. 101–103; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
- V. M. Falkner and S. W. Skan, "Some approximate solutions of the boundary layer equations", Aeronautical Research Council, Reports and Memoranda 1314 (1930) (not read; unverified).
- V. M. Falkner and S. W. Skan, "Solutions of the boundary-layer equations", *Philosophical Magazine* 12, 865–896 (1931) (not read; unverified), [doi.org](https://doi.org/10.1080/14786443109461870).
- H. Schlichting and K. Gersten, *Boundary-Layer Theory*, 9th ed. (Springer, 2017), Section 7.2.2, pp. 172–174 (not read; unverified), [doi.org](https://doi.org/10.1007/978-3-662-52919-5).
