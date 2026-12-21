# Blasius contour-integral force and pitching-moment theorem

In steady two-dimensional inviscid incompressible irrotational flow past any smooth closed body contour $C$ with exterior complex velocity $W(z) = u - iv$, the net pressure force and moment satisfy $F_x - i F_y = \frac{i\rho}{2}\oint_C W(z)^2\,dz$ and $M_0 = \operatorname{Re}\big(-\frac{\rho}{2}\oint_C z W(z)^2\,dz\big)$.

**Theorem (Blasius).** Let $\rho > 0$ be a constant fluid density, let $K \subset \mathbb{C}$ be a compact body bounded by a positively oriented (counterclockwise) piecewise-$C^1$ simple closed curve $C = \partial K$, and let $W(z) = u(x,y) - iv(x,y)$ be holomorphic on the open exterior domain $\mathbb{C} \setminus K$ and continuous up to $C$. Assume steady inviscid incompressible irrotational flow with zero body force, so the pressure satisfies Bernoulli's law $p + \frac{1}{2}\rho|W|^2 = p_0$ (constant) throughout $\mathbb{C} \setminus K$, and assume the body boundary $C$ is a streamline (no penetration: $\operatorname{Im}(W(z)\,dz) = u\,dy - v\,dx = 0$ along $C$).

Then the net fluid pressure force $(F_x, F_y)$ exerted on $K$ and the counterclockwise pitching moment $M_0$ about the origin $z = 0$ are given by the **Blasius contour integrals**:

$$
F_x - i F_y = \frac{i\rho}{2}\oint_C W(z)^2\,dz, \qquad M_0 = \operatorname{Re}\!\left(-\frac{\rho}{2}\oint_C z\,W(z)^2\,dz\right).
$$

Because $W(z)^2$ and $z W(z)^2$ are holomorphic on $\mathbb{C} \setminus K$, Cauchy's theorem allows deforming $C$ to any positively oriented closed contour $C'$ enclosing $K$ in $\mathbb{C} \setminus K$ without changing $(F_x, F_y)$ or $M_0$.

## Context

General two-dimensional aerodynamic force theorem valid for arbitrary smooth closed profiles (not restricted to circles or Joukowski airfoils), enabling lift computation from far-field Laurent coefficients alone.

## Depends on

- [The Bernoulli head is constant along a streamline](../../bernoulli-s-theorem-along-a-streamline/bernoulli-along-streamline.md)
- [Complex velocity potential for steady two-dimensional irrotational incompressible flow](../../rotational-fluid-motion/complex-velocity-potential-for-planar-irrotational-flow.md)

## Proof depends on

- [The Bernoulli head is constant along a streamline](../../bernoulli-s-theorem-along-a-streamline/bernoulli-along-streamline.md)
- [Complex velocity potential for steady two-dimensional irrotational incompressible flow](../../rotational-fluid-motion/complex-velocity-potential-for-planar-irrotational-flow.md)

## Expansion

Along the counterclockwise contour $C$, the inward normal force element into the body is $(dF_x, dF_y) = p(-dy, dx)$, so $dF_x - i dF_y = -i p\,d\bar z$. Substituting Bernoulli's pressure $p = p_0 - \frac{1}{2}\rho W\overline{W}$ kills the constant $p_0$ around the closed curve and gives $dF_x - i dF_y = \frac{i\rho}{2}W\overline{W}\,d\bar z$. Because $C$ is a streamline, $W\,dz$ is purely real along $C$, hence $\overline{W}\,d\bar z = W\,dz$, yielding $F_x - i F_y = \frac{i\rho}{2}\oint_C W(z)^2\,dz$. Similarly, $dM_0 = p(x\,dx + y\,dy) = \operatorname{Re}(p\,z\,d\bar z)$ yields the pitching-moment integral.

## Sources

- H. Blasius, "Funktionentheoretische Methoden in der Hydrodynamik", *Zeitschrift für Mathematik und Physik* 58, 90–110 (1910).
- G. K. Batchelor, *An Introduction to Fluid Dynamics* (Cambridge University Press, 1967), Chapter 6, pp. 406–415, [Cambridge Core](https://doi.org/10.1017/CBO9780511800955).
- L. M. Milne-Thomson, *Theoretical Hydrodynamics*, 5th ed. (Macmillan, 1968), Section 6.41.
