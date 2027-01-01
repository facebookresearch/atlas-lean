# Noncirculatory lift from the pitch–plunge chord potential

Use Theodorsen’s force and motion signs. Let $b>0$ be the semichord, $a\in\mathbb R$ the pitch-axis position in semichords, $\rho>0$ the fluid density, and $U>0$ the uniform stream speed. Let $h,\alpha:\mathbb R\to\mathbb R$ be twice continuously differentiable plunge and pitch functions, with dots denoting time derivatives. Write $\xi=X/b$ for the dimensionless chord coordinate. For a plate with no independently moving flap, take the upper-face disturbance-potential trace due to the plate motion alone to be

$$\phi(\xi,t)=b\left(U\alpha(t)+\dot h(t)+b(\xi/2-a)\dot\alpha(t)\right)\sqrt{1-\xi^2},\qquad -1<\xi<1,$$

with opposite trace on the lower face. Suppose the upper-minus-lower pressure difference is $\Delta p(\xi,t)=-2\rho\bigl(\partial_t\phi(\xi,t)+(U/b)\partial_\xi\phi(\xi,t)\bigr)$. Define the upward noncirculatory lift per unit span by

$$L_{\mathrm{nc}}(t)=-\int_{-b}^{b}\Delta p(X/b,t)\,dX=-b\int_{-1}^{1}\Delta p(\xi,t)\,d\xi,$$

where both integrals are improper Riemann integrals at the chord endpoints. Then for every $t\in\mathbb R$,

$$L_{\mathrm{nc}}(t)=\pi\rho b^2\left(\ddot h(t)+U\dot\alpha(t)-ab\ddot\alpha(t)\right).$$

## Depends on

- [Theodorsen’s force and motion sign convention](theodorsen-force-and-motion-signs.md)

## Proof depends on

None.

## Sources

- T. Theodorsen, "General theory of aerodynamic instability and the mechanism of flutter," NACA Report 496 (1935), https://ntrs.nasa.gov/citations/19930090935, Velocity Potentials table, p. 5; linearized pressure difference and Eq. (I), p. 6, with the flap motion set to zero.
