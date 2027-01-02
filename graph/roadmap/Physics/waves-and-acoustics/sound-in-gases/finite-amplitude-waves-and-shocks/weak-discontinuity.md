# Weak discontinuities travel on acoustic characteristics

With $x$ denoting position and $t$ time, let a perfect gas flow isentropically in one dimension without viscosity, heat transfer or body forces. Let $x=b(t)$ be a smooth front on an open time interval. In an open neighbourhood of this graph let the density $\rho>0$ and velocity $u$ be continuous, with $C^1$ extensions from each side across the front. On both sides suppose

$$
\rho_t+(\rho u)_x=0,\qquad \rho(u_t+uu_x)+p_x=0,\qquad p=K\rho^\gamma,
$$

where $p$ is pressure. Use the same constant $K>0$ and heat-capacity ratio $\gamma>1$ on either side. Suppose the one-sided traces of $(\rho_x,u_x)$ differ everywhere along the front. Then the front follows a characteristic: at each time

$$
b'(t)\in\{u-c,u+c\},\qquad c=\sqrt{\gamma p/\rho},
$$

where all gas quantities are evaluated at $(b(t),t)$. The speed relative to the gas is the local sound speed.

## Depends on

- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Ideal-gas sound speed](../speed-of-sound-in-an-ideal-gas.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)

## Sources

- M. Zdanowicz and Z. Peradzyński, [*Propagation of weak discontinuities for quasilinear hyperbolic systems with coefficients functionally dependent on solutions*](https://www.impan.pl/shop/publication/transaction/download/product/84953?download.pdf), *Annales Polonici Mathematici* 109 (2013), §2, (2.1), Theorem 2.1 and proof, pp. 178–180. Here the local state $(\rho,u)$ alone determines the coefficients and the source term vanishes. The one-sided $C^1$ extensions are this page’s formulation of sufficient regularity for the derivative traces in (ii)–(iii); the jump is required everywhere, without the isolated exceptions allowed in (v).
- A. R. Rasmussen, [*Thermoviscous Model Equations in Nonlinear Acoustics: Analytical and Numerical Studies of Shocks and Rarefaction Waves*](https://backend.orbit.dtu.dk/ws/files/5033367/thesis.pdf), PhD thesis, Technical University of Denmark (2009), §3.2, (3.9)–(3.19), pp. 18–19. With dissipation set to zero, (3.18) gives the laboratory speeds and (3.19) the speeds in the gas frame. In the thesis notation $K=p_0/\rho_0^\gamma$, with reference pressure $p_0$ and density $\rho_0$.
- F. Brini and L. Seccia, [*Acceleration Waves in Rational Extended Thermodynamics of Rarefied Monatomic Gases*](https://mdpi-res.com/d_attachment/fluids/fluids-05-00139/article_deploy/fluids-05-00139.pdf), *Fluids* 5 (2020), 139, (9)–(10), pp. 4–5, and §3, p. 5, first two bullets before (13). For their front notation take $\phi=x-b(t)$. Their matrix $B$ multiplies the spatial derivative in the material formulation; the laboratory matrix is $uI+B$, where $I$ is the identity.
