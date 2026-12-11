# Second Bianchi identity for principal connections

The curvature $2$-form $\Omega$ of any smooth principal connection $\omega$ satisfies the covariant differential identity $D\Omega = d\Omega + [\omega \wedge \Omega] = 0$.

Let $\pi : P \to M$ be a smooth principal $G$-bundle equipped with a smooth connection $1$-form $\omega \in \Omega^1(P; \mathfrak{g})$ and horizontal $\operatorname{Ad}$-equivariant curvature $2$-form $\Omega = D\omega = d\omega + \frac{1}{2}[\omega \wedge \omega]$.

**Theorem (Second Bianchi identity).** The exterior covariant derivative of the curvature vanishes identically on $P$:

$$
D\Omega = d\Omega + [\omega \wedge \Omega] = 0.
$$

Equivalently, in any local section $s : U \to P$ with local gauge potential $A = s^* \omega$ and field strength $F_A = s^* \Omega$,

$$
d_A F_A := dF_A + [A \wedge F_A] = 0.
$$

In local coordinates on $U$, with covariant derivative

$$
D_\lambda F_{\mu\nu} = \partial_\lambda F_{\mu\nu} + [A_\lambda, F_{\mu\nu}],
$$

the second Bianchi identity reads

$$
D_\lambda F_{\mu\nu} + D_\mu F_{\nu\lambda} + D_\nu F_{\lambda\mu} = 0.
$$

The proof differentiates the structure equation $\Omega = d\omega + \frac{1}{2}[\omega \wedge \omega]$, uses $d^2 \omega = 0$ and the graded Jacobi identity $[\omega \wedge [\omega \wedge \omega]] = 0$, and evaluates on horizontal vector fields where $\omega$ vanishes. For $G = \mathrm{U}(1)$, the identity reduces to the homogeneous Maxwell equations $dF = 0$.

## Depends on

- [Curvature two-form and Cartan's second structure equation](curvature-two-form-and-structure-equation.md)

## Proof depends on

- [Curvature two-form and Cartan's second structure equation](curvature-two-form-and-structure-equation.md)

## Sources

- M. J. D. Hamilton, *Mathematical Gauge Theory: With Applications to the Standard Model of Particle Physics*, Universitext, Springer, 2017. https://doi.org/10.1007/978-3-319-68439-0, Chapter 5, §5.14, Theorem 5.14.1 (second Bianchi identity $D\Omega = 0$).
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience / Wiley, 1963 (ISBN 978-0-471-15733-5), Chapter II, §5, Theorem 5.4 (Bianchi identity $D\Omega = 0$).
- D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981 (Dover reprint 2005, ISBN 978-0-486-44546-5), Chapter 2 (Bianchi identity for the curvature form).
