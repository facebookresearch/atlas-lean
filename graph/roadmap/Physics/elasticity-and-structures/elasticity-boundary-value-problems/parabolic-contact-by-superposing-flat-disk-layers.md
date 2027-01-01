# Parabolic contact by superposing flat disk layers

Let a rigid paraboloid of profile $r^2/(2R)$, with $R>0$, indent a homogeneous isotropic linearly elastic half-space without friction or adhesion. Use the small-slope model, with $r$ the distance from the axis and $z$ depth into the solid. Let $\mu>0$ be the shear modulus, $-1\lt\nu\lt1/2$ the Poisson ratio and $E^*=2\mu/(1-\nu)$ the effective modulus.

For contact radius $a>0$, the flat disk layers of radii $0\lt s\lt a$ with pressure increments

$$
\frac{2E^*}{\pi R}\frac{s\,ds}{\sqrt{s^2-r^2}}\quad(r\lt s)
$$

and zero pressure outside each layer give a contact solution with indentation $a^2/R$. The inward pressure on the surface with outward normal $-e_z$ is

$$
p(r)=\begin{cases}
\dfrac{2E^*}{\pi R}\sqrt{a^2-r^2},&0\le r\le a,\\
0,&r>a.
\end{cases}
$$

The gap $r^2/(2R)+w_p(r)-a^2/R$, with $w_p$ the inward surface displacement, is zero on the contact disk and strictly positive outside. The disk average and peak are

$$
p_0=\frac{2}{a^2}\int_0^a r p(r)\,dr=\frac{4E^*a}{3\pi R},\qquad p(0)=\frac32p_0.
$$

On an internal plane with normal $+e_z$ the stress is negative in compression. For $r>0$ and $z>0$ the vertical normal and radial shear components of the superposed stress agree with the dimensionless Huber profiles at radius $a$ scaled by the **mean** pressure:

$$
(\sigma_{zz},\sigma_{rz})(r,z)=p_0\big(H_{zz}(r,z),H_{rz}(r,z)\big).
$$

On the axis at depth $z>0$ the normal stress and the limiting shear are

$$
\sigma_{zz}(0,z)=-\frac{3p_0}{2}\frac{a^2}{a^2+z^2},\qquad \sigma_{rz}(0,z)=0.
$$

## Depends on

- [Cauchy traction vector](../linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/traction.md)
- [Admissible frictionless contact states](../contact-and-tribology/contact-and-lubrication/is-admissible-contact-zero-tangent-iff.md)
- [Boussinesq normal surface displacement](../hertzian-contact/boussinesq-normal-surface-displacement.md)
- [Huber stress components beneath a parabolic indenter](huber-stress-components-beneath-a-parabolic-indenter.md): definitions of $H_{zz}$ and $H_{rz}$ for comparison.

## Proof depends on

- [Half space point traction kernel and superposition](half-space-point-traction-kernel-and-superposition.md)
- [Surface response to a flat circular punch](../hertzian-contact/surface-response-to-a-flat-circular-punch.md)
- [Surface displacement under Hertz pressure](../hertzian-contact/surface-displacement-under-hertz-pressure.md)
- [Nonnegative polar integration on the complex plane](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/nonnegative-polar-integration-on-the-complex-plane.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Integral of $1/(a + b\cos\theta)$ over a period](../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/integral-one-div-add-mul-cos-eq.md)
- [Identity theorem for analytic functions](../../../Analysis/complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md)
- [Selecting the half power](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-complex-square-root/selecting-the-half-power.md)

## Expansion

- Determine the pressure scale from the curvature of the contact profile and compare the displacements inside and outside the disk.
- Compute the two stress components by differentiating the potential at positive depth, treating the axis separately.

## Sources

- V. L. Popov, M. Heß and E. Willert, [*Handbook of Contact Mechanics: Exact Solutions of Axisymmetric Contact Problems*](https://depositonce.tu-berlin.de/bitstreams/f8b48423-a130-4e72-b9e7-bd89b8d10233/download#page=28), Springer (2019), §2.5.3, pp. 15–18, (2.28)–(2.33) (not read; unverified), for the parabolic contact case.
- The layer construction and the comparison with the Huber profiles are derived here.
