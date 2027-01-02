# Radial current of the separated Coulomb branch

Let $m,\hbar,k>0$, $\kappa\in\mathbb R\setminus\{0\}$,
$E=\hbar^2k^2/(2m)$ and $\eta=m\kappa/(\hbar^2 k)$. Consider the regular
three-dimensional Coulomb wave $\psi$ of energy $E$ for the potential
$\kappa/r$, normalized to unit incident amplitude along the positive $z$ axis.
Write $r$ for distance from the centre, $\theta$ for the polar angle,
$z=r\cos\theta$ and $R=k(r-z)$. Use real logarithms.

With $f(\theta)$ the [exact outgoing amplitude](outgoing-amplitude-with-logarithmic-coulomb-phases.md),
separate the branches by setting

$$
\psi_{\rm in}=e^{i(kz+\eta\log R)}\left(1+\frac{\eta^2}{iR}\right),
\qquad \psi_{\rm out}=\psi-\psi_{\rm in}.
$$

At each fixed $0\lt\theta\lt\pi$, as $r\to\infty$, the remainder

$$
w=\psi_{\rm out}-f(\theta)\frac{e^{i(kr-\eta\log(2kr))}}{r}
$$

satisfies $w=o(r^{-1})$ and $\partial_r w=o(r^{-1})$. The incident term
satisfies $\partial_z\psi_{\rm in}=i(k-\eta/r)\psi_{\rm in}+O(r^{-2})$.
Here $\partial_r$ holds the direction fixed, whereas $\partial_z$ holds the
two transverse Cartesian coordinates fixed.

For either directional derivative $\partial_a$ put
$J_a(u)=(\hbar/m)\operatorname{Im}(\overline u\,\partial_a u)$.
The two current limits are

$$
\lim_{r\to\infty}J_z(\psi_{\rm in})=\frac{\hbar k}{m},\qquad
\lim_{r\to\infty}r^2J_r(\psi_{\rm out})=\frac{\hbar k}{m}|f(\theta)|^2.
$$

These are currents of the separate branches, not the current of their sum.

## Depends on

- [Regular wave for a Coulomb centre](regular-wave-for-a-coulomb-centre.md)
- [Outgoing amplitude with logarithmic Coulomb phases](outgoing-amplitude-with-logarithmic-coulomb-phases.md)
- [Probability current in an electromagnetic field](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/schrodinger-wave-mechanics/probability-current-in-an-electromagnetic-field.md) with zero vector potential.

## Proof depends on

- [Kummer equation for the complex hypergeometric series](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/kummer-equation-for-the-complex-hypergeometric-series.md)
- [Addition law for the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Derivative of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Equality of unit-circle exponentials](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

Control the radial derivative of the remainder using the differential equation
in $R$. A bound on the remainder alone does not bound its derivative.

## Sources

- M. C. Li, [*Spheroidal analysis of Coulomb scattering*](https://vtechworks.lib.vt.edu/server/api/core/bitstreams/558c3697-5405-47b2-9b4b-f0aa1d4ea41a/content#page=6), *J. Math. Phys.* 15 (1974), §4, (4.7), p. 574 (not read; unverified), for the exact amplitude including its phase. The derivative estimates and current limits are derived here.
