# Angular orthogonality in the Mie expansion

For positive integer degrees $n,l$, let $\pi_n$ and $\tau_n$ be the real order-one angular functions of the vector spherical waves, with $\pi_n(\theta)=P_n'(\cos\theta)$ and $\tau_n(\theta)=(\sin\theta\,\pi_n(\theta))'$, where $P_n$ is the ordinary Legendre polynomial. With all factors evaluated at $\theta$ and $\delta_{nl}$ equal to one for equal indices and zero otherwise,

$$
\begin{aligned}
\int_0^\pi (\pi_n\pi_l+\tau_n\tau_l)\sin\theta\,d\theta
 &=\frac{2n^2(n+1)^2}{2n+1}\delta_{nl},\\
\int_0^\pi (\pi_n\tau_l+\tau_n\pi_l)\sin\theta\,d\theta&=0.
\end{aligned}
$$

The integrals use the continuous endpoint values.

## Depends on

- [Order-one vector spherical waves](order-one-vector-spherical-waves.md): angular factors for the two polarizations.
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): real integration against Lebesgue measure.

## Proof depends on

- [Legendre polynomial eigenmodes](../../../Analysis/operator-theory/compact-and-fredholm/spectrum-of-compact-operators/finite-energy-legendre-eigenproblems/finite-energy-legendre-polynomial-basis.md): Legendre orthogonality and the differential equation.
- [Associated Legendre functions on the interval](../../../Analysis/operator-theory/compact-and-fredholm/spectrum-of-compact-operators/finite-energy-legendre-eigenproblems/associated-legendre-functions-on-the-interval.md): Rodrigues normalization for evaluating the squared norm.
- [Product rule in integral form](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md): integration by parts in the polar variable.
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the boundary term in the mixed integral.

## Sources

- A. Lakhtakia and T. G. Mackay, [*Electromagnetic scattering by homogeneous, isotropic, dielectric-magnetic sphere with topologically insulating surface states*](https://arxiv.org/pdf/2003.12963v1), JOSA B 33 (2016), 603–609, arXiv:2003.12963v1, Appendix, p. 12, (62)–(63) with azimuthal order one.
