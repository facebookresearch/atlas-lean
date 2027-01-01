# Multipoles of a linearly polarized plane wave

Take angular frequency $\omega>0$, vacuum wave speed $c>0$ and $k=\omega/c$. Suppress the time factor $e^{-i\omega t}$ at time $t$. In a right-handed Cartesian frame take a unit electric phasor polarized along $x$ and propagating along positive $z$. For $u=kr>0$, $z=r\cos\theta$, $0<\theta<\pi$ and $0\le\phi<2\pi$, put $A_n=i^n(2n+1)/(n(n+1))$ for $n\ge1$. The electric field and magnetic induction have the regular expansions

$$
\begin{aligned}
\mathbf E_{\rm inc}=\hat{\mathbf x}e^{ikz}
 &=\sum_{n=1}^\infty A_n\big(\mathbf M_{o1n}^{(1)}(u)-i\mathbf N_{e1n}^{(1)}(u)\big),\\
\mathbf B_{\rm inc}=\frac{k}{\omega}\hat{\mathbf y}e^{ikz}
 &=\frac{k}{i\omega}\sum_{n=1}^\infty A_n\big(\mathbf N_{o1n}^{(1)}(u)-i\mathbf M_{e1n}^{(1)}(u)\big).
\end{aligned}
$$

Here hats denote unit coordinate vectors, $i^2=-1$, and each sum is the limit of partial sums in increasing degree at the given point, component by component.

## Depends on

- [Order-one vector spherical waves](order-one-vector-spherical-waves.md): the regular radial branch and the phase of the angular functions.
- [In vacuum every frequency travels at $c$: $\omega = c|k|$ and $\lambda\nu = c$](../electromagnetic-radiation-foundations/vacuum-dispersion-relation-of-harmonic-plane-waves.md): the vacuum relation between frequency and wavenumber.
- [Transversality, field magnitudes and energy flux of a vacuum plane wave](../electromagnetic-radiation-foundations/vacuum-plane-waves-are-transverse-with-e-equal-to-c-b.md): orientation and normalization of the two fields.
- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): ordered partial sums for each real and imaginary component.

## Proof depends on

- [Legendre polynomial eigenmodes](../../../Analysis/operator-theory/compact-and-fredholm/spectrum-of-compact-operators/finite-energy-legendre-eigenproblems/finite-energy-legendre-polynomial-basis.md): expand the scalar exponential in ordinary Legendre polynomials.
- [Associated Legendre functions on the interval](../../../Analysis/operator-theory/compact-and-fredholm/spectrum-of-compact-operators/finite-energy-legendre-eigenproblems/associated-legendre-functions-on-the-interval.md): the Rodrigues formula for the coefficients.
- [An entire solution pair for the free radial equation](../../../Analysis/special-functions/bessel-functions/energy-normalized-free-radial-solutions/an-entire-solution-pair-for-the-free-radial-equation.md): the differential formula for $j_n$.
- [Product rule in integral form](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md): repeated integration by parts for the scalar coefficients.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): convergence on compact sets in the radial and angular variables.
- [Termwise differentiation of locally normally convergent holomorphic series](../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md): differentiation of the scalar series in each variable.

## Sources

- A. Lakhtakia and T. G. Mackay, [*Electromagnetic scattering by homogeneous, isotropic, dielectric-magnetic sphere with topologically insulating surface states*](https://arxiv.org/pdf/2003.12963v1), JOSA B 33 (2016), 603–609, arXiv:2003.12963v1, §2.1, p. 2, (1)–(3), and §2.10, p. 7, (35)–(36). The normalization in (3) is included in $A_n$.
