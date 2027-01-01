# Shear, heat and sound modes near equilibrium

Fix the parameters of the [linearized compressible fluid at rest](plane-wave-equations-for-a-compressible-fluid.md).
For a real wave vector $\mathbf k\in\mathbb R^3$ of length $k > 0$ use
the factor $\exp(i(\mathbf k\cdot x-\omega t))$. Write $c$ for the
isentropic sound speed, $\rho$ for mass density, $\eta$ and $\zeta$ for
shear and bulk viscosities, $D_T=\kappa/(\rho C_p)$ for thermal diffusivity
and $\gamma=C_p/C_v$ for the ratio of specific heats. Here $\kappa$ is
thermal conductivity and $C_p,C_v$ are per unit mass.

For all sufficiently small $k > 0$ the [longitudinal cubic](longitudinal-dispersion-cubic.md)
in $X=\omega/(ck)$ has three simple roots. There exist two independent
shear modes with transverse velocity and no density or entropy perturbation.
Their amplitudes, together with those of one longitudinal mode for each
root, form a basis of the five-dimensional complex space of density,
velocity and specific entropy amplitudes.

The longitudinal modes comprise one thermal (entropy) mode and two
sound modes. As $k\downarrow 0$ their frequencies satisfy

$$
\begin{aligned}
\omega_{\rm th}&=-iD_T k^2+o(k^2),\\
\omega_\pm&=\pm ck-i\Gamma k^2+o(k^2),\\
\Gamma&=\frac12\left[\frac{4\eta/3+\zeta}{\rho}+(\gamma-1)D_T\right].
\end{aligned}
$$

Each complex remainder divided by $k^2$ tends to zero. The attenuation
is temporal at fixed real wave vector. For the driven problem see
[spatial attenuation at a prescribed frequency](../../../waves-and-acoustics/sound-in-gases/plane-sound-attenuation.md).

## Depends on

- [Plane-wave equations for a compressible fluid at rest](plane-wave-equations-for-a-compressible-fluid.md)
- [Longitudinal dispersion cubic and mode amplitudes](longitudinal-dispersion-cubic.md)
- [Little-o notation](../../../../Analysis/asymptotic-analysis/little-o-along-a-filter/eventual-bounds-at-every-positive-scale.md)

## Proof depends on

- [Two transverse shear polarizations](transverse-shear-polarizations.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Taylor expansion with little-o remainder](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-is-little-o-multivariable.md)
- [Degree bound on the root count](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [Vandermonde matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/vandermonde-matrices/rows-of-successive-powers.md)
- [Zero determinant and nonzero solutions of a homogeneous system](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md)

## Expansion

Check the three root branches through $X=0,1,-1$ at $k=0$ in real and
imaginary coordinates. Verify simplicity, the first derivatives and the
remainders after restoring $\omega=ckX$. Check independence of the five
amplitudes even if the thermal and shear frequencies coincide.

## Sources

See the [fluid conventions and comparison of coefficients](README.md#sources).
The frequency expansions with little-o remainders and the basis assertion
are derived here.
