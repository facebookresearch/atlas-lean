# Conservation of wave crests and transport of wavenumber

In one space dimension, let $\theta(x,t)$ be a real $C^2$ phase on an open region of the position–time plane. Define the local wavenumber $k=\partial_x\theta$ and angular frequency $\omega=-\partial_t\theta$. They satisfy the crest conservation law

$$
\partial_t k+\partial_x\omega=0.
$$

Suppose in addition that $k>0$ and the phase obeys a local dispersion relation $\omega(x,t)=\Omega(k(x,t),x,t)$, where $\Omega(q,x,t)$ is real and $C^1$ on a neighbourhood of the graph $q=k(x,t)$. Then crest conservation takes the transport form

$$
\partial_t k+\Omega_q(k(x,t),x,t)\,\partial_x k=-\Omega_x(k(x,t),x,t).
$$

Here $\Omega_q$ is the laboratory-frame transport velocity, obtained by differentiating the absolute frequency with respect to wavenumber at fixed position and time. The partial derivative $\Omega_x$ holds the wavenumber argument $q$ fixed, whereas $\partial_x\omega$ differentiates the frequency field.

## Depends on

- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Partial derivative as a Fréchet derivative](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-eq-fderiv-apply.md)
- [Chain rule for Jacobian matrices](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)

## Related topics

- [Group velocity of a narrow-band wave packet](group-velocity-of-a-wave-packet.md)
- [Whitham modulation equations for nonlinear water waves](../../free-boundary-water-waves/stokes-waves-and-asymptotic-regimes/whitham-modulation-equations-for-water-waves.md) include the phase compatibility condition in a larger system for a Stokes wavetrain.

## Sources

- T. Halsne, K. H. Christensen, G. Hope and Ø. Breivik, [*Ocean wave tracing v.1: a numerical solver of the wave ray equations for ocean waves on variable currents at arbitrary depths*](https://gmd.copernicus.org/articles/16/6515/2023/), Geoscientific Model Development 16 (2023), §2.1, pp. 6516–6517, text following (3) and (4)–(8). Here $\theta$ denotes their $\chi'$. The statement takes their phase derivatives as definitions and uses the $\Omega$ forms of the equations before substitution of the water-wave law. The differentiability assumptions make the cross differentiation and chain rule classical.
- Mathlib, [pointwise symmetry of the second Fréchet derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Symmetric.lean#L536-L554), `ContDiffAt.isSymmSndFDerivAt` (local calculus input).
