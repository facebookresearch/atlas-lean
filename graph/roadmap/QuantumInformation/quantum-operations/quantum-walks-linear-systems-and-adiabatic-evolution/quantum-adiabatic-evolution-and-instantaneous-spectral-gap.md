# Quantum adiabatic evolution and instantaneous spectral gap

Let $H(s)$ act on a finite-dimensional complex Hilbert space of dimension at least two. Consider a [path of Hermitian operators](../../not-yet-classified/part-01/adiabatic-evolution/is-hermitian-c2-path.md) defined for real $s$ and twice continuously differentiable on $[0,1]$. For example, the [linear interpolation](../../not-yet-classified/part-01/adiabatic-evolution/linear-interpolation.md) $H(s)=(1-s)H_0+sH_1$ between Hermitian operators $H_0$ and $H_1$ [has these properties](../../not-yet-classified/part-01/adiabatic-evolution/is-hermitian-c2-path-linear-interpolatio.md).

At each $s$, the [ground energy](../../not-yet-classified/part-01/adiabatic-evolution/ground-energy.md) $E_0(s)$ is [an eigenvalue](../../not-yet-classified/part-01/adiabatic-evolution/has-eigenvalue-ground-energy.md) of $H(s)$ and [the least one](../../not-yet-classified/part-01/adiabatic-evolution/ground-energy-le.md). Write $P_0(s)$ for the [orthogonal projector](../../not-yet-classified/part-01/adiabatic-evolution/ground-projection.md) onto the [ground space](../../not-yet-classified/part-01/adiabatic-evolution/ground-space.md) $\ker(H(s)-E_0(s)I)$, where $I$ is the identity.

The [instantaneous spectral gap](../../not-yet-classified/part-01/adiabatic-evolution/spectral-gap.md) uses the next **distinct** eigenvalue. If the spectrum $\sigma(H(s))$ contains another eigenvalue, [the gap is positive](../../not-yet-classified/part-01/adiabatic-evolution/spectral-gap-pos.md):

$$
\Delta(s)=\min\bigl(\sigma(H(s))\setminus\{E_0(s)\}\bigr)-E_0(s)>0.
$$

With no other eigenvalue, the real infimum of the empty set is taken as zero, so the formula with an infimum gives $-E_0(s)$, not a separation between levels. The [gap along the path](../../not-yet-classified/part-01/adiabatic-evolution/min-spectral-gap.md) is the infimum $\Delta_{\min}=\inf_{s\in[0,1]}\Delta(s)$. Its definition does not require positivity or attainment.

For a run time $T>0$, a [rescaled adiabatic evolution](../../not-yet-classified/part-01/adiabatic-evolution/is-adiabatic-evolution.md) is a state path $\psi_T$ starting at a unit vector in the ground space of $H(0)$ and satisfying

$$
i\,\psi_T'(s)=T H(s)\psi_T(s),\qquad 0\le s\le 1,
$$

with derivatives taken within the interval. Two solutions with the [same initial vector agree](../../not-yet-classified/part-01/adiabatic-evolution/eq-on.md) on that interval. The evolution [preserves unit norm](../../not-yet-classified/part-01/adiabatic-evolution/norm-eq-one.md), and its [endpoint error](../../not-yet-classified/part-01/adiabatic-evolution/adiabatic-error.md) has the [equivalent expression](../../not-yet-classified/part-01/adiabatic-evolution/adiabatic-error-eq.md)

$$
\|(I-P_0(1))\psi_T(1)\|=\sqrt{1-\|P_0(1)\psi_T(1)\|^2}.
$$

## Sources

- Source: `MathlibExt.QuantumInformation.AdiabaticEvolution`, definitions and theorems linked above.
- S. Jansen, M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with applications to quantum computation*, J. Math. Phys. 48 (2007), 102111, Sections I and II (not read; unverified). <https://doi.org/10.1063/1.2798382>
- For the interpolation attributed to E. Farhi, J. Goldstone, S. Gutmann and M. Sipser: J. Roland and N. J. Cerf, *Quantum search by local adiabatic evolution*, Phys. Rev. A 65 (2002), 042308, Section II (not read; unverified). <https://doi.org/10.1103/PhysRevA.65.042308>
