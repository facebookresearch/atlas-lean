# Linear stability of the Kármán vortex street

Consider two infinite parallel rows of point vortices in the plane of an unbounded ideal incompressible liquid of constant density with conservative body force. Let $a,b,\kappa>0$. In the frame translating with the rows, the upper vortices of circulation $\kappa$ are at $(ma,b/2)$, and the lower ones of circulation $-\kappa$ at $((m+\delta)a,-b/2)$, $m\in\mathbb Z$. Take $\delta=0$ for aligned rows or $\delta=1/2$ for staggered rows. The frame velocity along the rows is $\kappa\coth(\pi b/a)/(2a)$ and $\kappa\tanh(\pi b/a)/(2a)$, respectively.

Linearise the mutual velocities in the planar displacements, summing symmetrically along each infinite row. For phase increment $0\le\phi\le2\pi$, take displacements proportional to $e^{im\phi+\lambda t}$ above and $e^{i(m+\delta)\phi+\lambda t}$ below, allowing separate complex vector amplitudes not both zero. Here $i^2=-1$, $t$ is time and $\lambda$ is the complex growth exponent. Instability here means a mode with $\operatorname{Re}\lambda>0$.

The aligned rows are unstable for every $b/a$: both symmetry classes (equal horizontal and opposite vertical displacements across rows, or the reverse) have growing modes at $\phi=\pi$. The staggered rows are unstable unless

$$
\cosh^2(\pi b/a)=2.
$$

At this spacing the staggered arrangement is stable in the normal-mode test for $0<\phi<2\pi$: the exponents have zero real part. The in-phase case $\phi=0$ or $2\pi$ is exceptional, with $\lambda=0$.

## Depends on

- [Velocity induced by a point vortex](point-vortex-velocity.md)

## Proof depends on

- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-pointwise-convergence.md) for the hyperbolic cosine series in the cross-row sums.
- [Linear instability of a single row of point vortices](instability-of-a-single-vortex-row.md) for the within-row linearised velocities.

## Remarks

The source's claims beyond the statement above. Lamb gives the numerical approximations $\pi b/a\approx0.8814$ and $b/a\approx0.281$ for the exceptional spacing (Art. 156, (33), p. 228).

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Ch. VII, Art. 146, pp. 203–204 (opening and (1)); Art. 156, (5)–(6), p. 225, (9)–(12) and the discussion before (14), pp. 225–226, (14)–(28), pp. 226–227, (29)–(37), p. 228, and conclusion on p. 229.
