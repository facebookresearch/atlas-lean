# Finite and accumulating frequency sets in the inverse Helmholtz source problem

Let $S\subseteq(0,\infty)$ be a set of wavenumbers. Use a single
smooth compactly supported source $f\in C_c^\infty(\mathbb R^3;\mathbb C)$
independent of the wavenumber. For each $k>0$ take the
[outgoing potential](outgoing-helmholtz-volume-potential.md) $u_k=G_k*f$
with $(\Delta+k^2)u_k=-f$. On the unit sphere
$\mathbb S^2=\{\theta\in\mathbb R^3:|\theta|=1\}$, define the
all-direction far-field map by

$$
(\mathcal A_S f)(k,\theta)=
\lim_{r\to\infty}r e^{-ikr}u_k(r\theta)
=\frac{1}{4\pi}\widehat f(k\theta)
\qquad (k\in S,\ \theta\in\mathbb S^2).
$$

The [far-field formula](uniform-helmholtz-far-field.md) uses
$\widehat f(\xi)=\int_{\mathbb R^3}e^{-iy\cdot\xi}f(y)\,dy$ and the
limit is uniform in $\theta$ for each fixed $k$. The map $\mathcal A_S$
is complex linear.

1. If $S$ contains a sequence of distinct wavenumbers tending to a
   finite limit, then $\mathcal A_S$ is injective. The accumulation
   point may be zero and need not belong to $S$.
2. For every nonempty finite $S$ and every prescribed open ball
   $B\subseteq\mathbb R^3$ of positive radius, the kernel of
   $\mathcal A_S$ contains an infinite linearly independent family
   of sources supported in $B$. Such sources can be chosen of the
   form $P_S\psi$ for the [product of Helmholtz operators](helmholtz-fourier-multiplier.md)
   and smooth test functions $\psi$ supported in $B$.

For $S=\varnothing$ the data are empty for every source.
No stability or uniqueness claim for arbitrary discrete unbounded frequency sets is made.

## Depends on

- [Outgoing Helmholtz potential of a smooth compactly supported source](outgoing-helmholtz-volume-potential.md)
- [Uniform far field of a compactly supported Helmholtz source](uniform-helmholtz-far-field.md)
- [Fourier multiplier of the Helmholtz operator on test functions](helmholtz-fourier-multiplier.md) for $P_S$
- [Open ball](../../../Topology/metric-spaces/metric-open-ball.md)
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Continuity and compact support give integrability](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-of-compactly-supported-continuous/continuity-and-compact-support-give-integrabilit.md)
- [Entire Fourier restriction to a line](entire-fourier-restriction-to-a-line.md)
- [Identity theorem for a sequence of zeros](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-a-sequence-of-zeros.md)
- [Fourier inversion formula](../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md) with frequency rescaled by $2\pi$
- [A smooth compactly supported cutoff](../../../Analysis/calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md)

## Expansion

Check that the identity theorem applies on every Fourier line even
when the wavenumbers tend to zero. For the finite case, check that
the product of Helmholtz operators leaves nonzero sources in arbitrarily
small disjoint balls and that their far-field coefficients vanish in
every direction at each measured wavenumber.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=297), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §9.1.5, (9.1.18)–(9.1.23), printed pp. 286–287, for the setting: the Helmholtz equation with Sommerfeld radiation conditions and its oscillatory free-space Green's functions, under sign conventions that differ from the ones fixed here. The main result is derived here.
