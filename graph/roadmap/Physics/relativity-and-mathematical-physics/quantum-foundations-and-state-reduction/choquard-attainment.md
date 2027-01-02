# Attainment of the Choquard infimum

For every real $N>0$ the infimum $e(N)$ of the Choquard energy $\mathcal E$
over $H^1(\mathbb R^3;\mathbb C)$ at squared $L^2$ norm $N$ satisfies

$$
-\infty<e(N)<0.
$$

There exists a symmetric decreasing minimizer: a function $u$ in this space
with $\|u\|_2^2=N$ and $\mathcal E(u)=e(N)$ having a nonnegative representative
non-increasing in the distance from the origin. The infimum here is over all
competitors, without a symmetry restriction.

## Depends on

- [Choquard energy at fixed mass](choquard-energy.md)
- [Radial functions](../../../Analysis/function-spaces/radial-sobolev-embedding/is-radial.md)

## Proof depends on

- [Hardy–Littlewood–Sobolev inequality for the Newton kernel](newton-kernel-hardy-littlewood-sobolev.md): control the interaction on densities in $L^{6/5}$.
- [Sobolev inequality on Euclidean space](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-inequality-rn.md): take $n=3$ and $p=2$.
- [Hölder's inequality](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): interpolate between $L^2$ and $L^6$ at exponent $12/5$.
- [Symmetric decreasing rearrangement](symmetric-decreasing-rearrangement.md): replace competitors by radial ones.
- [Layer-cake formula for powers](../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md): preserve the mass.
- [Riesz rearrangement inequality](riesz-rearrangement.md): rearrange the two densities against the Newton kernel.
- [Pólya–Szegő inequality](polya-szego-kinetic-energy.md): control the kinetic term.
- [Weak subsequences in Sobolev spaces](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): extract a weak limit in $H^1$.
- [Weak lower semicontinuity](../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/weak-lower-semicontinuity-of-convex-functions.md): control the mass and kinetic term in the limit.
- [Compactness of the radial Sobolev embedding](radial-sobolev-compactness.md): use strong convergence in $L^{12/5}$ for the interaction.
- [Mass scaling of the infimum](choquard-infimum-scaling.md): compare a nonzero limit of smaller mass with the prescribed mass.

## Expansion

Source check: verify the mass constraint and the normalization of the interaction in the attainment theorem.

## Sources

- E. H. Lieb, *Existence and uniqueness of the minimizing solution of Choquard's nonlinear equation*, Studies in Applied Mathematics 57 (1977), pp. 93–105 (not read; unverified).
- E. Lenzmann, *Uniqueness of ground states for pseudorelativistic Hartree equations*, Analysis & PDE 2 (2009), §3, Proposition 1 and Remark 2 (not read; unverified).
