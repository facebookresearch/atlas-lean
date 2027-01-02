# Geselowitz formula for the magnetic field outside a piecewise-homogeneous conductor

Outside a nested piecewise-homogeneous head, the magnetic field of the primary and volume currents equals the infinite-medium field of the primary current plus surface integrals of the electric potential over the interfaces, weighted by the conductivity jumps.

**Theorem (Geselowitz 1970).** Let $N$, the sets $B_1 \subset \dots \subset B_N$ with boundaries $S_1, \dots, S_N$, outward unit normal $n$ and surface measure $ds$, the compartments $\Omega_1, \dots, \Omega_N$ with conductivities $\sigma_1, \dots, \sigma_N > 0$, $\sigma_{N+1} = 0$, and the primary current $J^p$ be as in [Potential of a nested piecewise-homogeneous volume conductor](nested-piecewise-homogeneous-conductor-potential.md). Let $V$ be a potential of this conductor driven by $J^p$, with boundary value $V(r')$ at $r' \in S_j$, and write $\sigma(r') = \sigma_i$ for $r' \in \Omega_i$. Fix $\mu_0 > 0$. For $r \in \mathbb{R}^3 \setminus \overline{B_N}$, let

$$
B(r) = \frac{\mu_0}{4\pi}\int_{B_N} \bigl(J^p(r') - \sigma(r')\,\nabla V(r')\bigr) \times \frac{r - r'}{\|r - r'\|_2^3}\,dr'
$$

be the Biot–Savart field of the total current (the surfaces $S_j$ have volume zero), and

$$
B_\infty(r) = \frac{\mu_0}{4\pi}\int_{\mathbb{R}^3} J^p(r') \times \frac{r - r'}{\|r - r'\|_2^3}\,dr'
$$

the field of the primary current alone, as in an infinite homogeneous medium. Then for every $r \in \mathbb{R}^3 \setminus \overline{B_N}$,

$$
B(r) = B_\infty(r) - \frac{\mu_0}{4\pi}\sum_{j=1}^{N} (\sigma_j - \sigma_{j+1}) \int_{S_j} V(r')\,n(r') \times \frac{r - r'}{\|r - r'\|_2^3}\,ds(r').
$$

## Depends on

- [Potential of a nested piecewise-homogeneous volume conductor](nested-piecewise-homogeneous-conductor-potential.md)
- [Quasistatic Maxwell volume-conductor model for EEG and MEG](quasistatic-maxwell-volume-conductor-model.md): the Biot–Savart field of the total current $J^p - \sigma \nabla V$.
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Potential of a nested piecewise-homogeneous volume conductor](nested-piecewise-homogeneous-conductor-potential.md): continuity of $V$ across each inner surface pairs the boundary terms of neighbouring compartments.
- [Gradient of the free-space fundamental solution](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/gradient-of-the-free-space-kernel.md): $(r - r')/\|r - r'\|_2^3 = \nabla_{r'}\bigl(1/\|r - r'\|_2\bigr)$, so that $\nabla V(r') \times (r - r')/\|r - r'\|_2^3 = \nabla_{r'} \times \bigl(V(r')\,\nabla_{r'}(1/\|r - r'\|_2)\bigr)$.
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md): its item 1, $\int_M \nabla v = \oint_{\partial M} \hat n\,v$ for the full geometric product, whose bivector part in $\mathbb{R}^3$ gives $\int_{\Omega_i} \nabla \times F = \int_{\partial \Omega_i} n \times F$ on each compartment.

## Remarks

The source's claims beyond the statement above. Mosher, Leahy and Lewis state the formula for any number of homogeneous regions separated by surfaces, not only nested ones, obtained from the Biot–Savart law by vector identities (Section II, equations (1)–(4)), and they note that computing $B$ needs the potential on all surfaces first, from the electric boundary integral equation (Section III-A).

## Related topics

- [Geselowitz boundary integral equation for the EEG potential](geselowitz-electric-boundary-integral-equation.md)
- [Magnetic silence of radial and center dipoles in a spherical head](radial-dipole-magnetic-silence-in-sphere.md)
- [Sarvas closed-form MEG formula for a spherically symmetric head](sarvas-spherical-head-meg-formula.md)

## Sources

- J. C. Mosher, R. M. Leahy and P. S. Lewis, "EEG and MEG: forward solutions for inverse methods", *IEEE Transactions on Biomedical Engineering* 46(3) (1999), 245–259, [doi:10.1109/10.748978](https://doi.org/10.1109/10.748978): Section II, equations (1)–(4), p. 246, which credit the surface form (3) to Geselowitz (1970); authors' laboratory copy: [neuroimage.usc.edu](https://neuroimage.usc.edu/paperspdf/IEEEBME99.pdf).
- D. B. Geselowitz, "On the magnetic field generated outside an inhomogeneous volume conductor by internal current sources", *IEEE Transactions on Magnetics* 6(2) (1970), 346–347, [doi:10.1109/TMAG.1970.1066765](https://doi.org/10.1109/TMAG.1970.1066765) (not read; unverified).
- J. Sarvas, "Basic mathematical and electromagnetic concepts of the biomagnetic inverse problem", *Physics in Medicine and Biology* 32(1) (1987), 11–22, Equations (7)–(10), [doi:10.1088/0031-9155/32/1/004](https://doi.org/10.1088/0031-9155/32/1/004) (not read; unverified).
