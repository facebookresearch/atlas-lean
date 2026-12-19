# Geselowitz boundary integral equation for the EEG potential

On every interface of a nested piecewise-homogeneous head, the electric potential satisfies an integral equation whose only data is the infinite-medium potential of the primary current, with the double-layer kernel weighted by the conductivity jumps.

**Theorem (Geselowitz 1967).** Let $N$, the surfaces $S_1, \dots, S_N$ with outward unit normal $n$ and surface measure $ds$, the conductivities $\sigma_1, \dots, \sigma_N > 0$ and $\sigma_{N+1} = 0$, and the primary current $J^p$ be as in [Potential of a nested piecewise-homogeneous volume conductor](nested-piecewise-homogeneous-conductor-potential.md), so that $\sigma_k$ and $\sigma_{k+1}$ are the conductivities inside and outside $S_k$. Let $V$ be a potential of this conductor driven by $J^p$, with boundary value $V(r)$ at $r \in S_j$. Fix $\sigma_0 > 0$, and let $V_\infty$ be the potential that $J^p$ generates in an infinite homogeneous medium of conductivity $\sigma_0$:

$$
\sigma_0\,V_\infty(r) = \frac{1}{4\pi}\int_{\mathbb{R}^3} J^p(r') \cdot \frac{r - r'}{\|r - r'\|_2^3}\,dr' \qquad (r \in \mathbb{R}^3),
$$

an absolutely convergent integral whose value does not depend on $\sigma_0$. Then for every $k \in \{1, \dots, N\}$ and every $r \in S_k$,

$$
\frac{\sigma_k + \sigma_{k+1}}{2}\,V(r) = \sigma_0\,V_\infty(r) - \frac{1}{4\pi}\sum_{j=1}^{N} (\sigma_j - \sigma_{j+1}) \int_{S_j} V(r')\,\frac{(r - r') \cdot n(r')}{\|r - r'\|_2^3}\,ds(r'),
$$

where the integral over $S_k$ is taken at the point $r$ of $S_k$ itself.

## Depends on

- [Potential of a nested piecewise-homogeneous volume conductor](nested-piecewise-homogeneous-conductor-potential.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Representation of a piecewise-harmonic function by its jumps across nested surfaces](piecewise-harmonic-representation-by-interface-jumps.md): applied to $u = \sigma V - \sigma_0 V_\infty$ in the head and $u = -\sigma_0 V_\infty$ outside it, whose jumps are $[u]_j = (\sigma_j - \sigma_{j+1})\,V$ and $[\partial_n u]_j = 0$.
- [Potential of a nested piecewise-homogeneous volume conductor](nested-piecewise-homogeneous-conductor-potential.md): the interface conditions give these jumps.
- [Poisson equation for a compactly supported volume source](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/newtonian-potentials-of-volume-sources/poisson-equation-for-a-compactly-supported-volume-source.md): $\Delta(\sigma_0 V_\infty) = \nabla \cdot J^p$ on $\mathbb{R}^3$.
- [Gradient of the free-space fundamental solution](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/gradient-of-the-free-space-kernel.md): writing $\sigma_0 V_\infty = -\int G(\cdot - r')\,\nabla \cdot J^p(r')\,dr'$ in the form above, and its decay at infinity.

## Remarks

The source's claims beyond the statement above. Mosher, Leahy and Lewis state the equation for any number of homogeneous regions separated by smooth surfaces, not only nested ones (Section II, equations (5)–(6)), and pair it with the magnetic formula as the general boundary integral equations of EEG and MEG (p. 247). Kybic et al. state that the system determines $V$ on the surfaces up to an additive constant (Section III-E, citing Nédélec).

## Related topics

- [Geselowitz formula for the magnetic field outside a piecewise-homogeneous conductor](geselowitz-magnetic-field-formula.md)
- [Equivalent current dipole and infinite-homogeneous-medium fields](current-dipole-forward-potential-and-infinite-field.md): the infinite-medium potential of a point dipole.

## Sources

- J. C. Mosher, R. M. Leahy and P. S. Lewis, "EEG and MEG: forward solutions for inverse methods", *IEEE Transactions on Biomedical Engineering* 46(3) (1999), 245–259, [doi:10.1109/10.748978](https://doi.org/10.1109/10.748978): Section II, equations (5)–(6), pp. 246–247; authors' laboratory copy: [neuroimage.usc.edu](https://neuroimage.usc.edu/paperspdf/IEEEBME99.pdf).
- J. Kybic, M. Clerc, T. Abboud, O. Faugeras, R. Keriven and T. Papadopoulo, "A common formalism for the integral formulations of the forward EEG problem", *IEEE Transactions on Medical Imaging* 24(1) (2005), 12–28, [doi:10.1109/TMI.2004.837363](https://doi.org/10.1109/TMI.2004.837363): Sections III-B and III-C, equation (13) (the infinite-medium potential, there written $v_d$), and Section III-E, equation (16), which it identifies as the classical formulation introduced by Geselowitz (Section I-F); first author's copy: [cmp.felk.cvut.cz](https://cmp.felk.cvut.cz/ftp/articles/kybic/Kybic-ieeeTMI2005.pdf).
- A. Gramfort, T. Papadopoulo, E. Olivi and M. Clerc, "OpenMEEG: opensource software for quasistatic bioelectromagnetics", *BioMedical Engineering OnLine* 9 (2010), article 45, [doi:10.1186/1475-925X-9-45](https://doi.org/10.1186/1475-925X-9-45): Appendix, "The double-layer BEM", equation (7), credited there to Geselowitz.
- D. B. Geselowitz, "On bioelectric potentials in an inhomogeneous volume conductor", *Biophysical Journal* 7(1) (1967), 1–11, [doi:10.1016/S0006-3495(67)86571-8](https://doi.org/10.1016/S0006-3495(67)86571-8) (not read; unverified).
- J. Sarvas, "Basic mathematical and electromagnetic concepts of the biomagnetic inverse problem", *Physics in Medicine and Biology* 32(1) (1987), 11–22, Equations (7)–(10), [doi:10.1088/0031-9155/32/1/004](https://doi.org/10.1088/0031-9155/32/1/004) (not read; unverified).
