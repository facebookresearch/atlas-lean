# TKNN quantized Hall conductance of a two-dimensional band insulator

At zero temperature, the Kubo linear-response Hall conductivity of a two-dimensional non-interacting band insulator with Fermi energy in a spectral gap is quantized in units of $e^2/h$ as the sum of the first Chern numbers of all occupied Bloch bands.

**Theorem (Thouless–Kohmoto–Nightingale–den Nijs).** Consider a non-interacting two-dimensional periodic lattice Hamiltonian whose Bloch Hamiltonian $H(\mathbf{k}) \in C^\infty(\mathbb{T}^2; \mathrm{Herm}(\mathbb{C}^N))$ has a spectral gap containing the Fermi energy $E_F$, separating a finite set of occupied bands $O$ (below $E_F$) from unoccupied bands (above $E_F$). With carrier charge $-e$ ($e > 0$) and Planck's constant $h = 2\pi\hbar > 0$, the zero-temperature DC Hall conductivity (in the linear-response convention $j_x = \sigma_{xy} E_y$) given by the Kubo formula equals

$$
\sigma_{xy} = -\frac{e^2}{h}\sum_{\alpha \in O} C_\alpha = -\frac{e^2}{2\pi h}\int_{\mathbb{T}^2} \sum_{\alpha \in O} \Omega_\alpha(\mathbf{k})\,d^2 k \in \frac{e^2}{h}\mathbb{Z},
$$

where $C_\alpha \in \mathbb{Z}$ is the first Chern number of band $\alpha$ for isolated simple occupied bands. More generally, when occupied bands touch internally while staying gapped from unoccupied bands, $\sum_{\alpha\in O} C_\alpha$ is replaced by the total occupied-bundle Chern number (matching the convention $\mathcal{A} = i\langle u|\nabla u\rangle$)

$$
C_O = \frac{i}{2\pi}\int_{\mathbb{T}^2}\operatorname{tr}\!\big(P_O[\partial_{k_x}P_O, \partial_{k_y}P_O]\big)\,d^2 k \in \mathbb{Z}.
$$

## Context

Umbrella frontier result linking topological band invariants to quantized macroscopic transport (integer quantum Hall and quantum anomalous Hall effects).

## Depends on

- [Berry connection, Berry curvature and first Chern number of a two-dimensional Bloch band](berry-connection-curvature-and-band-chern-number.md)

## Proof depends on

- [Berry connection, Berry curvature and first Chern number of a two-dimensional Bloch band](berry-connection-curvature-and-band-chern-number.md)
- [Vanishing current of a filled band and semiclassical hole equivalence](../semiclassical-electron-transport/filled-band-vanishing-current-and-hole-dynamics.md)

## Expansion

This umbrella node should be split into three prerequisite pages: (1) definition of the velocity operators $v_j(\mathbf{k}) = \hbar^{-1}\partial_{k_j}H(\mathbf{k})$ and the zero-temperature Kubo linear-response conductivity formula for a gapped periodic fermion system; (2) the off-diagonal Hellmann–Feynman identity relating matrix elements of $\partial_{k_j} H$ to energy differences times eigenvector overlaps, converting the Kubo double sum into the projector commutator trace; and (3) proof of integrality of the Chern number of a smooth rank-$r$ Hermitian projection bundle $P_O : \mathbb{T}^2 \to \mathrm{Proj}_r(\mathbb{C}^N)$ covering degenerate occupied subbands.

## Sources

- D. J. Thouless, M. Kohmoto, M. P. Nightingale and M. den Nijs, "Quantized Hall Conductance in a Two-Dimensional Periodic Potential", *Physical Review Letters* 49, 405–408 (1982), [doi.org](https://doi.org/10.1103/PhysRevLett.49.405).
- M. Kohmoto, "Topological invariant and the quantization of the Hall conductance", *Annals of Physics* 160, 343–354 (1985), [doi.org](https://doi.org/10.1016/0003-4916(85)90148-4).
- B. A. Bernevig and T. L. Hughes, *Topological Insulators and Topological Superconductors* (Princeton University Press, 2013), Chapter 3, [doi.org](https://doi.org/10.1515/9781400846733).
