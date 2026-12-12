# Concatenated bosonic cat and outer thin rotated surface-code architecture

In the architecture of Chamberland et al., logical gates of quantum algorithms are performed in a thin rotated surface code with $d_x = 3$ and varying $d_z$ on stabilized cat qubits, because the repetition code alone cannot correct a single bit-flip error, so its logical $X$-failure rates would be too high for most algorithms of interest.

In the architecture of Chamberland et al., logical gates of quantum algorithms are performed in a thin rotated surface code with $d_x = 3$ and varying $d_z$ on stabilized cat qubits, because the repetition code alone cannot correct a single bit-flip error, so its logical $X$-failure rates would be too high for most algorithms of interest. They give the logical $Z$- and $X$-failure-rate polynomials of this code for $d_x = 3$ and arbitrary $d_z$, with $d_z$ rounds of stabilizer measurement, found numerically under their circuit-level noise model (Chamberland et al. 2022, Section IV B, Eqs. (40)–(41)). For example, with $|\alpha|^2 = 6$, $\kappa_1 / \kappa_2 = 10^{-5}$ and $d_z = 31$ the logical $X$-error rate is approximately $1.3 \times 10^{-9}$, and with $|\alpha|^2 = 8$ it is $4.2 \times 10^{-13}$; the algorithms they consider require $|\alpha|^2 \ge 8$ or $d_x > 3$.

## Depends on

- [Rectangular unrotated $XZZX$ surface code aspect ratio at finite bias](rectangular-xzzx-surface-code-aspect-ratio-at-finite-bias.md)
- [Aliferis–Preskill asymmetric concatenated threshold under biased noise](aliferis-preskill-biased-noise-concatenated-threshold.md)
- [Bosonic cat codes and photon-number parity](../bosonic-codes/bosonic-cat-codes-and-photon-number-parity.md)

## Proof depends on

- [Rectangular unrotated $XZZX$ surface code aspect ratio at finite bias](rectangular-xzzx-surface-code-aspect-ratio-at-finite-bias.md)
- [Aliferis–Preskill asymmetric concatenated threshold under biased noise](aliferis-preskill-biased-noise-concatenated-threshold.md)

## Sources

- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Section IV B, Eqs. (40)–(41). [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
