# Concatenated bosonic cat and outer thin rotated surface-code architecture

In Chamberland et al.'s architecture, logical gates run in a thin rotated surface code ($d_x = 3$, variable $d_z$) concatenated over stabilized cat qubits, correcting single bit-flip errors that a repetition-cat code alone cannot suppress to algorithm-scale logical failure rates.

**(Chamberland et al. 2022, Section IV B, p. 010329-20, Eqs. (40)–(41).)** Because a repetition code alone cannot correct a single physical bit-flip error, its residual logical $X$-error floor limits large-scale algorithms unless the cat amplitude is pushed very high. Concatenating stabilized cat qubits with an outer thin rotated CSS surface code of bit-flip distance $d_x = 3$ and variable phase-flip distance $d_z$ suppresses single bit-flip faults to second order while keeping qubit overhead modest. Under their circuit-level cat-qubit noise model with $d_z$ noisy rounds of stabilizer measurement followed by one final ideal (noiseless) syndrome-measurement round (Section IV B, p. 010329-20), Chamberland et al. obtain numerical logical $Z$- and $X$-failure-rate polynomials as functions of $d_z$ (Eqs. (40)–(41)). At $\kappa_1 / \kappa_2 = 10^{-5}$ and $d_z = 31$, the logical $X$-error rate is approximately $1.3 \times 10^{-9}$ for $|\alpha|^2 = 6$ and $4.2 \times 10^{-13}$ for $|\alpha|^2 = 8$, showing that algorithm-scale targets require $|\alpha|^2 \ge 8$ at $d_x = 3$ or an increased $d_x > 3$.

## Depends on

- [Planar surface code](../topological-codes/planar-surface-code.md)
- [Planar surface code parameters](../topological-codes/planar-surface-code-parameters.md)
- [Logical error rate and bit-flip floor of the repetition-cat code](logical-error-rate-and-bit-flip-floor-of-repetition-cat-code.md)
- [Bosonic cat codes and photon-number parity](../bosonic-codes/bosonic-cat-codes-and-photon-number-parity.md)

## Proof depends on

- [Planar surface code parameters](../topological-codes/planar-surface-code-parameters.md)
- [Logical error rate and bit-flip floor of the repetition-cat code](logical-error-rate-and-bit-flip-floor-of-repetition-cat-code.md)

## Sources

- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329 (`arXiv:2012.04108`), Section IV B, p. 010329-20, Eqs. (40)–(41). [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329), [https://arxiv.org/abs/2012.04108](https://arxiv.org/abs/2012.04108)
