# Circuit-level biased-noise qLDPC and concatenated bosonic thresholds

This node collects the target of establishing circuit-level fault-tolerance thresholds and resource-overhead scaling for bias-tailored lifted-product quantum LDPC codes and concatenated bosonic cat architectures under biased circuit-level noise.

**(Open Directions, Roffe et al. 2023, Section 6; Chamberland et al. 2022, Section V.)** Roffe et al. (2023, Section 6) propose the bias-tailored lifted-product construction as a versatile framework for constructing high-threshold, low-overhead biased-noise qLDPC codes and highlight circuit-level noise analysis and fault-tolerant logical operations as open work; Chamberland et al. (2022, Section V) likewise identify outer codes beyond the thin rotated surface code—such as $XZZX$, tailored surface, and qLDPC codes concatenated with stabilized cat qubits—as future directions for reducing fault-tolerance overhead.

## Expansion

This is an umbrella frontier node. A complete expansion adds self-contained pages for:

- **Bias-preserving syndrome-extraction schedules for non-CSS Clifford-deformed qLDPC codes:** Construction of bounded-depth CNOT/CZ schedules on bias-tailored lifted-product codes that avoid converting ancilla $Z$-errors into data $X$-errors and bound hook-error distance degradation.
- **Biased BP+OSD and single-shot decoding under circuit-level noise:** Sub-threshold logical error behavior and numerical/analytical bounds for belief propagation with ordered-statistics decoding initialized with biased log-likelihood ratios under measurement and gate faults (extending the code-capacity numerical study in Roffe et al. 2023, Section 5).
- **Fault-tolerant logical gate teleportation and lattice surgery in bias-tailored LDPC blocks:** Space-time overhead analysis for universal logical gates on concatenated cat-LDPC and bias-tailored qLDPC architectures (Chamberland et al. 2022, Section V).

## Depends on

- [Concatenated bosonic cat and outer thin rotated surface-code architecture](concatenated-cat-and-outer-surface-code-architecture.md)
- [Pure-dephasing syndrome decoupling and distance lower bound in bias-tailored qLDPC codes](pure-dephasing-distance-enhancement-in-bias-tailored-qldpc-codes.md)
- [Constant-overhead fault-tolerant quantum computation](../decoding-and-thresholds-for-surface-and-ldpc-codes/constant-overhead-fault-tolerant-quantum-computation.md)

## Proof depends on

- [Concatenated bosonic cat and outer thin rotated surface-code architecture](concatenated-cat-and-outer-surface-code-architecture.md)
- [Pure-dephasing syndrome decoupling and distance lower bound in bias-tailored qLDPC codes](pure-dephasing-distance-enhancement-in-bias-tailored-qldpc-codes.md)
- [Constant-overhead fault-tolerant quantum computation](../decoding-and-thresholds-for-surface-and-ldpc-codes/constant-overhead-fault-tolerant-quantum-computation.md)

## Sources

- J. Roffe, L. Z. Cohen, A. O. Quintavalle, D. Chandra and E. T. Campbell, *Bias-tailored quantum LDPC codes*, Quantum 7 (2023), 1005 (`arXiv:2202.01702`), Sections 5–6. [https://doi.org/10.22331/q-2023-05-15-1005](https://doi.org/10.22331/q-2023-05-15-1005)
- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Section V. [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
