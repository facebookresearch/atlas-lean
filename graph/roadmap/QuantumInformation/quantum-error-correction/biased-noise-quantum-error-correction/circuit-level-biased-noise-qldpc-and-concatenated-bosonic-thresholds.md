# Circuit-level biased-noise qLDPC and concatenated bosonic thresholds

This frontier node collects open directions for extending biased-noise code-capacity results to circuit-level fault tolerance: circuit-level noise and single-shot decoding for bias-tailored lifted-product qLDPC codes, and alternative outer surface or compass codes for concatenated cat qubits.

**(Open Directions, Roffe et al. 2023, Section 6; Chamberland et al. 2022, Section IX.)** Roffe et al. (2023, Section 6) note that their BP+OSD simulations assume ideal syndrome extraction and pose extending bias-tailored lifted-product qLDPC codes to circuit-level noise models—including repeated measurement schedules and single-shot qLDPC constructions—as natural follow-up work. In the concatenated cat-qubit architecture, Chamberland et al. (2022, Section IX) observe that the thin rotated surface code accounts for over $90\%$ of the total resource overhead and highlight alternative outer codes—specifically $XZZX$-type surface codes and compass codes—as directions for reducing memory and routing overhead beyond their thin rotated surface-code design (while Section V treats lattice surgery within the thin rotated surface-code architecture).

## Expansion

This is an umbrella frontier node. A complete expansion adds self-contained pages for:

- **Circuit-level noise and biased BP+OSD decoding for bias-tailored lifted-product qLDPC codes:** Extending the ideal-syndrome simulations of Roffe et al. (2023, Section 5) to noisy stabilizer-extraction circuits and time-repeated syndrome decoding (Roffe et al. 2023, Section 6).
- **Single-shot bias-tailored quantum LDPC codes:** Exploiting redundant stabilizer checks for single-shot fault tolerance under biased measurement and data noise (Roffe et al. 2023, Section 6).
- **Alternative biased-noise outer codes concatenated with cat qubits:** Evaluating circuit-level thresholds and space-time overheads when replacing the thin rotated surface code of Chamberland et al. (2022, Section IV B) with $XZZX$ or compass outer codes (Chamberland et al. 2022, Section IX).

## Depends on

- [Concatenated bosonic cat and outer thin rotated surface-code architecture](concatenated-cat-and-outer-surface-code-architecture.md)
- [Pure-dephasing syndrome decoupling in bias-tailored qLDPC codes](pure-dephasing-distance-enhancement-in-bias-tailored-qldpc-codes.md)
- [Constant-overhead fault-tolerant quantum computation](../decoding-and-thresholds-for-surface-and-ldpc-codes/constant-overhead-fault-tolerant-quantum-computation.md)

## Proof depends on

- [Concatenated bosonic cat and outer thin rotated surface-code architecture](concatenated-cat-and-outer-surface-code-architecture.md)
- [Pure-dephasing syndrome decoupling in bias-tailored qLDPC codes](pure-dephasing-distance-enhancement-in-bias-tailored-qldpc-codes.md)
- [Constant-overhead fault-tolerant quantum computation](../decoding-and-thresholds-for-surface-and-ldpc-codes/constant-overhead-fault-tolerant-quantum-computation.md)

## Sources

- J. Roffe, L. Z. Cohen, A. O. Quintavalle, D. Chandra and E. T. Campbell, *Bias-tailored quantum LDPC codes*, Quantum 7 (2023), 1005 (`arXiv:2202.01702v3`), Sections 5–6. [https://doi.org/10.22331/q-2023-05-15-1005](https://doi.org/10.22331/q-2023-05-15-1005), [https://arxiv.org/abs/2202.01702v3](https://arxiv.org/abs/2202.01702v3)
- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329 (`arXiv:2012.04108`), Section V and Section IX. [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329), [https://arxiv.org/abs/2012.04108](https://arxiv.org/abs/2012.04108)
