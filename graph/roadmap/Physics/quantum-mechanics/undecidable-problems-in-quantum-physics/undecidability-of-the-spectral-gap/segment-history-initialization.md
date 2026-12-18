# Initializing a machine history inside a marked segment

Take the variable-length marker Hamiltonian on one track and the local history encoding of phase readout followed by a fixed universal machine on another. Enable the computing terms on the nonmarker interiors. There are local initialization terms for which the combined operator preserves every signature sector.

On a legal segment with $w$ interior cells the computational ground state before adding failure penalties is the history of the initialized machine on that tape. In clock coordinates it is the normalized sum of $|t\rangle\otimes\psi_t$ over the encoded times $0\le t\le T$, where $\psi_t$ is the computation at time $t$ and $T$ the last clock index. The sector without markers has nonnegative energy.

## Depends on

- [Marker Hamiltonian with a prescribed path evolution](variable-length-marker-hamiltonian.md)
- [Marker signatures and bounded tape segments](marker-signature-sectors.md)
- [Local history Hamiltonian between two fixed markers](bracketed-quantum-machine-history.md)
- [History state of a finite computation](clocked-computation-history.md)
- [Reading a binary integer by a phase-estimation machine](phase-estimation-input-machine.md)
- [A distinguished head state during phase readout](phase-readout-probe-sweep.md)
- [Interleaved binary phase for a spin chain](interleaved-binary-input.md)
- [Ground Energy](ground-energy.md)

## Proof depends on

- [Ground space of unitary propagation on a clock path](propagation-ground-space.md)
- [Gottesman–Irani clock with a reversible counter](six-track-history-clock.md)

## Expansion

Specify the marker-controlled transitions and initialization checks on the separate tracks. Identify the clock path on one legal interval and exclude improperly initialized components from its ground space. Treat the sector without boundaries separately.

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §VI, Lemma 18(1)–(4), p. 16.
- T. S. Cubitt, D. Perez-Garcia and M. M. Wolf, [*Undecidability of the spectral gap*](https://arxiv.org/pdf/1502.04573v5), Forum of Mathematics, Pi 10 (2022), e14; read in arXiv:1502.04573v5, whose numbering and pages are used: Theorem 32(iii), p. 74.
