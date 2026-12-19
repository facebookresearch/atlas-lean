# A distinguished head state during phase readout

In the phase-estimation machine with interleaved input, one can insert a reversible sweep after the controlled powers and before the inverse Fourier transform. The sweep visits the first output qubit in a distinguished head state $q_?$ for one step and returns the head to the start without altering the output qubits. On sufficiently long tapes the augmented readout is proper. No proper behavior on truncated inputs is assumed.

## Depends on

- [Interleaved binary phase for a spin chain](interleaved-binary-input.md)
- [Reading a binary integer by a phase-estimation machine](phase-estimation-input-machine.md)
- [Proper behavior on quantum machine inputs](proper-quantum-machine-computations.md)
- [Tape state after the controlled phase powers](controlled-phase-output-on-tape.md)

## Proof depends on

- [Normal form for a quantum Turing machine](normal-form-quantum-machines.md)
- [Unidirectional quantum Turing machines](unidirectional-quantum-machines.md)

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §V, Lemma 16 and Remark 17, pp. 14–16.
