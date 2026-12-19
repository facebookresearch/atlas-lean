# Reading a binary integer by a phase-estimation machine

There is a family of well-formed unidirectional quantum Turing machines $P_n$ in normal form, indexed by $n\in\mathbb N$. Their alphabets and internal state sets are common to the family. The transition amplitudes may depend on $n$.

Let $m$ be the bit length of $n$ in ordinary binary notation, with $0$ written as one digit. Given $L\ge m$ in unary, $P_n$ behaves properly and halts deterministically in $O(\operatorname{poly}(L)2^L)$ steps using $L+3$ tape cells. Its output is the binary expansion of $n$ padded on the left with zeros to length $L$.

## Depends on

- [Well-formed quantum Turing machines](well-formed-quantum-machines.md)
- [Normal form for a quantum Turing machine](normal-form-quantum-machines.md)
- [Unidirectional quantum Turing machines](unidirectional-quantum-machines.md)
- [Proper behavior on quantum machine inputs](proper-quantum-machine-computations.md)

## Proof depends on

- [Quantum phase estimation](../../../../ComputerScience/quantum-algorithms/quantum-phase-estimation.md)

## Expansion

Separate the controlled powers of the phase gate, the search for the last significant bit and the exact inverse Fourier transform. Track head positions and the common finite control through the resets. The readout on sufficient tape is distinct from the test for a truncated computation.

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §V.A, Theorem 14, p. 13.
- T. S. Cubitt, D. Perez-Garcia and M. M. Wolf, [*Undecidability of the spectral gap*](https://arxiv.org/pdf/1502.04573v5), Forum of Mathematics, Pi 10 (2022), e14; read in arXiv:1502.04573v5, whose numbering and pages are used: Theorem 10(i)–(ii), p. 25.
