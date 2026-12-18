# Fault-free two-round Steane magic-state preparation

Start with any density operator supported on the Steane code space. In each of two rounds, prepare a fresh seven-qubit ancilla in $(|0\rangle^{\otimes 7}+|1\rangle^{\otimes 7})/\sqrt{2}$. For each $j\in\{1,\ldots,7\}$, apply $T^\dagger X T$ to data qubit $j$ conditional on ancilla qubit $j$ being $1$, where $X$ is the single-qubit bit flip and $T=\operatorname{diag}(1,e^{i\pi/4})$. Measure the seven ancilla qubits in the $X$ eigenbasis and record the product of their signs as the round's readout. Then measure the six commuting Steane stabilizer generators projectively and record their signs. Reject unless the two readouts agree and all six stabilizer signs in each round are $+1$. On acceptance, apply $\bar Z=\operatorname{diag}(1,-1)$ in the ordered logical basis $(|\bar 0\rangle,|\bar 1\rangle)$ if the common readout is $-1$, and do nothing if it is $+1$. With all operations ideal, the procedure accepts with probability one and outputs the encoded magic state with unit vector $(|\bar 0\rangle+e^{i\pi/4}|\bar 1\rangle)/\sqrt{2}$.

## Depends on

- [Steane's seven-qubit code](../small-stabilizer-codes/steane-seven-qubit-code.md)
- [Error syndrome of a stabilizer code](../stabilizer-formalism/error-syndrome.md)
- [Magic states](magic-state.md)

## Proof depends on

- [Ideal cat-state readout of the Steane magic-state observable](steane-cat-clifford-readout.md)

## Sources

- P. Aliferis, D. Gottesman and J. Preskill, Quantum accuracy threshold for concatenated distance-3 codes, Quantum Information and Computation 6 (2006), 97–165, arXiv:quant-ph/0504218v3, Section 7.3 and Section 8.1, Figure 13.
- D. Gottesman, An introduction to quantum error correction and fault-tolerant quantum computation, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557v1, Section 4.6.
