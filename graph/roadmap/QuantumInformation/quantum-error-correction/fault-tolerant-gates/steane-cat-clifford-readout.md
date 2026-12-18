# Ideal cat-state readout of the Steane magic-state observable

Let $\rho$ be a density operator supported on the Steane code space. Let $X$ be the single-qubit bit flip, $T=\operatorname{diag}(1,e^{i\pi/4})$, and $\bar S$ the logical phase gate with matrix $\operatorname{diag}(1,i)$ in the logical computational basis. Prepare seven ancilla qubits in $(|0\rangle^{\otimes 7}+|1\rangle^{\otimes 7})/\sqrt{2}$. For each $j\in\{1,\ldots,7\}$, apply $T^\dagger X T$ to data qubit $j$ controlled by ancilla qubit $j$, with the operation applied on control value $1$. Measure every ancilla qubit in the $X$ eigenbasis and report the product $\eta\in\{+1,-1\}$ of the seven signs. With ideal operations, this is a projective measurement on the code space of $M=e^{i\pi/4}\bar X\bar S^\dagger$, where $\bar X$ is the logical bit flip. The unnormalized conditional data state for sign $\eta$ is $\Pi_\eta\rho\Pi_\eta$, where $\Pi_\eta=(I+\eta M)/2$ and $I$ is the identity on the code space.

## Depends on

- [Steane's seven-qubit code](../small-stabilizer-codes/steane-seven-qubit-code.md)
- [Transversal gate](transversal-gate.md)

## Proof depends on

- [Steane's code has transversal Clifford gates](steane-code-has-transversal-clifford-gates.md)

## Sources

- P. Aliferis, D. Gottesman and J. Preskill, Quantum accuracy threshold for concatenated distance-3 codes, Quantum Information and Computation 6 (2006), 97–165, arXiv:quant-ph/0504218v3, Sections 7.2.1, 7.3 and 8.1, Figure 13.
