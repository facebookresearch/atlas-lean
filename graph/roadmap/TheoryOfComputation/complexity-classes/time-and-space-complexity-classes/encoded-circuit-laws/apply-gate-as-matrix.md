# A well-formed gate acts by its register matrix

Let $g=(i,j,e)$ be a [well-formed gate](../qgate-well-formed.md) on $N$ qubits: $i<j<N$ and the $4\times4$ entry matrix $U$ satisfies $U^*U=I_4$. Write $G$ for its [matrix on the full register](gate-matrix.md). For every amplitude vector $\psi\in\mathbb C^{2^N}$, [applying the gate](apply-gate.md) gives $G\psi$. In coordinates, the output amplitude at $0\leq s<2^N$ is

$$
(G\psi)_s=\sum_{t=0}^{2^N-1}G_{s,t}\,\psi_t.
$$

No normalization of $\psi$ is required.

## Sources

- ATLAS, [`applyGate_eq_gateMatrix_mulVec`](https://github.com/facebookresearch/atlas-lean/blob/6532aeff3f049946ee185c0d77b8ee2cff19dcc3/CSLibExt/Computability/Complexity/QuantumGates/CircuitSemantics.lean#L367-L386) (the action for the encoded gate).
- R. de Wolf, [*Quantum Computing: Lecture Notes*](https://arxiv.org/pdf/1907.09415v6), §1.2.3, “Unitary evolution” (matrix action on amplitudes).
