# A well-formed circuit preserves the squared norm

Fix $N\geq 0$. Let $L$ be a finite list of [encoded gates](../qgate.md), each [well-formed](../qgate-well-formed.md) on these $N$ qubits: its positions satisfy $i<j<N$ and its entry matrix $U$ satisfies $U^*U=I_4$. For every $\psi\in\mathbb C^{2^N}$, let $\phi$ be the result of [applying $L$](../apply-circuit.md) to $\psi$, first gate first. Then $\phi$ and $\psi$ have the same [squared norm](../sq-norm.md):

$$
\sum_{s=0}^{2^N-1}|\phi_s|^2=\sum_{s=0}^{2^N-1}|\psi_s|^2.
$$

This includes vectors of any norm and the empty list, which acts as the identity. When $N<2$, no gate meets the position bounds, so only the empty list qualifies.

## Sources

- ATLAS, [`sqNorm_applyCircuit`](https://github.com/facebookresearch/atlas-lean/blob/6532aeff3f049946ee185c0d77b8ee2cff19dcc3/CSLibExt/Computability/Complexity/QuantumGates/CircuitSemantics.lean#L556-L569) (the encoded gate list).
- R. de Wolf, [*Quantum Computing: Lecture Notes*](https://arxiv.org/pdf/1907.09415v6), §§1.2.3 and 2.1.2 (norm preservation and sequential composition of gates).
