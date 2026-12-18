# The BQP initial state has unit norm

For every bitstring $x=(x_0,\ldots,x_{n-1})$ and every number $a\geq 0$ of ancilla qubits, let $\psi\in\mathbb C^{2^{n+a}}$ be the [initial state](../bqp-init-state.md). It is the [tensor product](../tensor-prod.md) of the [basis state of $x$](../basis-state.md) on the low-order $n$ bits and the [all-zero state](../zero-state.md) on the high-order $a$ bits. Its amplitude is $1$ at $s=\sum_{k<n}x_k2^k$ and $0$ elsewhere. Its [squared norm](../sq-norm.md) is

$$
\sum_{s=0}^{2^{n+a}-1}|\psi_s|^2=1.
$$

The statement includes the empty input and zero ancillas.

## Sources

- ATLAS, [`sqNorm_bqpInitState`](https://github.com/facebookresearch/atlas-lean/blob/6532aeff3f049946ee185c0d77b8ee2cff19dcc3/CSLibExt/Computability/Complexity/QuantumGates/CircuitSemantics.lean#L664-L668) (the encoded initial state).
- R. de Wolf, [*Quantum Computing: Lecture Notes*](https://arxiv.org/pdf/1907.09415v6), §1.3, “Qubits and quantum memory” (basis vectors), and §2.1.2, “Quantum circuits” (classical input and zero workspace).
