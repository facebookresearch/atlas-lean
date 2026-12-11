# Applying concatenated gate lists

Fix $N\geq 0$. For a finite list $L$ of [encoded gates](../qgate.md) and any $\psi\in\mathbb C^{2^N}$, let $C_L(\psi)$ denote the result of [applying $L$](../apply-circuit.md) in list order. If $L_1\mathbin{+\!+}L_2$ is the list obtained by appending $L_2$ to $L_1$, then

$$
C_{L_1\mathbin{+\!+}L_2}(\psi)=C_{L_2}\bigl(C_{L_1}(\psi)\bigr).
$$

The gates of $L_1$ act first. Either list may be empty, in which case its action is the identity. Unlike the [norm-preservation law](circuit-preserves-squared-norm.md), this identity needs neither well-formed gates nor a unit input vector.

## Sources

- ATLAS, [`applyCircuit_append`](https://github.com/facebookresearch/atlas-lean/blob/6532aeff3f049946ee185c0d77b8ee2cff19dcc3/CSLibExt/Computability/Complexity/QuantumGates/CircuitSemantics.lean#L571-L575) (append for arbitrary encoded gate lists).
- R. de Wolf, [*Quantum Computing: Lecture Notes*](https://arxiv.org/pdf/1907.09415v6), §2.1.2, “Quantum circuits” (sequential composition of unitary gates).
