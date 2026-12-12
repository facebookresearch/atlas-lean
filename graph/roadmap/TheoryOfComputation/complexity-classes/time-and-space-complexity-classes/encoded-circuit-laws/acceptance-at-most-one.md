# Acceptance probability of a unit vector is at most one

Let $N\geq 0$, and let $\psi\in\mathbb C^{2^N}$ have [squared norm](../sq-norm.md) $\sum_{s=0}^{2^N-1}|\psi_s|^2=1$. Its [acceptance probability](../accept-prob.md), the weight of the indices whose least significant [bit](../q-bit.md) equals $1$, satisfies

$$
\sum_{\substack{0\leq s<2^N\\s\bmod 2=1}}|\psi_s|^2\leq 1.
$$

For $N=0$ the sum is empty, so the bound still applies without assuming that an output qubit exists.

## Sources

- ATLAS, [`acceptProb_le_one`](https://github.com/facebookresearch/atlas-lean/blob/6532aeff3f049946ee185c0d77b8ee2cff19dcc3/CSLibExt/Computability/Complexity/QuantumGates/CircuitSemantics.lean#L700-L713) (the encoded acceptance probability).
- R. de Wolf, [*Quantum Computing: Lecture Notes*](https://arxiv.org/pdf/1907.09415v6), §1.3 (projectors for reading one qubit).
