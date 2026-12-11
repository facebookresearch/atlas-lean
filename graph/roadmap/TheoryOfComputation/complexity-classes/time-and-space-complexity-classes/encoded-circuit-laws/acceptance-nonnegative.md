# Acceptance weight is nonnegative

For any $N\geq 0$ and any vector $\psi\in\mathbb C^{2^N}$, the [acceptance weight](../accept-prob.md) is nonnegative:

$$
0\leq\sum_{\substack{0\leq s<2^N\\s\bmod 2=1}}|\psi_s|^2.
$$

The sum selects indices with least significant [bit](../q-bit.md) equal to $1$. It is empty for $N=0$. No unit-norm hypothesis is needed for this lower bound.

## Sources

- ATLAS, [`acceptProb_nonneg`](https://github.com/facebookresearch/atlas-lean/blob/6532aeff3f049946ee185c0d77b8ee2cff19dcc3/CSLibExt/Computability/Complexity/QuantumGates/CircuitSemantics.lean#L677-L686) (nonnegativity for all vectors).
