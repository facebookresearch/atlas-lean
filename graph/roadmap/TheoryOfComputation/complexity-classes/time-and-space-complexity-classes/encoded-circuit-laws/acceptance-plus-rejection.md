# Acceptance and rejection weights sum to the squared norm

For $N\geq 0$ and $\psi\in\mathbb C^{2^N}$, let $A$ be the [acceptance weight](../accept-prob.md), the sum of $|\psi_s|^2$ over odd indices $0\leq s<2^N$. Let $R$ be the rejection weight, the same sum over even indices. These are the two cases of the least significant [bit](../q-bit.md). Then

$$
A+R=\sum_{s=0}^{2^N-1}|\psi_s|^2.
$$

The right-hand side is the [squared norm](../sq-norm.md) of $\psi$, not necessarily $1$. For $N=0$ there is just the even index $0$, so the formula reads $0+|\psi_0|^2=|\psi_0|^2$.

## Sources

- ATLAS, [`acceptProb_add_compl`](https://github.com/facebookresearch/atlas-lean/blob/6532aeff3f049946ee185c0d77b8ee2cff19dcc3/CSLibExt/Computability/Complexity/QuantumGates/CircuitSemantics.lean#L688-L698) (the identity without a normalization hypothesis).
- R. de Wolf, [*Quantum Computing: Lecture Notes*](https://arxiv.org/pdf/1907.09415v6), §§1.2.2 and 1.3 (normalization of projective measurements and the two outcomes of measuring one qubit).
