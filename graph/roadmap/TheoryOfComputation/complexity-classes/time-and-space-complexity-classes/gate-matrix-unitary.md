# Unitarity of a well-formed encoded gate

Let $g=(i,j,e)$ be a [well-formed gate](qgate-well-formed.md) on $N$ qubits. Thus $i<j<N$ and the [entry matrix](matrix-of-entries.md) $U$ satisfies $U^*U=I_4$, where $U^*$ denotes the conjugate transpose of $U$. The [full-register matrix](gate-matrix.md) $G$ [acting on amplitudes](apply-gate-as-matrix.md) is a [unitary operator](../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md) on $\mathbb C^{2^N}$:

$$
G^*G=I_{2^N}.
$$

The [encoded circuit laws](README.md#encoded-circuit-laws) give the corresponding results for gate lists and output probabilities.

## Sources

- ATLAS, [`gateMatrix_mem_unitaryGroup`](https://github.com/facebookresearch/atlas-lean/blob/6532aeff3f049946ee185c0d77b8ee2cff19dcc3/CSLibExt/Computability/Complexity/QuantumGates/CircuitSemantics.lean#L388-L395) (unitarity for the encoded gate).
- R. de Wolf, [*Quantum Computing: Lecture Notes*](https://arxiv.org/pdf/1907.09415v6), §2.1.2, “Quantum circuits” (unitary gates on a register).
