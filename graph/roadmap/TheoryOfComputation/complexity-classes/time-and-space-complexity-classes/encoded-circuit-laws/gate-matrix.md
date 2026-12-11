# Matrix of an encoded two-qubit gate

Let $N\geq 0$ be the number of qubits and $g=(i,j,e)$ an [encoded gate](../qgate.md), with $i,j$ natural numbers and $U$ the [$4\times4$ matrix encoded by $e$](../matrix-of-entries.md). For a basis index $0\leq s<2^N$, write $s_k=\lfloor s/2^k\rfloor\bmod 2$ for its [bit at position $k$](../q-bit.md). The matrix $G$ of $g$ on the full register has entries

$$
G_{s,t}=
\begin{cases}
U_{(s_i,s_j),(t_i,t_j)}, & s_k=t_k\text{ for every }k<N\text{ other than }i,j,\\
0, & \text{otherwise},
\end{cases}
\qquad 0\leq s,t<2^N.
$$

The row and column of $U$ are [ordered bit pairs](../q-idx2.md): $(a,b)$ has index $2a+b$. This matrix is defined without assuming that the positions are distinct or in range, or that $U$ is unitary.

## Sources

- ATLAS, [`gateMatrix`](https://github.com/facebookresearch/atlas-lean/blob/6532aeff3f049946ee185c0d77b8ee2cff19dcc3/CSLibExt/Computability/Complexity/QuantumGates/CircuitSemantics.lean#L34-L44) (the encoded matrix, including arbitrary positions).
