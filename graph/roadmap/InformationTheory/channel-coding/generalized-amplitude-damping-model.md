# Generalized amplitude-damping channel on $n$ qubits

Let $\gamma, \nu \in [0, 1]$ and let $K_0, \ldots, K_3$ be the one-qubit [generalized amplitude-damping Kraus matrices](../../QuantumInformation/quantum-operations/generalized-amplitude-damping/kraus.md)
$\sqrt{1-\nu}\operatorname{diag}(1,\sqrt{1-\gamma})$, $\sqrt{\gamma(1-\nu)}\,|0\rangle\langle1|$,
$\sqrt{\nu}\operatorname{diag}(\sqrt{1-\gamma},1)$ and $\sqrt{\gamma\nu}\,|1\rangle\langle0|$. The memoryless channel on $n$ qubits is

$$
\Phi_n(A)=\sum_{r:\operatorname{Fin}(n)\to\operatorname{Fin}(4)} T_r A T_r^\dagger,
\qquad T_r(i,j)=\prod_{k\in\operatorname{Fin}(n)} K_{r(k)}(i(k),j(k)),
$$

where $A$ is a block matrix, $i, j : \operatorname{Fin}(n) \to \operatorname{Fin}(2)$ are output and input basis words, and
$T_r^\dagger$ is the adjoint of $T_r$: the channel sums conjugation by all ordered tensor products of the four Kraus
matrices. For $n = 0$ there is one empty word and one empty Kraus choice, so $\Phi_0$ is the identity on $1 \times 1$
matrices.

## Remarks

The coding model of the same source is stated on its own pages: the [Holevo quantity](../../QuantumInformation/quantum-operations/generalized-amplitude-damping/holevo.md) of $n$ uses, in
bits, over finite ensembles, with the [Holevo information of an ensemble](../../QuantumInformation/quantum-operations/generalized-amplitude-damping/ensemble-value-eq.md) written with the
spectral sum of $-t \log t$; [codes](../../QuantumInformation/quantum-operations/generalized-amplitude-damping/code.md) with one input state per message and one decoding POVM, their
[rate](../../QuantumInformation/quantum-operations/generalized-amplitude-damping/rate.md) and [average error](../../QuantumInformation/quantum-operations/generalized-amplitude-damping/average-error-eq.md); [achievable rates](../../QuantumInformation/quantum-operations/generalized-amplitude-damping/achievable.md); and the
[capacity](../../QuantumInformation/quantum-operations/generalized-amplitude-damping/capacity.md), the real supremum of the achievable rates.

## Sources

- [Pinned source definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/AmplitudeDamping.lean#L13-L84)
