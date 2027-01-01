# Circuit generators remain polynomial-time after replacing gates by exactly unitary approximants

Let $g$ be a function that is computable in time polynomial in $n$ and maps $1^n$ to a number $N \ge 2$ of qubits and a list of $T$ gates on them. Each gate is an [encoded 2-local gate](../../../complexity-classes/time-and-space-complexity-classes/qgate.md) that is [well-formed](../../../complexity-classes/time-and-space-complexity-classes/qgate-well-formed.md) on $N$ qubits, or one of the following symbols:

- the Hadamard gate on a qubit $i < N$;
- the controlled phase $\operatorname{diag}(1, 1, 1, e^{2 \pi i / 2^k})$ on qubits $i < j < N$, with an integer $k \ge 0$.

Then there is a function that maps $1^n$ and a rational number $0 < \delta \le 1$ to a list of $T$ encoded gates that are well-formed on the same $N$ qubits, such that:

1. the unitaries on $\mathbb C^{2^N}$ of the two circuits differ by at most $\delta$ in the operator norm;
2. the function is computable in time polynomial in $n$ and the length of $\delta$.

So a uniform family of circuits with these gates can be replaced by a uniform family of circuits whose gates are exactly unitary and have Gaussian-rational entries.

## Depends on

- [Encoded 2-local quantum gate](../../../complexity-classes/time-and-space-complexity-classes/qgate.md)
- [Well-formed quantum gate](../../../complexity-classes/time-and-space-complexity-classes/qgate-well-formed.md)
- [Polynomial-time computable functions](../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [Polynomial-time generation of exactly unitary approximants of the Hadamard and phase gates](exact-gaussian-rational-quantum-gates/polynomial-time-generator-of-exactly-unitary-gate-approximants.md)

## Proof depends on

- [Error budget for replacing unitary gates](../../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/unitary-error-budgets/norm-circuit-sub-le.md)
- [A one-qubit unitary embedded on the first qubit is a well-formed gate](exact-gaussian-rational-quantum-gates/q-gate-well-formed-on-low.md)
- [A one-qubit unitary embedded on the second qubit is a well-formed gate](exact-gaussian-rational-quantum-gates/q-gate-well-formed-on-high.md)
- [Embedding on the first qubit is a Kronecker product](exact-gaussian-rational-quantum-gates/complex-of-grat-matrix-on-low.md)
- [Embedding on the second qubit is a Kronecker product](exact-gaussian-rational-quantum-gates/complex-of-grat-matrix-on-high.md)

## Expansion

A good expansion runs the generator of gate approximants with the accuracy $\delta / T$ for each symbol, and adds a page for the norm of a gate that acts on two of $N$ qubits.

## Sources

- ATLAS, [Error budget for replacing unitary gates](../../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/unitary-error-budgets/norm-circuit-sub-le.md), for the addition of errors only. The main result is derived here.
