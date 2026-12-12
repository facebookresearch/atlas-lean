# Using a gate generator in a uniform circuit family

Let a classical polynomial-time generator describe a circuit with $N$ data qubits, unitary $U$, and a number $m$ of gates polynomial in $N$. Replace each Hadamard and each controlled phase $\operatorname{diag}(1,1,1,e^{2\pi i/2^k})$, with $0\le k\le N$, by an approximant; any other gate must already have a well-formed encoding that can be copied unchanged.

For $m=0$, return the empty list on the original $N$ wires. It acts as the identity, needs no spectator, and makes no accuracy request. This includes the circuit on zero wires.

For $m>0$ and a positive rational circuit tolerance $\delta$, request local accuracy $\delta/m$. The encoded width $W$ and the target against which to compare the output are as follows:

- If $N\ge 2$, use $W=N$ wires and compare with $U$.
- If $N=1$, use $W=2$ wires: the data qubit and one clean spectator. In data–spectator tensor order, compare with $U\otimes I_2$, where $I_2$ is the identity on the spectator.

The uniformity obligation is to give one classical algorithm that writes the replacement gates in the original order, each on positions $i<j<W$. If $V$ is the unitary obtained by applying that list on the $W$ wires, require its operator-norm distance from the indicated target on the **whole** register to be at most $\delta$. To use the circuit error budget, justify that each local error bound still holds after placing the gate on that register. Under the single-gate generator's precision-input convention, bound the total bit cost by a polynomial in $N$ and the requested precision, including the cost of preparing $k$ and $\delta/m$.

## Depends on

- [Constructing an encoded gate approximant](encoded-gate-approximant.md)
- [Polynomial-time computable functions](../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [Well-formed quantum gate](../../../complexity-classes/time-and-space-complexity-classes/qgate-well-formed.md)
- [Applying a 2-local gate to a state](../../../complexity-classes/time-and-space-complexity-classes/apply-gate.md)
- [Applying a quantum circuit to a state](../../../complexity-classes/time-and-space-complexity-classes/apply-circuit.md)
- [Operator-norm distance between quantum gates](operator-norm-gate-distance.md)

## Proof depends on

- [Bit complexity of a certified gate generator](generator-bit-complexity.md)
- [Error budget for replacing unitary gates](../../../../ComputerScience/quantum-algorithms/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/unitary-error-budgets/norm-circuit-sub-le.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/pdf/1907.09415v6), §4.5 (Hadamards and controlled phases in the Fourier circuit).
- C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev Algorithm*, [arXiv:quant-ph/0505030v2](https://arxiv.org/pdf/quant-ph/0505030v2), §2, pp. 3–4 (per-gate error budget).
