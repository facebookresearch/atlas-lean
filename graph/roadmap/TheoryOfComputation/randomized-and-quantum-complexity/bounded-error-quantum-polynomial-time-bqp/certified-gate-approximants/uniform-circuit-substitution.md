# Using a gate generator in a uniform circuit family

Consider a classical polynomial-time generator for a circuit on $n$ qubits with a polynomial number $m$ of gates. Replace each Hadamard and each controlled phase $\operatorname{diag}(1,1,1,e^{2\pi i/2^k})$, with $0\le k\le n$, by an approximant; any other gate must already have a well-formed encoding that can be copied unchanged. For a positive rational circuit tolerance $\delta$ and $m>0$, request local accuracy $\delta/m$. For an empty circuit there is no such request.

The uniformity obligation is to give one classical algorithm that writes the gates in their original circuit order with valid qubit positions. Specify a spectator wire when a one-qubit gate needs a two-wire encoding. Under the single-gate generator's precision-input convention, bound the total number of bit operations by a polynomial in $n$ and the requested precision, including the cost of preparing the inputs $k$ and $\delta/m$. The encoded circuit should implement the original circuit to within $\delta$ in operator norm on the same register, with identity action on any spectator in the target. To use the circuit error budget, justify the local error bound after each gate is placed on that register.

## Depends on

- [Constructing an encoded gate approximant](encoded-gate-approximant.md)
- [Polynomial-time computable functions](../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [Well-formed quantum gate](../../../complexity-classes/time-and-space-complexity-classes/qgate-well-formed.md)
- [Operator-norm distance between quantum gates](operator-norm-gate-distance.md)

## Proof depends on

- [Bit complexity of a certified gate generator](generator-bit-complexity.md)
- [Error budget for replacing unitary gates](../../../../ComputerScience/quantum-algorithms/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/unitary-error-budgets/norm-circuit-sub-le.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/pdf/1907.09415v6), §4.5 (Hadamards and controlled phases in the Fourier circuit).
- C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev Algorithm*, [arXiv:quant-ph/0505030v2](https://arxiv.org/pdf/quant-ph/0505030v2), §2, pp. 3–4 (per-gate error budget).
