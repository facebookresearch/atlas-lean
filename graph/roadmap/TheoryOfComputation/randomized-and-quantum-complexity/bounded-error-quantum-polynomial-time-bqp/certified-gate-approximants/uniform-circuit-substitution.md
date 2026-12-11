# Using a gate generator in a uniform circuit family

Consider a classical polynomial-time generator for a circuit on $n$ qubits. It describes a polynomial number $m$ of gates, with Hadamards and controlled phases $\operatorname{diag}(1,1,1,e^{2\pi i/2^k})$ for $k\le n$ among the gates to be approximated. For a positive rational circuit tolerance $\delta$ and $m>0$, the replacement procedure requests local accuracy $\delta/m$. For an empty circuit there is no such request.

The uniformity obligation is to describe one classical algorithm that writes the replacement gates, with their qubit positions, in the original circuit order. Establish its bit cost as a function of $n$ and the requested precision, including the descriptions of $k$ and $\delta/m$ sent to the single-gate generator. Its output should be a well-formed circuit whose unitary is within $\delta$ of the original in operator norm. Distinguish the cost of generating the list from the error estimate for multiplying its gates.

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
