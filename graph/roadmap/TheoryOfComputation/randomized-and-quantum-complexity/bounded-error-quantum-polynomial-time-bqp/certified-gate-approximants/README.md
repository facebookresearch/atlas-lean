# Certified gate approximants

A circuit description for the Gaussian-rational gate model needs explicit matrix entries. For example, a controlled phase has the entry $e^{2\pi i/2^k}$, while the Hadamard gate has entries $\pm 1/\sqrt{2}$. The following pages distinguish the error being measured from the work needed to produce and check a matrix in this encoding.

- [Operator-norm distance between quantum gates](operator-norm-gate-distance.md)
- [Constructing an encoded gate approximant](encoded-gate-approximant.md)
- [Certificates for a gate approximant](gate-approximant-certificates.md)
- [Bit complexity of a certified gate generator](generator-bit-complexity.md)
- [Using a gate generator in a uniform circuit family](uniform-circuit-substitution.md)

For the different problem of approximating a gate by a **word** in a fixed instruction set, see the [Solovay–Kitaev theorem](../../../../QuantumInformation/quantum-operations/solovay-kitaev-gate-compilation/solovay-kitaev-theorem.md).

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/pdf/1907.09415v6), §§2.2 and 4.5 (finite gate sets and the gates of the Fourier circuit).
- C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev Algorithm*, [arXiv:quant-ph/0505030v2](https://arxiv.org/pdf/quant-ph/0505030v2), §2 (operator-norm accuracy of an instruction sequence).
