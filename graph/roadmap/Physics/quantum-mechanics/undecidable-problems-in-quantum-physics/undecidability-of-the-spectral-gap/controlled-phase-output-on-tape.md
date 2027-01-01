# Tape state after the controlled phase powers

Let $\phi$ be the interleaved phase of a natural number and $L\ge1$ the number of output qubits. Prepare every output qubit in $(|0\rangle+|1\rangle)/\sqrt2$. With qubit $j$ as control, apply the $2^{L-j}$th power of a unitary to an eigenstate with eigenvalue $e^{2\pi i\phi}$. After all $L$ controlled powers and before the inverse Fourier transform, the output register has state

$$
\bigotimes_{j=1}^L\frac{|0\rangle+e^{2\pi i2^{L-j}\phi}|1\rangle}{\sqrt2}.
$$

The formula also applies when the register is too short to represent the whole input.

## Depends on

- [Interleaved binary phase for a spin chain](interleaved-binary-input.md)
- [Kronecker product of matrices](../../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/kronecker.md)

## Proof depends on

- [Quantum phase estimation](../../../../ComputerScience/quantum-algorithms/quantum-phase-estimation.md)

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §V.B, preparation and controlled-phase stages, (10), p. 14 and Figure 5, p. 15.
