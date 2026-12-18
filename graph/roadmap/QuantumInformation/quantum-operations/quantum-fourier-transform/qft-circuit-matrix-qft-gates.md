# Exact circuit for the quantum Fourier transform

On `n` qubits, the Hadamard gates and
controlled phases `R_k = diag(1, e^{2πi/2^k})` of `qftRotationGates n`, followed by the swaps of
`qftSwapGates n` that reverse the qubit order, multiply to the `2^n`-point quantum Fourier
transform matrix, whose `(a, c)` entry is `2^{-n/2} e^{2πi a c / 2^n}`; qubit `k` is bit `k` of
the basis index, least significant first.

## Sources

- R. de Wolf, Quantum Computing: Lecture Notes, arXiv:1907.09415v6, Sections 4.4 and 4.5; P. W. Shor, SIAM J. Comput. 26 (1997), 1484-1509, Section 4, equation (4.4).
