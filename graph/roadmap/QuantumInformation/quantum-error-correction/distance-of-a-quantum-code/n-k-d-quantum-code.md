# $[[n, k, d]]$ quantum code

Let $n \ge 1$, $k \ge 1$ and $d \ge 1$. An $[[n, k, d]]$ quantum code is a subspace $Q$ of the space
$(\mathbb{C}^2)^{\otimes n}$ of $n$ qubits, the complex amplitudes on the $n$-qubit computational basis, with
$\dim Q = 2^k$, whose orthogonal projector $P$ (the self-adjoint idempotent with range $Q$) has
[distance at least $d$](has-distance-at-least.md) and not distance at least $d + 1$.

## Related topics

Results about these codes, on their own pages:

- [Exact distance via a Pauli witness](is-nkdquantum-code-iff.md)
- [Exact distance is at most the block length](distance-le.md)
- [Existence of an exact distance](exists-is-nkdquantum-code.md)

## Sources

- J. Preskill, *Lecture Notes for Physics 229: Quantum Information and Computation*, Chapter 7 "Quantum Error Correction" (Caltech, 1998; https://www.preskill.caltech.edu/ph229/notes/chap7.pdf), Section 7.3.1, equation (7.34).
- D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California Institute of Technology (1997), arXiv:quant-ph/9705052, Section 2.3 and Section 3.2 (the convention for $[n, 0, d]$ codes).
- D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557, Section 2.2.
