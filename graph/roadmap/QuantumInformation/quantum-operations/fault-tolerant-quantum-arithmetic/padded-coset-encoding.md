# Padded coset encoding of modular residues

Let $n\ge 1$ and $m\ge 0$ be integers, let $2\le N\le 2^n$ be an integer modulus, and let $z\in\{0,\ldots,N-1\}$ be the least nonnegative representative of a residue modulo $N$. Write $\lvert x\rangle$ for the computational-basis state labelled by the $(n+m)$-bit binary expansion of $x$, for $0\le x<2^{n+m}$. The coset encoding of $z$ with $m$ padding qubits is

$$
\lvert C_{N,n,m}(z)\rangle=2^{-m/2}\sum_{k=0}^{2^m-1}\lvert z+kN\rangle.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- É. Gouzien and N. Sangouard, “Factoring 2048-bit RSA Integers in 177 Days with 13 436 Qubits and a Multimode Memory,” Phys. Rev. Lett. 127 (2021), 140503, doi:10.1103/PhysRevLett.127.140503; arXiv:2103.06159v2, Appendix B.2, p. 7.
