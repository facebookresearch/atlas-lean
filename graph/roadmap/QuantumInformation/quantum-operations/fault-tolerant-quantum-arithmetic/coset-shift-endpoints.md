# Adding the modulus changes only the coset endpoints

Let $n\ge 1$ and $m\ge 0$ be integers, let $2\le N\le 2^n$, and let $0\le z<N$ be an integer. On the $(n+m)$-qubit register, let $U_N$ be the linear operator taking each computational-basis state $\lvert x\rangle$ to $\lvert (x+N)\bmod 2^{n+m}\rangle$, where the remainder is least nonnegative. Then

$$
U_N\lvert C_{N,n,m}(z)\rangle-\lvert C_{N,n,m}(z)\rangle
=2^{-m/2}\bigl(\lvert (z+2^mN)\bmod 2^{n+m}\rangle-\lvert z\rangle\bigr).
$$

## Depends on

- [Padded coset encoding of modular residues](padded-coset-encoding.md)

## Proof depends on

None.

## Sources

- É. Gouzien and N. Sangouard, “Factoring 2048-bit RSA Integers in 177 Days with 13 436 Qubits and a Multimode Memory,” Phys. Rev. Lett. 127 (2021), 140503, doi:10.1103/PhysRevLett.127.140503; arXiv:2103.06159v2, Appendix B.2, p. 7.
