# Gate cost of preparing padded coset states for zero and one

Let $n,m\ge 1$ be integers, let $2\le N\le 2^n$, and let $z\in\{0,1\}$. With $N$ and $z$ known classically, the state $\lvert C_{N,n,m}(z)\rangle$ can be prepared from qubits initialized in $\lvert 0\rangle$ using $O(m(n+m))$ operations. Here each gate on at most three qubits and each single-qubit measurement counts as one operation; later gates may be selected using earlier measurement outcomes. The bound is uniform in $N$ and $z$.

## Depends on

- [Padded coset encoding of modular residues](padded-coset-encoding.md)

## Proof depends on

None.

## Sources

- É. Gouzien and N. Sangouard, “Factoring 2048-bit RSA Integers in 177 Days with 13 436 Qubits and a Multimode Memory,” Phys. Rev. Lett. 127 (2021), 140503, doi:10.1103/PhysRevLett.127.140503; arXiv:2103.06159v2, Appendix C, pp. 8–9, Figs. 7 and 8(a).
