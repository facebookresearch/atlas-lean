# The $r$-filter and the ideal decoder

Fix an $[[n,1,2t+1]]$ quantum code with code space $C$, not necessarily a stabilizer code, and a nonnegative integer $r$. The $r$-filter is the orthogonal projector onto the complex span of all $U|c\rangle$ with $|c\rangle\in C$ and $U$ a Pauli operator of [weight](../distance-of-a-quantum-code/pauli-weight.md) at most $r$.

The encoding is an isometry $E$ from one qubit onto $C$. The ideal decoder is modelled by a channel $D$ from the $n$-qubit block to one qubit, given by a finite family of Kraus operators $R_j$ with $D(A)=\sum_j R_j A R_j^\dagger$ and $\sum_j R_j^\dagger R_j=I$. For every one-qubit operator $\rho$ and every Pauli operator $U$ of weight at most $t$, the same decoder satisfies $D(UE\rho E^\dagger U^\dagger)=\rho$.

## Expansion

Statement prerequisites:

- [Weight of a Pauli operator](../distance-of-a-quantum-code/pauli-weight.md)
- [$[[n, k, d]]$ quantum code](../distance-of-a-quantum-code/n-k-d-quantum-code.md)

Proof prerequisites:

- [A code of distance $2t + 1$ corrects $t$ errors](../distance-of-a-quantum-code/is-correctable-of-has-distance-at-least.md): one recovery corrects every error of weight at most $t$

## Sources

- D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557, Section 4.2, Definition 1 and the discussion after it.
