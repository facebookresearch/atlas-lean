# Every syndrome is the syndrome of a Pauli operator

Let $S$ be a stabilizer group on $n$ qubits with $n - k$ independent generators $M_1, \dots, M_{n-k}$, where $k \le n$. For every $s \in \mathbb{F}_2^{n-k}$ there is a Pauli operator $E = X^a Z^b$ whose [error syndrome](error-syndrome.md) is $f(E) = s$.

## Background

- [Dimension of a stabilizer code](../stabilizer-codes/finrank-stabilizer-code.md)

## Sources

- D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557, Section 3.1, Lemma 1, and Section 2.3, the proof of Theorem 5.
