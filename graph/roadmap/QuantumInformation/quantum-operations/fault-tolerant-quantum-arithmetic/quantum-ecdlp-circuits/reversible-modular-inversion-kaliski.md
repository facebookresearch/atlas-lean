# Reversible quantum modular inversion via the binary extended Euclidean algorithm

For an odd $n$-bit prime $p$, Kaliski's binary extended Euclidean algorithm compiles into a reversible quantum circuit computing $|x\rangle|0\rangle \mapsto |x\rangle|x^{-1} \bmod p\rangle$ for all $x \in \mathbb{F}_p^\times$ using $O(n)$ qubits and $O(n^2)$ Toffoli gates.

Let $p$ be an odd $n$-bit prime ($2^{n-1} < p < 2^n$). For any nonzero input $x \in \{1, \dots, p - 1\}$, **Kaliski's binary almost-inverse algorithm** maintains four integers $(u, v, r, s)$ initialized to $(p, x, 0, 1)$ and iteratively performs up to $2n$ conditional right-shifts and subtractions preserving the invariants $u s + v r = p$ and $x r \equiv -u \pmod{p}$ until $v = 0$, outputting the Montgomery almost-inverse $x^{-1} 2^k \bmod p$ (with $n \le k \le 2n$), followed by $k$ conditional halvings modulo $p$ to obtain $x^{-1} \bmod p$.

By recording one ancilla bit per iteration to log which branch executed (requiring $2n$ history bits) and uncomputing intermediate registers via Bennett's pebble/copy-and-uncompute method, this yields a reversible Toffoli-CNOT-X quantum circuit implementing

$$
|x\rangle |0\rangle^{\otimes n} |0\rangle^{\otimes a} \;\longmapsto\; |x\rangle |x^{-1} \bmod p\rangle |0\rangle^{\otimes a} \qquad (\forall\, x \in \mathbb{F}_p^\times)
$$

using at most $5n + O(\log n)$ total qubits (with $a = 3n + O(\log n)$ clean ancillas restored to $|0\rangle$) and $O(n^2)$ Toffoli gates (specifically at most $32 n^2 \log_2 n + O(n^2)$ or $O(n^2)$ with linear-depth ripple-carry adders).

## Depends on

- [Cuccaro one-ancilla ripple-carry quantum adder](../cuccaro-one-ancilla-ripple-carry-quantum-adder.md)

## Proof depends on

- [Cuccaro one-ancilla ripple-carry quantum adder](../cuccaro-one-ancilla-ripple-carry-quantum-adder.md)

## Expansion

Break down into: (1) termination of Kaliski's phase-1 loop in at most $2n$ iterations for odd $n$-bit $p$ and $1 \le x < p$; (2) correctness of the loop invariants $u s + v r = p$ and $u = 1$ at termination; (3) reversible branch-history logging and clean uncomputation of $(u, v, r, s)$ and the $2n$ history qubits; (4) exact Toffoli and qubit count from Cuccaro/Takahashi adders.

## Sources

- M. Roetteler, M. Naehrig, K. M. Svore, and K. Lauter, "Quantum resource estimates for computing elliptic curve discrete logarithms", in *ASIACRYPT 2017*, Lecture Notes in Computer Science 10625, Springer, 2017, pp. 241–270, [doi:10.1007/978-3-319-70697-9_9](https://doi.org/10.1007/978-3-319-70697-9_9) (arXiv:1706.06752v3, Section 3.3 and Table 1).
- B. S. Kaliski, "The Montgomery inverse and its applications", *IEEE Transactions on Computers* **44** (1995), 1064–1065, [doi:10.1109/12.403725](https://doi.org/10.1109/12.403725).
