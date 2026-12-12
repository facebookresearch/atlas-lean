# Qubit-count and Toffoli-count upper bounds for quantum ECDLP over prime fields

Discrete logarithms on an elliptic curve over an $n$-bit prime field $\mathbb{F}_p$ ($p > 3$) can be computed by Shor's quantum algorithm using at most $9n + 2\lceil \log_2 n \rceil + 10$ logical qubits and at most $448 n^3 \log_2 n + 4090 n^3$ Toffoli gates.

Let $p > 3$ be an $n$-bit prime ($n \ge 2$) and let $E/\mathbb{F}_p$ be an elliptic curve with a point $P$ of prime order $r$ and target $Q = [d]P$. Implementing Shor's quantum ECDLP circuit using the Griffiths–Niu semiclassical QFT, reversible Kaliski binary modular inversion, reversible double-and-add modular multiplication, and in-place affine controlled point addition achieves the following explicit resource upper bounds per quantum phase-estimation run:

1. **Logical qubit count:** At most

$$
9n + 2\lceil \log_2 n \rceil + 10 \text{ logical qubits.}
$$

2. **Toffoli gate count:** At most

$$
448\, n^3 \log_2 n + 4090\, n^3 \text{ Toffoli gates}
$$

(arising from $2n + 2$ controlled point additions, each invoking one modular inversion and two modular multiplications of cost $O(n^2 \log n)$ Toffoli gates).

In particular, at comparable classical security levels (e.g., $n = 256$ for ECC versus $N = 3072$ for RSA factoring, which requires $\ge 2N + 3$ qubits), elliptic-curve discrete logarithms require strictly fewer logical qubits than integer factoring.

## Depends on

- [Shor's quantum circuit for the elliptic-curve discrete logarithm problem](shor-quantum-circuit-for-ecdlp.md)
- [Reversible quantum modular inversion via the binary extended Euclidean algorithm](reversible-modular-inversion-kaliski.md)
- [Qubit-count and Toffoli-count upper bounds for $n$-bit Shor factoring](../toffoli-and-qubit-count-upper-bounds-for-n-bit-factoring.md)

## Proof depends on

- [Shor's quantum circuit for the elliptic-curve discrete logarithm problem](shor-quantum-circuit-for-ecdlp.md)
- [Reversible quantum modular inversion via the binary extended Euclidean algorithm](reversible-modular-inversion-kaliski.md)

## Expansion

Break down into: (1) exact qubit accounting across the $2n$ point registers, $5n + 2\lceil \log_2 n \rceil + O(1)$ inversion/scratch registers, and single semiclassical QFT control qubit; (2) exact Toffoli counts for modular addition ($16n$), modular multiplication ($16n^2$), and modular inversion ($32 n^2 \log_2 n + O(n^2)$); (3) summing over $2n + 2$ controlled point additions and verifying total fidelity error from exceptional points is $O(n/p)$.

## Sources

- M. Roetteler, M. Naehrig, K. M. Svore, and K. Lauter, "Quantum resource estimates for computing elliptic curve discrete logarithms", in *ASIACRYPT 2017*, Lecture Notes in Computer Science 10625, Springer, 2017, pp. 241–270, [doi:10.1007/978-3-319-70697-9_9](https://doi.org/10.1007/978-3-319-70697-9_9) (arXiv:1706.06752v3, Theorem 1 and Table 2).
