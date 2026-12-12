# Raz's theorem: exponential separation between quantum and classical randomized communication complexity

Quantum communication can be exponentially more efficient than classical randomized communication: there is an explicit two-party promise problem solvable with $O(\log n)$ qubits of quantum communication that requires $\Omega(n^{1/4} / \log n)$ bits classically.

**Theorem (Raz, 1999).** Consider the two-party *Vector in Subspace* promise problem $P_n$: Alice holds a unit vector $v \in \mathbb{R}^n$ and two orthogonal $(n/2)$-dimensional subspaces $M_0, M_1 \subset \mathbb{R}^n$ (discretized to $O(\log n)$-bit precision), Bob holds an orthogonal matrix $U \in \mathrm{O}(n)$, and they are promised that either $U v \in M_0$ or $U v \in M_1$ (up to small angular tolerance). Then:

1. (**Quantum upper bound**) There is a two-message quantum protocol (one $\lceil \log_2 n \rceil$-qubit message from Alice to Bob, and one from Bob to Alice) solving $P_n$ with bounded error using $O(\log n)$ qubits of communication.
2. (**Classical lower bound**) Every two-way classical randomized communication protocol (with shared randomness) solving $P_n$ with error at most $1/3$ requires $\Omega\!\left(\frac{n^{1/4}}{\log n}\right)$ bits of communication.

## Depends on

- [Randomized communication complexity](../randomized-communication-protocols/rand-complexity.md)
- [Public-coin randomized protocol](../randomized-communication-protocols/public-coin-protocol.md)

## Proof depends on

- [Yao's minimax principle for communication complexity](../randomized-communication-protocols/rand-complexity-eq-i-sup-dist-complexity.md)

## Expansion

Formalize the discretized Vector in Subspace promise problem $P_n$ over $\mathbb{S}^{n-1}$ and $\mathrm{O}(n)$ (where Alice encodes $v$ as a $\log_2 n$-qubit amplitude state $|v\rangle$, Bob applies the unitary $U$ and returns $|Uv\rangle$, and Alice performs the projective measurement $\{P_{M_0}, P_{M_1}\}$). Prove the classical communication lower bound via Yao's minimax principle and geometric measure concentration on the sphere $\mathbb{S}^{n-1}$ and orthogonal group $\mathrm{O}(n)$: show that for any large combinatorial rectangle $A \times B$ of Haar measure $\ge 2^{-c n^{1/4}}$, the distribution of $U v$ for $(v, U) \in A \times B$ is statistically nearly identical to the uniform Haar distribution on $\mathbb{S}^{n-1}$ (using Talagrand / Lévy spherical concentration and Fourier/spherical-harmonic decay), ruling out large nearly monochromatic rectangles.

## Sources

- R. Raz, "Exponential separation of quantum and classical communication complexity", *Proceedings of the 31st Annual ACM Symposium on Theory of Computing (STOC 1999)*, 358–367.
