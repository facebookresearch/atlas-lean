# Raz's theorem: exponential separation between quantum and classical randomized communication complexity

Quantum communication can be exponentially more efficient than classical randomized communication: there is an explicit two-party promise problem solvable with $O(\log n)$ qubits of quantum communication that requires $\Omega(n^{1/4} / \log n)$ bits classically.

**Theorem (Raz, 1999).** Fix a small tolerance parameter $\theta \in (0, 1/\sqrt{2})$ (for example, $\theta = 1/4$) and consider the discretized two-party *Vector in Subspace* promise problem $P_n$ (with all real coordinates discretized to $b = O(\log n)$ bits of precision, i.e., rounding error $O(1/\mathrm{poly}(n))$): Alice receives a unit vector $v \in \mathbb{S}^{n-1} \subset \mathbb{R}^n$ and two orthogonal $(n/2)$-dimensional subspaces $M_0, M_1 \subset \mathbb{R}^n$, Bob receives an orthogonal matrix $U \in \mathrm{O}(n)$, and the inputs satisfy the promise that either $\mathrm{dist}(U v, M_0) \le \theta$ (YES) or $\mathrm{dist}(U v, M_1) \le \theta$ (NO). Then:

1. (**Quantum upper bound**) There is a two-message quantum communication protocol (one $\lceil \log_2 n \rceil$-qubit message from Alice to Bob, and one from Bob to Alice) solving $P_n$ with one-shot error probability at most $\theta^2 < 1/2$ (and hence error at most $1/3$ via $O(1)$ parallel copies, still in two messages) using $O(\log n)$ qubits of communication.
2. (**Classical lower bound**) Every two-way classical randomized communication protocol with shared randomness (extended from total functions to promise problems by requiring error at most $1/3$ on every input satisfying the promise) solving $P_n$ requires $\Omega\!\left(\frac{n^{1/4}}{\log n}\right)$ bits of communication.

## Depends on

- [Randomized communication complexity](../randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity.md)
- [Public-coin randomized protocol](../randomized-and-distributional-communication/randomized-communication-protocols/public-coin-protocol.md)

## Proof depends on

- [Yao's minimax principle for communication complexity](../randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity-eq-i-sup-dist-complexity.md)

## Expansion

Add a planned definition page for two-party quantum communication protocols and quantum communication complexity, and extend [randomized communication complexity](../randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity.md) to promise problems. Formalize the discretized Vector in Subspace promise problem $P_n$ over $\mathbb{S}^{n-1}$ and $\mathrm{O}(n)$ (where Alice encodes $v$ as a $\lceil \log_2 n \rceil$-qubit amplitude state $|v\rangle$, Bob applies the unitary $U$ and returns $|Uv\rangle$, and Alice performs the projective measurement $\{P_{M_0}, P_{M_1}\}$). Prove the classical communication lower bound via [Yao minimax principle](../randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity-eq-i-sup-dist-complexity.md) and geometric measure concentration on $\mathbb{S}^{n-1}$ and $\mathrm{O}(n)$: show that for any large combinatorial rectangle $A \times B$ of Haar measure $\ge 2^{-c n^{1/4}}$, the distribution of $U v$ for $(v, U) \in A \times B$ is statistically close to the uniform Haar distribution on $\mathbb{S}^{n-1}$ (using spherical concentration and spherical-harmonic decay), ruling out large nearly monochromatic rectangles.

## Sources

- R. Raz, "Exponential separation of quantum and classical communication complexity", *Proceedings of the 31st Annual ACM Symposium on Theory of Computing (STOC 1999)*, 358–367.
