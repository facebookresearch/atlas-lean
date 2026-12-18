# Buhrman–Cleve–Wigderson: quantum versus classical communication complexity

Buhrman, Cleve and Wigderson showed how to turn quantum query algorithms into quantum communication protocols, obtaining an $O(\sqrt{n} \log n)$ qubit protocol for disjointness, and gave a promise problem with exponentially smaller exact quantum than deterministic classical communication.

**Theorem (Buhrman–Cleve–Wigderson, 1998).** (a) If $g : \{0,1\}^n \to \{0,1\}$ has a quantum query algorithm with $T$ queries and error $\varepsilon$, then for every binary operation $\star$ on bits the function $f(x, y) = g(x_1 \star y_1, \dots, x_n \star y_n)$ has a quantum communication protocol with error $\varepsilon$ exchanging $O(T \log n)$ qubits. In particular set disjointness has bounded-error quantum communication complexity $O(\sqrt{n}\log n)$. (b) For $n \ge 4$ a power of two, the promise problem asking whether $x, y \in \{0,1\}^n$ with $d_H(x, y) \in \{0, n/2\}$ satisfy $x = y$ has an exact (zero-error) quantum communication protocol with $O(\log n)$ qubits, while every exact deterministic classical protocol needs $\Omega(n)$ bits.

## Expansion

For (a), each query to $z_i = x_i \star y_i$ is simulated by sending the $O(\log n)$-qubit index register (together with workspace phase information) from one party to the other and back, each party applying its controlled phase. For (b), Alice sends $\frac{1}{\sqrt n}\sum_i (-1)^{x_i}|i\rangle$, Bob applies $(-1)^{y_i}$ phases and the Hadamard transform, and measures; the outcome is $0$ with certainty iff $x = y$, by the Deutsch–Jozsa analysis. The classical lower bound uses the Frankl–Rödl theorem on forbidden intersections.

Key unstated prerequisites needed before this node is ready for formalization:

- Quantum communication protocols and simulation of a query by $O(\log n)$ qubits of communication.
- The Deutsch–Jozsa promise problem and its exact quantum algorithm.
- The Frankl–Rödl forbidden-intersection theorem for the classical lower bound.

## Depends on

- [Amplitude amplification](../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)
- [Deutsch–Jozsa algorithm, balanced case](../../../ComputerScience/quantum-algorithms/deutsch-jozsa-and-bernstein-vazirani-algorithms/fourier-sample-zero-of-is-balanced.md)

## Proof depends on

- [Amplitude amplification](../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)
- [Deutsch–Jozsa algorithm, balanced case](../../../ComputerScience/quantum-algorithms/deutsch-jozsa-and-bernstein-vazirani-algorithms/fourier-sample-zero-of-is-balanced.md)

## Sources

- H. Buhrman, R. Cleve and A. Wigderson, “Quantum vs. classical communication and computation”, *Proceedings of the 30th Annual ACM Symposium on Theory of Computing (STOC 1998)* (1998), 63–68, [doi:10.1145/276698.276713](https://doi.org/10.1145/276698.276713) (main results, stated in Section 1).
