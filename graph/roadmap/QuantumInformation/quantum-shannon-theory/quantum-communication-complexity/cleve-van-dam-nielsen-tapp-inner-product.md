# Cleve–van Dam–Nielsen–Tapp: inner product needs linear quantum communication even with entanglement

Cleve, van Dam, Nielsen and Tapp proved that computing the inner product mod 2 of two $n$-bit strings with bounded error requires communication linear in $n$, even when the parties share unlimited prior entanglement.

**Theorem (Cleve–van Dam–Nielsen–Tapp, 1998).** Let $\mathrm{IP}_n(x, y) = \sum_{i=1}^{n} x_i y_i \bmod 2$ for $x, y \in \{0,1\}^n$. Every two-party quantum communication protocol that computes $\mathrm{IP}_n$ correctly with probability at least $1 - \varepsilon$ on every input, $0 \le \varepsilon < 1/2$, communicates $\Omega\bigl((1 - 2\varepsilon)^2 n\bigr)$ qubits in total, even when the parties share an arbitrary prior entangled state; the constants are explicit in the theorem. Exact protocols ($\varepsilon = 0$) require at least $n$ qubits without prior entanglement and at least $\lceil n/2 \rceil$ qubits with prior entanglement, both of which are achievable.

## Expansion

Running a protocol for $\mathrm{IP}_n$ coherently on Bob's input in uniform superposition, with the answer computed into a phase, and then uncomputing, lets Alice transmit her entire string $x$ to Bob: Bob's register ends close to $\frac{1}{2^{n/2}}\sum_y (-1)^{x \cdot y}|y\rangle$, and a Hadamard transform reveals $x$. Holevo's bound, in the form that $m$ qubits of communication (with entanglement, $2m$ bits via superdense coding, and no more) can convey at most $m$ bits of information, then forces the stated lower bounds, with the error handled by a fidelity estimate.

Key unstated prerequisites needed before this node is ready for formalization:

- Coherent execution and uncomputation of quantum communication protocols.
- Holevo's bound on accessible information and its entanglement-assisted form (optimality of superdense coding).
- The relation between output fidelity and the information conveyed.

## Depends on

- [Holevo's theorem](../holevo-s-theorem.md)
- [Superdense coding](../../quantum-foundations/superdense-coding.md)

## Proof depends on

- [Holevo's theorem](../holevo-s-theorem.md)
- [Superdense coding](../../quantum-foundations/superdense-coding.md)

## Sources

- R. Cleve, W. van Dam, M. Nielsen and A. Tapp, “Quantum Entanglement and the Communication Complexity of the Inner Product Function”, *Quantum Computing and Quantum Communications (QCQC 1998), Lecture Notes in Computer Science* 1509 (1999), 61–74, [doi:10.1007/3-540-49208-9_4](https://doi.org/10.1007/3-540-49208-9_4) (main theorems, stated in Section 1).
