# Razborov: $\Omega(\sqrt{n})$ quantum communication lower bound for set disjointness

Razborov proved that set disjointness on $n$-bit inputs requires order $\sqrt{n}$ qubits of bounded-error quantum communication, even with prior entanglement, and determined the quantum communication complexity of all symmetric predicates up to logarithmic factors.

**Theorem (Razborov, 2003).** For $x, y \in \{0,1\}^n$, write $|x \wedge y|$ for the number of $i$ with $x_i = y_i = 1$, and let $Q^*(f)$ be the minimum number of qubits exchanged by a two-party quantum protocol, with an arbitrary prior entangled state, that computes $f$ with error at most $1/3$ on every input; let $Q(f)$ be the same without prior entanglement.

1. (Disjointness.) For every $n \ge 1$, $\mathrm{DISJ}_n(x, y) = 1$ if and only if $|x \wedge y| = 0$ has $Q^*(\mathrm{DISJ}_n) = \Omega(\sqrt{n})$.
2. (Symmetric predicates, even $n$.) Let $n \ge 2$ be even, let $D : \{0, 1, \dots, n\} \to \{0,1\}$ and $f_D(x, y) = D(|x \wedge y|)$. Let $\ell_0(D)$ be the largest $\ell \in \{1, \dots, n/2\}$ with $D(\ell) \ne D(\ell - 1)$, or $0$ if there is none. Let $\ell_1(D)$ be the largest value of $n - \ell$ over $\ell \in \{n/2, \dots, n-1\}$ with $D(\ell) \ne D(\ell + 1)$, or $0$ if there is none. Then every change of value of $D$ is counted by $\ell_0$ or $\ell_1$, and both $Q(f_D)$ and $Q^*(f_D)$ are $\Omega\bigl(\sqrt{n \, \ell_0(D)} + \ell_1(D)\bigr)$ and $O\bigl((\sqrt{n \, \ell_0(D)} + \ell_1(D)) \log n\bigr)$.
3. (Odd $n$, by padding.) Let $n \ge 3$ be odd and $D : \{0, \dots, n\} \to \{0,1\}$. Let $D^- = D|_{\{0, \dots, n-1\}}$, a predicate for length $n - 1$. Let $D^+ : \{0, \dots, n+1\} \to \{0,1\}$ extend $D$ by $D^+(n+1) = D(n)$, a predicate for length $n + 1$. Fixing $x_n = y_n = 0$ embeds $f_{D^-}$ into $f_D$, and padding $x, y$ with a common coordinate $0$ embeds $f_D$ into $f_{D^+}$. Hence both $Q(f_D)$ and $Q^*(f_D)$ are $\Omega\bigl(\sqrt{(n-1)\,\ell_0(D^-)} + \ell_1(D^-)\bigr)$ and $O\bigl((\sqrt{(n+1)\,\ell_0(D^+)} + \ell_1(D^+)) \log n\bigr)$, with $\ell_0, \ell_1$ computed by part 2 at lengths $n - 1$ and $n + 1$.

## Expansion

A protocol communicating $c$ qubits, with or without entanglement, yields an approximate factorization of the communication matrix: a matrix of acceptance probabilities within $1/3$ of $f_D$ with trace norm (approximate rank) controlled by $2^{O(c)}$. Restricting to inputs of fixed Hamming weights and averaging over the symmetric group gives matrices in the Bose–Mesner algebra of a Johnson scheme, whose eigenvalues are Hahn polynomials. Paturi-type approximate-degree bounds and Markov-type inequalities then show that approximating $D$ near $\ell_0(D)$ requires degree about $\sqrt{n \ell_0(D)}$, and a separate argument handles $\ell_1(D)$. These bound $c$ from below. The upper bounds follow from distributed Grover search in the style of Buhrman–Cleve–Wigderson. Part 1 is part 2 for $\ell_0 = 1$ when $n$ is even, and part 3 when $n$ is odd. Part 3 uses only that $Q$ and $Q^*$ do not increase when passing to a subfunction.

Key unstated prerequisites needed before this node is ready for formalization:

- Quantum communication protocols with prior entanglement and the approximate trace-norm factorization of their acceptance-probability matrices.
- Spectral theory of the Johnson scheme and Hahn polynomials.
- Paturi's approximate-degree bounds for symmetric functions and the trace-norm (approximate rank) lower bound method.
- Monotonicity of communication complexity under restriction to a subfunction.

## Depends on

- [Polynomial method for quantum query complexity](../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/polynomial-method-for-quantum-query-complexity.md)

## Proof depends on

- [Polynomial method for quantum query complexity](../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/polynomial-method-for-quantum-query-complexity.md)
- [Buhrman–Cleve–Wigderson: quantum versus classical communication complexity](buhrman-cleve-wigderson-quantum-communication.md)

## Sources

- A. A. Razborov, “Quantum communication complexity of symmetric predicates”, *Izvestiya: Mathematics* 67(1) (2003), 145–159, [doi:10.1070/IM2003v067n01ABEH000422](https://doi.org/10.1070/IM2003v067n01ABEH000422) (main theorem on symmetric predicates with the quantities $\ell_0(D)$, $\ell_1(D)$ and its disjointness corollary, stated in the introduction; the odd-length padding of part 3 is the elementary subfunction argument given above).
