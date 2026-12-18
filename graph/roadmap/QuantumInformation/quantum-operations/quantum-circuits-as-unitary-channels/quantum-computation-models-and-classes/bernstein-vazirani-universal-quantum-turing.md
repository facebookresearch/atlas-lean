# Bernstein–Vazirani: efficient universal quantum Turing machine

Bernstein and Vazirani constructed a universal quantum Turing machine that simulates any well-formed quantum Turing machine with efficiently computable amplitudes, with slowdown polynomial in the number of steps and the inverse accuracy, and gave an oracle relative to which quantum machines beat bounded-error probabilistic ones.

**Theorem (Bernstein–Vazirani, 1997).** Let $\tilde{\mathbb{C}}$ be the set of complex numbers $\alpha$ for which a deterministic algorithm computes the real and imaginary parts of $\alpha$ to within $2^{-k}$ in time polynomial in $k$. A quantum Turing machine (QTM) $M = (\Sigma, Q, \delta)$ has a finite alphabet, a finite state set and a transition function $\delta : Q \times \Sigma \to \tilde{\mathbb{C}}^{\Sigma \times Q \times \{L, R\}}$; it is *well-formed* if its time evolution operator on superpositions of configurations preserves the Euclidean norm. A *description* of $M$ lists $\Sigma$, $Q$, the head directions and, for each transition amplitude, a deterministic algorithm computing it to within $2^{-k}$ in time polynomial in $k$.

(a) There is a QTM $\mathcal{U}$ such that for every well-formed QTM $M$ there is a polynomial $p_M$ with the following property: for every input $x$, every number of steps $T \ge 1$ and every accuracy $\varepsilon > 0$, on input the description of $M$ together with $x$, $T$ and $\varepsilon$, the machine $\mathcal{U}$ halts within $p_M(|x|, T, 1/\varepsilon)$ steps, and the distribution obtained by observing its simulation track is within total variation distance $\varepsilon$ of the distribution obtained by observing $M$ on input $x$ after $T$ steps.

(b) There is an oracle QTM that, for every legal oracle $O$ in the recursive Fourier sampling construction, runs in polynomial time and accepts the language $R^O$ with probability $1$, whereas for a suitable legal oracle $O$ no bounded-error probabilistic Turing machine with oracle $O$ decides $R^O$ in time $n^{o(\log n)}$. In particular, $\mathrm{BQP}^O \not\subseteq \mathrm{BPP}^O$ for that oracle.

## Expansion

The universal machine first converts $M$ to a unidirectional QTM (each state entered from one direction), with constant slowdown. It stores the $2T + 1$ tape cells reachable in $T$ steps as supercells holding a symbol and, at the head's cell, the state. One step of $M$ is then a fixed unitary $U$ of dimension $|Q| \cdot |\Sigma|$ applied to the scanned state–symbol pair, followed by moving the state marker left or right. The entries of $U$ are computed to accuracy about $\varepsilon/(40T(10\sqrt{d})^d)$ from the amplitude algorithms in the description, and the unitary-transformation primitive applies $U$ to accuracy $\varepsilon/(40T)$ by a product of near-trivial two-dimensional rotations; the synchronization, looping and dovetailing lemmas make the reversible pieces compose. Errors add over the $5T$ simulated steps, giving total variation distance at most $\varepsilon$ by the relation between Euclidean and total variation distance. For (b), the recursive Fourier sampling problem iterates the Bernstein–Vazirani parity-learning step through a tree of depth $\log n$; the quantum algorithm unwinds the recursion with zero error, while any classical run with fewer than about $n^{(\log n)/2}$ queries leaves the root value nearly unbiased for a random legal oracle. The companion inclusion $\mathrm{BPP} \subseteq \mathrm{BQP}$ from the same paper is stated on the linked existing page and is not restated here.

Key unstated prerequisites needed before this node is ready for formalization:

- Quantum Turing machines with amplitudes in $\tilde{\mathbb{C}}$, well-formedness, and simulation with slowdown and accuracy measured in total variation distance.
- Unidirectional QTMs, and the synchronization, looping and dovetailing constructions for reversible and quantum machines.
- Approximating a specified unitary of dimension $d$ by near-trivial rotations, with error propagation over $T$ steps.
- The recursive Fourier sampling language, legal oracles, and the classical lower bound on runs of fewer than about $n^{(\log n)/2}$ queries.

## Depends on

- [BQP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/bqp.md)
- [BPP is contained in BQP](../../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/bpp-subset-bqp.md)

## Proof depends on

- [BQP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/bqp.md)

## Sources

- E. Bernstein and U. Vazirani, “Quantum Complexity Theory”, *SIAM Journal on Computing* 26(5) (1997), 1411–1473, [doi:10.1137/s0097539796300921](https://doi.org/10.1137/s0097539796300921) (in the author-hosted version dated September 8, 1997: Definition 3.2.2 for $\tilde{\mathbb{C}}$ and QTMs, Definition 3.2.5 for simulation accuracy, Section 7 Theorem 7.0.2 for the universal QTM, Section 8.4 Theorem 8.4.3 and the subsequent lower bound for the oracle separation; Theorem 8.2.2, $\mathrm{BPP} \subseteq \mathrm{BQP}$, is the existing linked page).
