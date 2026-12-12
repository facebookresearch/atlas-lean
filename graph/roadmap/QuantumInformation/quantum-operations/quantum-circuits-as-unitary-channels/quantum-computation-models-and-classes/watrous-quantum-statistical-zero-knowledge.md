# Watrous: structure of honest-verifier quantum statistical zero knowledge

Watrous identified Quantum State Distinguishability as a complete promise problem for honest-verifier quantum statistical zero knowledge, and showed that this class is closed under complement, is contained in PSPACE, and has two-message proof systems with a quantum first message and a one-bit reply.

**Theorem (Watrous, 2002).** Let $\mathrm{QSZK}$ be the class of promise problems having honest-verifier quantum statistical zero-knowledge interactive proof systems. For $\rho, \xi$ density operators write $\|\rho - \xi\|_{\mathrm{tr}} = \frac12 \mathrm{tr}|\rho - \xi|$. For constants $\alpha, \beta$, the promise problem $(\alpha, \beta)$-$\mathrm{QSD}$ takes two quantum circuits $Q_0, Q_1$, each acting on $m$ qubits initialized to $|0^m\rangle$ and with $k$ designated output qubits, and lets $\rho_i$ be the state of the output qubits of $Q_i$ after the others are traced out; yes instances satisfy $\|\rho_0 - \rho_1\|_{\mathrm{tr}} \ge \beta$ and no instances satisfy $\|\rho_0 - \rho_1\|_{\mathrm{tr}} \le \alpha$.

(a) If $0 \le \alpha < \beta^2 \le 1$, then $(\alpha, \beta)$-$\mathrm{QSD}$ belongs to $\mathrm{QSZK}$ and its complement belongs to $\mathrm{QSZK}$.

(b) If $0 < \alpha < \beta^2 < 1$, then $(\alpha, \beta)$-$\mathrm{QSD}$ is complete for $\mathrm{QSZK}$ under polynomial-time many-one (Karp) reductions.

(c) $\mathrm{QSZK}$ is closed under complement.

(d) Every problem in $\mathrm{QSZK}$ has a two-message honest-verifier quantum statistical zero-knowledge proof system in which the verifier's message is a quantum state, namely one of two efficiently preparable mixed states chosen according to a private uniformly random bit, and the prover's reply is a single bit; the completeness error is exponentially small and the soundness error is exponentially close to $1/2$.

(e) $\mathrm{QSZK} \subseteq \mathrm{PSPACE}$.

## Expansion

A polarization construction (Theorem 1, the trace-distance analogue of the Sahai–Vadhan constructions, by tensor powers and an XOR-type construction) maps $(Q_0, Q_1)$ to circuits $(R_0, R_1)$ whose states are at trace distance below $2^{-n}$ in the no case and above $1 - 2^{-n}$ in the yes case; this is where $\alpha < \beta^2$ is used. *Distance test:* the verifier keeps a private random bit $b$, sends the state $\xi_b$ of $R_b$, and accepts if the prover's one-bit guess equals $b$; the optimal Helstrom measurement succeeds with probability at least $1 - 2^{-n}$ in the yes case, while in the no case no measurement guesses $b$ with probability above $1/2 + 2^{-n}$, and the verifier's view is simulated by preparing $\xi_b$ and setting the guess to $b$. Sending $b$ in the clear would let any prover repeat it, so the quantum first message is essential. *Closeness test* for the complement: the verifier runs $R_0$, sends the prover only the non-output qubits, receives them back after the prover applies a unitary, applies $R_1^{\dagger}$ and accepts on all zeros; by Uhlmann's theorem a prover can map one purification near the other exactly when the reduced states are close. Completeness (b) reduces an arbitrary $\mathrm{QSZK}$ protocol to the complement of $\mathrm{QSD}$ using the simulator's states for the rounds of the protocol, and then (c) follows from (a), and (d) from (b) and the distance test. For (e), trace distances of exponentially large density matrices are approximated in polynomial space through the $\mathrm{NC}$ algorithm for trace-norm approximation (characteristic polynomial and root approximation) applied in parallel.

Key unstated prerequisites needed before this node is ready for formalization:

- Quantum interactive proofs, honest-verifier statistical zero knowledge and simulators for quantum protocols.
- Polarization of trace distance for efficiently preparable mixed states.
- The Helstrom bound, Uhlmann's theorem and the Fuchs–van de Graaf inequalities.
- $\mathrm{NC}$ algorithms for the characteristic polynomial and for polynomial root approximation, and their space-efficient composition.

## Depends on

- [Quantum interactive proofs (QIP) and IP subset QIP](../../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-interactive-proofs-and-ip-subset-qip.md)
- [Trace distance: metric, operational form and contractivity](../../../quantum-states-distances-and-entropy/remaining-clauses-of-trace-distance-and-contractivity.md)
- [Promise-SZK and HVSZK: statistical zero-knowledge proofs for promise problems](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/promise-szk-and-hvszk.md)

## Proof depends on

- [Quantum interactive proofs (QIP) and IP subset QIP](../../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-interactive-proofs-and-ip-subset-qip.md)
- [Trace distance: metric, operational form and contractivity](../../../quantum-states-distances-and-entropy/remaining-clauses-of-trace-distance-and-contractivity.md)

## Sources

- J. Watrous, “Limits on the power of quantum statistical zero-knowledge”, *Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2002)* (2002), 459–468, [doi:10.1109/sfcs.2002.1181970](https://doi.org/10.1109/sfcs.2002.1181970) (numbering as in the author version arXiv:quant-ph/0202111: definition of $(\alpha, \beta)$-QSD in Section 2, Theorem 1 for polarization, Theorems 4 and 5 for the distance and closeness tests, Theorem 6 for completeness, Corollaries 8, 9 and 10 for closure under complement, two-message proofs and $\mathrm{QSZK} \subseteq \mathrm{PSPACE}$).
