# Regev–Toner: two bits simulate binary correlations of any bipartite quantum state

Regev and Toner showed that the correlations of two-outcome projective measurements on any bipartite quantum state, of any dimension, can be simulated exactly with shared randomness and two bits of classical communication.

**Theorem (Regev–Toner, 2009).** Let $\rho$ be a state on $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ for arbitrary finite $d_A, d_B$, and consider two-outcome projective measurements, given by Hermitian observables $A, B$ with $A^2 = I$, $B^2 = I$. There is a classical protocol using shared randomness in which Alice receives (a description of) $A$, Bob receives $B$, Alice sends two bits to Bob, and the parties output $\alpha, \beta \in \{\pm 1\}$ such that $\mathbb{E}[\alpha\beta] = \mathrm{tr}\bigl(\rho \, (A \otimes B)\bigr)$ for all such $A$ and $B$, and $\mathbb{E}[\alpha] = \mathbb{E}[\beta] = 0$. In particular, the correlation matrix of any bipartite quantum state under binary projective measurements is simulable with $2$ bits of communication.

## Expansion

Tsirelson's theorem writes $\mathrm{tr}(\rho(A \otimes B))$ as an inner product $\vec a \cdot \vec b$ of real unit vectors in a high-dimensional space. The protocol generalizes the Toner–Bacon idea: the parties use shared Gaussian random vectors to reduce the high-dimensional correlation to a correlation in a space of low dimension, losing a factor that is compensated by Krivine-type rounding, and two bits of communication suffice to reproduce exactly correlations of the form $\vec a' \cdot \vec b'$ in that space.

Key unstated prerequisites needed before this node is ready for formalization:

- Tsirelson's vector representation of quantum correlations for binary observables.
- Gaussian random projections and Grothendieck–Krivine rounding identities.
- Exact simulation of low-dimensional vector correlations with bounded communication.

## Depends on

- [XOR games and Tsirelson's vector characterization](../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/xor-games-and-tsirelsons-theorem.md)

## Proof depends on

- [XOR games and Tsirelson's vector characterization](../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/xor-games-and-tsirelsons-theorem.md)

## Sources

- O. Regev and B. Toner, “Simulating Quantum Correlations with Finite Communication”, *SIAM Journal on Computing* 39(4) (2009), 1562–1580, [doi:10.1137/080723909](https://doi.org/10.1137/080723909) (main theorem, stated in Section 1).
