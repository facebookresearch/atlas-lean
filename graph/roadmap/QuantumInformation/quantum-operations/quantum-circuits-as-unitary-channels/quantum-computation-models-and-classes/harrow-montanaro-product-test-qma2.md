# Harrow–Montanaro: the product test and QMA(k) = QMA(2)

Harrow and Montanaro gave a test that uses two copies of a multipartite pure state, accepts every product state with certainty and rejects states far from product with constant probability, and deduced that k ≥ 2 unentangled Merlins are no more powerful than two, with amplification.

**Theorem (Harrow–Montanaro, 2013).** (a) *Product test.* Let $n \ge 1$, let $|\psi\rangle \in \mathbb{C}^{d_1} \otimes \cdots \otimes \mathbb{C}^{d_n}$ be a unit vector, and let $1 - \varepsilon = \max |\langle \varphi_1 \otimes \cdots \otimes \varphi_n | \psi \rangle|^2$ over unit vectors $|\varphi_i\rangle \in \mathbb{C}^{d_i}$. The product test applies the swap test to each of the $n$ pairs of corresponding subsystems of $|\psi\rangle \otimes |\psi\rangle$ and accepts if all $n$ swap tests accept. Its acceptance probability $P_{\mathrm{test}}$ satisfies $1 - 2\varepsilon + \varepsilon^2 \le P_{\mathrm{test}} \le 1 - \varepsilon + \varepsilon^2 + \varepsilon^{3/2}$ and, for every $\varepsilon$, $P_{\mathrm{test}} \le 1 - 11\varepsilon/512$; in particular it equals $1$ when $\varepsilon = 0$.

(b) *Collapse.* Let $\mathrm{QMA}(k)_{s,c}$ be the class of languages with a polynomial-time quantum verifier receiving $k$ unentangled witness states of polynomially many qubits, with completeness $c$ and soundness $s$, and $\mathrm{QMA}(k) = \mathrm{QMA}(k)_{1/3, 2/3}$. Then $\mathrm{QMA}(k) = \mathrm{QMA}(2)$ for every $k$ with $2 \le k \le \mathrm{poly}(n)$.

(c) *Amplification.* Let $k \le \mathrm{poly}(n)$ and let $p$ be any polynomial. If $s \le 1 - 1/\mathrm{poly}(n)$, then every $\mathrm{QMA}(k)_{s,1}$ protocol, which has perfect completeness, converts to a two-prover protocol with perfect completeness and soundness $\exp(-p(n))$. If $c < 1$ and $c - s \ge 1/\mathrm{poly}(n)$, then every $\mathrm{QMA}(k)_{s,c}$ protocol converts to a two-prover protocol with completeness $1 - \exp(-p(n))$ and soundness $\exp(-p(n))$. In both cases the resulting verifier's accepting measurement is separable across the two provers.

The case $k = 1$ is excluded: whether $\mathrm{QMA} = \mathrm{QMA}(2)$ is open. Perfect completeness of the output protocol is claimed only when the input protocol has perfect completeness.

## Expansion

For (a), the acceptance probability on two copies of a state $\rho$ equals $2^{-n} \sum_{S \subseteq [n]} \mathrm{tr}\, \rho_S^2$, the average purity of the reduced states $\rho_S$. A product state has all purities $1$; conversely a case analysis relating these purities to the overlap $1 - \varepsilon$ with the closest product state shows that a state far from product has many reduced states of purity bounded away from $1$, giving the upper bounds. For (b) and (c), two provers each send a copy of the $k$ claimed witnesses; the verifier either runs the product test on the two copies or runs the original verifier on one copy, which by (a) and a continuity argument bounds the advantage of entangled cheating strategies. Repeating the resulting separable-measurement protocol in parallel then amplifies the gap, since soundness against product proofs of separable measurements behaves multiplicatively.

Key unstated prerequisites needed before this node is ready for formalization:

- The swap test and its acceptance probability $(1 + \mathrm{tr}\,\rho\sigma)/2$.
- Purities of reduced states and their relation to the maximal overlap with product states.
- The classes $\mathrm{QMA}(k)_{s,c}$ with unentangled provers, protocols with separable accepting measurements, and their parallel repetition.

## Depends on

- [QMA for promise problems](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/qmapromise.md)
- [Separable states: convexity, entangled mixed states and Schmidt rank one](../../../quantum-states-distances-and-entropy/remaining-clauses-of-separable-states.md)

## Proof depends on

- [QMA for promise problems](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/qmapromise.md)
- [Separable states: convexity, entangled mixed states and Schmidt rank one](../../../quantum-states-distances-and-entropy/remaining-clauses-of-separable-states.md)

## Sources

- A. W. Harrow and A. Montanaro, “Testing Product States, Quantum Merlin-Arthur Games and Tensor Optimization”, *Journal of the ACM* 60(1) (2013), 1–43, [doi:10.1145/2432622.2432625](https://doi.org/10.1145/2432622.2432625) (Theorem 1 and Lemma 2 for the product test; Section 3, Definition 1, Protocol 2, Lemma 5 and Theorem 9 for $\mathrm{QMA}(k) = \mathrm{QMA}(2)$ and amplification).
