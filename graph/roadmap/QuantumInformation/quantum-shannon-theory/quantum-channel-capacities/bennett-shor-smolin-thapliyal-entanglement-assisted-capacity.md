# Bennett–Shor–Smolin–Thapliyal (BSST) entanglement-assisted capacity theorem

With unlimited prior shared entanglement between sender and receiver, both the classical and quantum capacities of a finite-dimensional quantum channel $\Phi$ admit exact single-letter formulas: $C_E(\Phi) = \frac{1}{\ln 2} \sup_\rho I(R:B)_{(\mathrm{id}_R \otimes \Phi)(|\psi_\rho\rangle\langle\psi_\rho|)}$ and $Q_E(\Phi) = \frac{1}{2} C_E(\Phi)$.

Let $\Phi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ be a quantum channel between finite-dimensional complex Hilbert spaces of positive dimensions, and let $C_E(\Phi)$ (respectively $Q_E(\Phi)$) denote its entanglement-assisted classical (respectively quantum) capacity when sender and receiver share an arbitrary finite-dimensional bipartite pure entangled state prior to communication (Watrous 2018, Definitions 8.6 and 8.47).

(Bennett–Shor–Smolin–Thapliyal 2002, Theorem 2; Watrous 2018, Theorem 8.41; Wilde 2017, Theorem 21.3.1)

$$
C_E(\Phi) = \frac{1}{\ln 2}\, \sup_{\rho \in \mathcal{D}(\mathcal{H}_A)} I(R : B)_{(\mathrm{id}_R \otimes \Phi)(|\psi_\rho\rangle\langle\psi_\rho|)}, \qquad Q_E(\Phi) = \frac{1}{2}\, C_E(\Phi),
$$

where $|\psi_\rho\rangle \in \mathcal{H}_R \otimes \mathcal{H}_A$ is any purification of $\rho$ and $I(R:B)$ is quantum mutual information in nats (scaled by $1/\ln 2$ to bits). For the noiseless qubit channel $\mathrm{id}_2$, $C_E(\mathrm{id}_2) = 2$ bits (superdense coding) and $Q_E(\mathrm{id}_2) = 1$ qubit.

## Expansion

This is a landmark asymptotic coding theorem; its proof decomposes into the following planned leaves:

- **Position-based / Heisenberg–Weyl direct coding:** Apply discrete Heisenberg–Weyl (Pauli) operators to Alice's share of $n$ copies of $|\psi_\rho\rangle$, transmit through $\Phi^{\otimes n}$, and decode via the quantum packing lemma on the typical subspaces of $(\mathrm{id}_R \otimes \Phi)(|\psi_\rho\rangle\langle\psi_\rho|)$ to achieve every classical rate $R < I(\rho, \Phi)/\ln 2$.
- **Entanglement-assisted converse via additivity:** Combine Holevo's theorem, Fano's inequality, and additivity of channel mutual information to show $n R \le I(\Phi^{\otimes n}) / \ln 2 + o(n) = n I(\Phi)/\ln 2 + o(n)$.
- **Factor-of-two equivalence $Q_E(\Phi) = \frac{1}{2} C_E(\Phi)$:** Prove $C_E(\Phi) \ge 2 Q_E(\Phi)$ via superdense coding and $Q_E(\Phi) \ge \frac{1}{2} C_E(\Phi)$ via quantum teleportation consuming shared ebits.

## Depends on

- [Additivity and concavity of channel mutual information](additivity-of-entanglement-assisted-mutual-information.md)
- [Entanglement-assisted classical communication bound (optimality of superdense coding)](../classical-quantum-information/entanglement-assisted-communication-bound.md)

## Proof depends on

- [Additivity and concavity of channel mutual information](additivity-of-entanglement-assisted-mutual-information.md)
- [Gentle operator lemma and quantum packing lemma](gentle-operator-lemma-and-packing-lemma.md)
- [Holevo's theorem](../holevo-s-theorem.md)
- [Quantum teleportation](../../quantum-foundations/quantum-teleportation.md)
- [Superdense coding](../../quantum-foundations/superdense-coding.md)

## Sources

- C. H. Bennett, P. W. Shor, J. A. Smolin and A. V. Thapliyal, *Entanglement-assisted capacity of a quantum channel and the reverse Shannon theorem*, IEEE Trans. Inform. Theory 48 (2002), 2637–2655, Theorem 2. <https://doi.org/10.1109/TIT.2002.802612>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Definitions 8.6 and 8.47, and Theorem 8.41. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Theorem 21.3.1. <https://doi.org/10.1017/9781316809976>
