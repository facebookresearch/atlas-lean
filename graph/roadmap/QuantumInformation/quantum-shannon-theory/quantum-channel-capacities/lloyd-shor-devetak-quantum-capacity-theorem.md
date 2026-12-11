# Lloyd–Shor–Devetak (LSD) quantum capacity theorem

The quantum capacity $Q(\Phi)$ of any finite-dimensional quantum channel $\Phi$ equals its regularized coherent information: $Q(\Phi) = \lim_{n \to \infty} \frac{1}{n} Q^{(1)}(\Phi^{\otimes n})$, achieved by decoupling the environment of random isometric codes and upper-bounded by the coherent-information converse.

Let $\Phi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ be a quantum channel between finite-dimensional complex Hilbert spaces of positive dimensions, and let $Q(\Phi)$ be its operational quantum capacity (supremum of rates $R \ge 0$ of $n$-use quantum error-correcting codes with vanishing diamond-norm error as $n \to \infty$).

(Lloyd 1997; Shor 2002; Devetak 2005, Theorem 1; Watrous 2018, Theorem 8.55; Wilde 2017, Theorem 24.3.1)

$$
Q(\Phi) = Q_{\mathrm{reg}}(\Phi) = \lim_{n \to \infty} \frac{1}{n}\,\sup_{\rho \in \mathcal{D}(\mathcal{H}_A^{\otimes n})} I_c\bigl(\rho,\, \Phi^{\otimes n}\bigr).
$$

Like classical capacity, the quantum capacity generally requires regularization: $Q^{(1)}(\Phi^{\otimes n}) > n Q^{(1)}(\Phi)$ occurs for repetition-coded depolarizing channels (DiVincenzo–Shor–Smolin 1998), and two zero-capacity channels can exhibit superactivation $Q(\Phi_1 \otimes \Phi_2) > 0$ even when $Q(\Phi_1) = Q(\Phi_2) = 0$ (Smith–Yard 2008; Watrous 2018, Section 8.3.2, Theorem 8.63).

## Expansion

This is a landmark asymptotic coding theorem; its direct-coding proof decomposes into the following planned leaves:

- **One-shot decoupling theorem:** For a bipartite state $\rho_{AE}$ and Haar-random unitary $U$ followed by projection/splitting $A \to A_1 A_2$, prove $\mathbb{E}_U\bigl\|\operatorname{Tr}_{A_2}\bigl((U \otimes I_E)\rho_{AE}(U^\dagger \otimes I_E)\bigr) - \pi_{A_1} \otimes \rho_E\bigr\|_1 \le \sqrt{d_{A_1} d_E / d_{A_2}}$ (or smooth min/max entropy version).
- **Decoupling-implies-recovery via Uhlmann's theorem:** Show that if the code transmits half of a maximally entangled state, so that the reference marginal is $\omega_R = I_R/d_R$, and $R$ is $\varepsilon$-decoupled from the channel environment $E^n$ ($\|\omega_{RE^n} - \omega_R \otimes \sigma_{E^n}\|_1 \le \varepsilon$), then Uhlmann's theorem, applied to a purification of $\omega_R \otimes \sigma_{E^n}$, yields an isometric decoder on $B^n$ recovering the maximally entangled state with entanglement fidelity $\ge 1 - \sqrt{\varepsilon}$.
- **Asymptotic random-subspace coding and privacy-to-quantum reduction:** Apply decoupling on the typical subspace of $\rho^{\otimes n}$ (or Devetak's coherent-private-code construction via the quantum packing lemma) to achieve every rate $R < I_c(\rho, \Phi)$, then block over $k$ channel uses and combine with the weak converse to obtain $Q(\Phi) = Q_{\mathrm{reg}}(\Phi)$.

## Depends on

- [Weak converse for quantum capacity via regularized coherent information](quantum-capacity-converse-via-regularized-coherent-information.md)

## Proof depends on

- [Weak converse for quantum capacity via regularized coherent information](quantum-capacity-converse-via-regularized-coherent-information.md)
- [Typical subspace](../typical-subspace.md)
- [Uhlmann's theorem in local-unitary form for arbitrary bipartite vectors](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/uhlmann-local-unitary-attainment.md)
- [Gentle operator lemma and quantum packing lemma](gentle-operator-lemma-and-packing-lemma.md)

## Sources

- S. Lloyd, *Capacity of the noisy quantum channel*, Phys. Rev. A 55 (1997), 1613–1622. <https://doi.org/10.1103/PhysRevA.55.1613>
- I. Devetak, *The private classical capacity and quantum capacity of a quantum channel*, IEEE Trans. Inform. Theory 51 (2005), 44–55, Theorem 1. <https://doi.org/10.1109/TIT.2004.839515>
- D. P. DiVincenzo, P. W. Shor and J. A. Smolin, *Quantum-channel capacity of very noisy channels*, Phys. Rev. A 57 (1998), 830–839. <https://doi.org/10.1103/PhysRevA.57.830>
- G. Smith and J. Yard, *Quantum communication with zero-capacity channels*, Science 321 (2008), 1812–1815. <https://doi.org/10.1126/science.1162242>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Theorems 8.55 and 8.63. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Theorem 24.3.1. <https://doi.org/10.1017/9781316809976>
