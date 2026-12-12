# Tomamichel–Colbeck–Renner: the fully quantum asymptotic equipartition property

Tomamichel, Colbeck and Renner proved that the smooth conditional min- and max-entropies of $n$ independent copies of a bipartite quantum state are, per copy, within an explicit term of order $1/\sqrt{n}$ of the conditional von Neumann entropy.

**Theorem (Tomamichel–Colbeck–Renner, 2009).** Let $\rho_{AB}$ be a state on a finite-dimensional bipartite system, let $\varepsilon \in (0, 1)$, and let $n$ be an integer with $n \ge \frac{8}{5} \log_2(2/\varepsilon^2)$. All logarithms are to base $2$. Let $H_{\min}(A|B)_\rho = -\log_2 \min\{\mathrm{tr}\, \sigma_B : \sigma_B \ge 0, \ \rho_{AB} \le I_A \otimes \sigma_B\}$ and $H_{\max}(A|B)_\rho = \max_{\sigma_B} \log_2 F(\rho_{AB}, I_A \otimes \sigma_B)^2$, the maximum over states $\sigma_B$, with $F(\rho, \sigma) = \|\sqrt{\rho}\sqrt{\sigma}\|_1$. Let $H_{\min}^{\varepsilon}$ and $H_{\max}^{\varepsilon}$ be their smoothings over the ball of subnormalized states within purified distance $\varepsilon$ of the given state. Put

$$
\eta = \sqrt{2^{-H_{\min}(A|B)_\rho}} + \sqrt{2^{H_{\max}(A|B)_\rho}} + 1, \qquad \delta(\varepsilon, \eta) = 4 \log_2(\eta) \sqrt{\log_2(2/\varepsilon^2)}.
$$

Then

$$
\frac{1}{n} H_{\min}^{\varepsilon}(A^n | B^n)_{\rho^{\otimes n}} \ge H(A|B)_\rho - \frac{\delta(\varepsilon, \eta)}{\sqrt{n}}, \qquad \frac{1}{n} H_{\max}^{\varepsilon}(A^n | B^n)_{\rho^{\otimes n}} \le H(A|B)_\rho + \frac{\delta(\varepsilon, \eta)}{\sqrt{n}},
$$

where $H(A|B)$ is the conditional von Neumann entropy. Combined with the converse inequalities proved in the paper, these bounds give the asymptotic equipartition property $\lim_{\varepsilon \to 0}\lim_{n \to \infty} \frac{1}{n} H_{\min}^{\varepsilon}(A^n|B^n)_{\rho^{\otimes n}} = \lim_{\varepsilon \to 0}\lim_{n \to \infty} \frac{1}{n} H_{\max}^{\varepsilon}(A^n|B^n)_{\rho^{\otimes n}} = H(A|B)_\rho$.

## Expansion

The smooth min-entropy is bounded below by a conditional Rényi entropy of order $\alpha \in (1, 2]$ minus a term $\log_2(2/\varepsilon^2)/(\alpha - 1)$. Rényi entropies are additive under tensor powers. A Taylor expansion around $\alpha = 1$ bounds the gap between the Rényi and von Neumann conditional entropies by $O(\alpha - 1)$, with a constant controlled by $\log_2 \eta$. Choosing $\alpha - 1$ proportional to $1/\sqrt{n}$ gives the min-entropy bound; the condition on $n$ keeps $\alpha$ in the admissible range. For the max-entropy bound, take a purification $\rho_{ABC}$. Duality $H^{\varepsilon}_{\max}(A^n|B^n) = -H^{\varepsilon}_{\min}(A^n|C^n)$ for $\rho_{ABC}^{\otimes n}$, with purified-distance smoothing, and $H(A|B) = -H(A|C)$ reduce it to the min-entropy bound for $\rho_{AC}$. The constant $\eta$ is unchanged because $H_{\min}(A|C) = -H_{\max}(A|B)$ and $H_{\max}(A|C) = -H_{\min}(A|B)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Smooth conditional min- and max-entropies of subnormalized states and the purified distance, with the generalized fidelity.
- Conditional Rényi entropies, their additivity under tensor powers, and their continuity and Taylor expansion in the order near $1$.
- Duality between (smooth) min- and max-entropies for pure tripartite states.

## Depends on

- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../classical-quantum-information/von-neumann-entropy-properties.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)

## Proof depends on

- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../classical-quantum-information/von-neumann-entropy-properties.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Uhlmann's theorem](../../quantum-states-distances-and-entropy/uhlmann-s-theorem.md)

## Sources

- M. Tomamichel, R. Colbeck and R. Renner, “A Fully Quantum Asymptotic Equipartition Property”, *IEEE Transactions on Information Theory* 55(12) (2009), 5840–5847, [doi:10.1109/tit.2009.2032797](https://doi.org/10.1109/tit.2009.2032797) (Theorem 9, the finite-$n$ bounds with $\delta(\varepsilon, \eta)$ and the range of $n$, and its asymptotic corollary).
