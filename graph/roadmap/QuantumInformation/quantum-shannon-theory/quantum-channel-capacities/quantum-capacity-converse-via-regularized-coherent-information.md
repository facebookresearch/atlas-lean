# Weak converse for quantum capacity via regularized coherent information

Every achievable quantum communication rate $R$ over a finite-dimensional quantum channel $\Phi$ satisfies $R \le \lim_{n \to \infty} \frac{1}{n} Q^{(1)}(\Phi^{\otimes n})$, where $Q^{(1)}(\Phi^{\otimes n}) = \sup_\rho I_c(\rho, \Phi^{\otimes n})$, establishing the converse half of the quantum capacity theorem.

Let $\Phi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ be a quantum channel between finite-dimensional complex Hilbert spaces of positive dimensions $d_A, d_B \ge 1$. Because $Q^{(1)}(\Phi^{\otimes(n+m)}) \ge Q^{(1)}(\Phi^{\otimes n}) + Q^{(1)}(\Phi^{\otimes m})$ (taking product inputs) and $0 \le Q^{(1)}(\Phi^{\otimes n}) \le n \log_2 d_A$, Fekete's lemma implies the *regularized coherent information*

$$
Q_{\mathrm{reg}}(\Phi) = \lim_{n \to \infty} \frac{1}{n}\, Q^{(1)}\bigl(\Phi^{\otimes n}\bigr) = \sup_{n \ge 1} \frac{1}{n}\, Q^{(1)}\bigl(\Phi^{\otimes n}\bigr)
$$

exists and is finite.

(Barnum–Nielsen–Schumacher 1998; Watrous 2018, Theorem 8.55; Wilde 2017, Section 24.5) Suppose a rate $R \ge 0$ is operationally achievable for quantum transmission over $\Phi$: for every $\varepsilon \in (0, 1)$ and all sufficiently large $n \ge 1$, there exist encoding and decoding channels $\Xi_E : \mathcal{L}(\mathbb{C}^M) \to \mathcal{L}(\mathcal{H}_A^{\otimes n})$ and $\Xi_D : \mathcal{L}(\mathcal{H}_B^{\otimes n}) \to \mathcal{L}(\mathbb{C}^M)$ with $M = 2^{\lfloor R n \rfloor}$ such that $\|\Xi_D \circ \Phi^{\otimes n} \circ \Xi_E - \mathrm{id}_{\mathbb{C}^M}\|_\diamond \le \varepsilon$. Then

$$
R \le Q_{\mathrm{reg}}(\Phi) = \lim_{n \to \infty} \frac{1}{n}\, Q^{(1)}\bigl(\Phi^{\otimes n}\bigr).
$$

## Proof sketch

Let $|\Phi_M\rangle = \frac{1}{\sqrt{M}}\sum_{j=1}^M |j\rangle_R \otimes |j\rangle_M$ be the maximally entangled state on $\mathbb{C}^M \otimes \mathbb{C}^M$. By definition of the diamond norm, the decoded state $\hat{\omega}_{RM} = (\mathrm{id}_R \otimes (\Xi_D \circ \Phi^{\otimes n} \circ \Xi_E))(|\Phi_M\rangle\langle\Phi_M|)$ satisfies $\frac{1}{2}\|\hat{\omega}_{RM} - |\Phi_M\rangle\langle\Phi_M|\|_1 \le \varepsilon / 2$. Since $-S(R|M)_{|\Phi_M\rangle\langle\Phi_M|} = \log_2 M = \lfloor R n \rfloor$, the Alicki–Fannes–Winter continuity bound yields

$$
\lfloor R n \rfloor \le -S(R|M)_{\hat{\omega}} + \varepsilon \lfloor R n \rfloor + (1 + \varepsilon/2)\, h_2\!\left(\frac{\varepsilon/2}{1 + \varepsilon/2}\right).
$$

Setting $\tau_{R B^n} = (\mathrm{id}_R \otimes (\Phi^{\otimes n} \circ \Xi_E))(|\Phi_M\rangle\langle\Phi_M|)$, data processing of coherent information under the post-processing decoder $\Xi_D$ gives $-S(R|M)_{\hat{\omega}} \le -S(R|B^n)_\tau$. Next, express the encoded bipartite state $(\mathrm{id}_R \otimes \Xi_E)(|\Phi_M\rangle\langle\Phi_M|)$ as a convex combination $\sum_k q_k |\psi_k\rangle\langle\psi_k|_{R A^n}$ of pure bipartite states (with $\rho_k = \operatorname{Tr}_R|\psi_k\rangle\langle\psi_k|_{R A^n}$); by concavity of conditional entropy (convexity of $-S(R|B^n)$),

$$
-S(R|B^n)_\tau \le \sum_k q_k\, I_c\bigl(\rho_k, \Phi^{\otimes n}\bigr) \le Q^{(1)}\bigl(\Phi^{\otimes n}\bigr).
$$

Dividing by $n$, letting $n \to \infty$, and then taking $\varepsilon \to 0^+$ yields $R \le Q_{\mathrm{reg}}(\Phi)$.

## Depends on

- [Operational classical and quantum capacities](../remaining-clauses-of-operational-capacity-definitions.md)
- [Complementary channel and coherent-information representation](coherent-information-and-complementary-channel.md)
- [Diamond norm (completely bounded trace norm) of linear superoperators](diamond-norm-of-linear-maps.md)

## Proof depends on

- [Quantum data-processing inequality for coherent information](data-processing-inequality-for-coherent-information.md)
- [Concavity of quantum conditional entropy](../entropic-inequalities-and-recovery/concavity-of-quantum-conditional-entropy.md)
- [Alicki–Fannes–Winter tight continuity bound for conditional entropy](../entropic-inequalities-and-recovery/alicki-fannes-winter-continuity-bound.md)
- [Bell basis and maximally entangled states](../../quantum-foundations/bell-basis-and-maximally-entangled-states.md)

## Sources

- H. Barnum, M. A. Nielsen and B. Schumacher, *Information transmission through a noisy quantum channel*, Phys. Rev. A 57 (1998), 4153–4175, Section IV. <https://doi.org/10.1103/PhysRevA.57.4153>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Theorem 8.55. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Section 24.5. <https://doi.org/10.1017/9781316809976>
