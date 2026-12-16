# Entanglement cost equals regularized entanglement of formation

For every bipartite density operator $\rho$ on $\mathcal{H}_A \otimes \mathcal{H}_B$, the asymptotic LOCC entanglement cost equals the regularized entanglement of formation: $E_C(\rho) = E_F^\infty(\rho) = \lim_{n \to \infty} \frac{1}{n} E_F(\rho^{\otimes n})$, where $E_F(\rho) = \inf_{\{p_k, |\psi_k\rangle\}} \sum_k p_k S(\operatorname{Tr}_B|\psi_k\rangle\langle\psi_k|)$.

Let $\mathcal{H}_A, \mathcal{H}_B$ be finite-dimensional complex Hilbert spaces of positive dimensions and let $\rho$ be a density operator on $\mathcal{H}_A \otimes \mathcal{H}_B$. The *entanglement of formation* (Bennett–DiVincenzo–Smolin–Wootters 1996) is the convex roof $E_F(\rho) = \inf_{\{p_k, |\psi_k\rangle\}} \sum_k p_k S(\operatorname{Tr}_B|\psi_k\rangle\langle\psi_k|)$ over finite pure-state decompositions $\rho = \sum_k p_k |\psi_k\rangle\langle\psi_k|$. Because $E_F$ is subadditive under tensor products ($E_F(\rho^{\otimes(n+m)}) \le E_F(\rho^{\otimes n}) + E_F(\rho^{\otimes m})$), Fekete's lemma guarantees existence of the regularized limit $E_F^\infty(\rho) = \lim_{n \to \infty} \frac{1}{n} E_F(\rho^{\otimes n})$.

(Hayden–Horodecki–Terhal 2001, Theorem 1)

$$
E_C(\rho) = E_F^\infty(\rho) = \lim_{n \to \infty} \frac{1}{n}\, E_F\bigl(\rho^{\otimes n}\bigr).
$$

Because $E_F$ is not generally additive—its additivity is equivalent to additivity of the Holevo capacity (Shor 2004), which Hastings (2009) disproved—the regularization in $E_C(\rho) = E_F^\infty(\rho)$ cannot in general be dropped, although it collapses to $E_C(|\psi\rangle\langle\psi|) = S(\rho_A^\psi)$ for every pure state.

## Expansion

This is an asymptotic operational identity; a complete proof decomposes into the following planned leaves:

- **Asymptotic continuity of entanglement of formation:** Prove Nielsen's / Winter's tight continuity bound $|E_F(\rho) - E_F(\sigma)| \le \sqrt{\varepsilon} \log_2 \min(d_A, d_B) + (1 + \sqrt{\varepsilon}) h_2(\frac{\sqrt{\varepsilon}}{1 + \sqrt{\varepsilon}})$ (Winter 2016, Corollary 4) using Uhlmann's theorem and Alicki–Fannes–Winter.
- **Direct dilution protocol ($E_C(\rho) \le E_F^\infty(\rho)$):** Given an optimal pure-state decomposition $\rho^{\otimes k} = \sum_j p_j |\psi_j\rangle\langle\psi_j|$, sample typical sequences of indices $j^m$ and apply pure-state BBPS dilution conditionally on each index sequence to prepare $\rho^{\otimes k m}$ at ebit rate $\frac{1}{k} E_F(\rho^{\otimes k}) + o(1)$.
- **Converse ($E_C(\rho) \ge E_F^\infty(\rho)$):** Combine LOCC monotonicity of $E_F$ ($E_F(\Gamma_n(\Phi_{K_n})) \le \log_2 K_n$) with asymptotic continuity of $E_F$ on $\Gamma_n(\Phi_{K_n}) \approx \rho^{\otimes n}$ to conclude $\lim_{n \to \infty} \frac{1}{n} E_F(\rho^{\otimes n}) \le R$.

## Depends on

- [Distillable entanglement, entanglement cost and extremal monotone bounds](distillable-entanglement-and-entanglement-cost.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Asymptotic reversibility of pure-state entanglement under LOCC (BBPS theorem)](asymptotic-reversibility-for-pure-bipartite-states.md)
- [Entanglement monotones, LOCC monotonicity and asymptotic continuity](entanglement-monotones-and-locc-monotonicity.md)
- [Alicki–Fannes–Winter tight continuity bound for conditional entropy](../entropic-inequalities-and-recovery/alicki-fannes-winter-continuity-bound.md)

## Sources

- P. M. Hayden, M. Horodecki and B. M. Terhal, *The asymptotic entanglement cost of preparing a quantum state*, J. Phys. A: Math. Gen. 34 (2001), 6891–6898, Theorem 1. <https://doi.org/10.1088/0305-4470/34/35/314>
- P. W. Shor, *Equivalence of additivity questions in quantum information theory*, Commun. Math. Phys. 246 (2004), 453–472, Theorem 1. <https://doi.org/10.1007/s00220-003-0981-7>
- M. B. Hastings, *Superadditivity of communication capacity using entangled inputs*, Nature Physics 5 (2009), 255–257. <https://doi.org/10.1038/nphys1224>
- A. Winter, *Tight uniform continuity bounds for quantum entropies*, Commun. Math. Phys. 347 (2016), 291–313, Corollary 4. <https://doi.org/10.1007/s00220-016-2609-8>
