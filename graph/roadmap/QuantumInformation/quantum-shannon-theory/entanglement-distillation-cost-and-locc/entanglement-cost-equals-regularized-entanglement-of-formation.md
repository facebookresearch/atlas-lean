# Entanglement cost equals regularized entanglement of formation

For every bipartite density operator $\rho$ on $\mathcal{H}_A \otimes \mathcal{H}_B$, the asymptotic LOCC entanglement cost equals the regularized entanglement of formation: $E_C(\rho) = E_F^\infty(\rho) = \lim_{n \to \infty} \frac{1}{n} E_F(\rho^{\otimes n})$, where $E_F(\rho) = \inf_{\{p_k, |\psi_k\rangle\}} \sum_k p_k S(\operatorname{Tr}_B|\psi_k\rangle\langle\psi_k|)$.

Let $\mathcal{H}_A, \mathcal{H}_B$ be finite-dimensional complex Hilbert spaces of positive dimensions and let $\rho$ be a density operator on $\mathcal{H}_A \otimes \mathcal{H}_B$. The *entanglement of formation* (Bennett–DiVincenzo–Smolin–Wootters 1996) is the convex roof $E_F(\rho) = \inf_{\{p_k, |\psi_k\rangle\}} \sum_k p_k S(\operatorname{Tr}_B|\psi_k\rangle\langle\psi_k|)$ over finite pure-state decompositions $\rho = \sum_k p_k |\psi_k\rangle\langle\psi_k|$. Because $E_F$ is subadditive under tensor products ($E_F(\rho^{\otimes(n+m)}) \le E_F(\rho^{\otimes n}) + E_F(\rho^{\otimes m})$), Fekete's lemma guarantees existence of the regularized limit $E_F^\infty(\rho) = \lim_{n \to \infty} \frac{1}{n} E_F(\rho^{\otimes n})$.

(Hayden–Horodecki–Terhal 2001, Theorem 1)

$$
E_C(\rho) = E_F^\infty(\rho) = \lim_{n \to \infty} \frac{1}{n}\, E_F\bigl(\rho^{\otimes n}\bigr).
$$

Because $E_F$ is not generally additive—its additivity is equivalent to additivity of the Holevo capacity (Shor 2004), which Hastings (2009) disproved—the regularization in $E_C(\rho) = E_F^\infty(\rho)$ cannot in general be dropped, although it collapses to $E_C(|\psi\rangle\langle\psi|) = S(\rho_A^\psi)$ for every pure state.

## Expansion

The proof of Hayden–Horodecki–Terhal (2001), Theorem 1, decomposes into the following results from Section 2 of the authors' open copy, arXiv:quant-ph/0008134:

- [Tensor-power additivity of entanglement cost](tensor-power-additivity-of-entanglement-cost.md): Lemma 1. Its proof uses the assertion that the set of LOCC operations is closed, an arbitrarily-large-block argument, and preservation of the approximation error when subsystems are discarded. These steps require separate results.
- [Entanglement of formation bounds entanglement cost](entanglement-of-formation-bounds-entanglement-cost.md): Lemma 2 and the regularized bound immediately following it. Its proof uses BBPS pure-state dilution, the asymptotic equipartition theorem, joint concavity of square-root fidelity, preparation of convex combinations from the same EPR pairs, and the triangle inequality for the Bures distance. The steps without linked result pages remain open.
- [Regularized entanglement of formation is bounded by entanglement cost](regularized-entanglement-of-formation-is-bounded-by-entanglement-cost.md): Lemma 3. Its proof uses Lemma 1's arbitrarily-large-block argument, LOCC monotonicity of entanglement of formation, and Nielsen's continuity bound from Section 1. The specific monotonicity and continuity results and the strict rate inequality used in the source's contradiction argument require separate results or justification.

For this proof, entanglement cost uses singlet inputs and the Bures distance $D(\omega,\tau)=2\sqrt{1-F(\omega,\tau)}$, where $F(\omega,\tau)=\operatorname{Tr}\sqrt{\omega^{1/2}\tau\omega^{1/2}}$ is square-root fidelity for density operators $\omega,\tau$ on the same Hilbert space. Nielsen's bound is $|E_F(\omega)-E_F(\tau)|\leq 5D(\omega,\tau)\log_2\dim\mathcal H+2\eta(D(\omega,\tau))$, where $\omega,\tau$ are supported on $\mathcal H$ and $\eta(x)=-x\log_2x$, for sufficiently small positive distance (authors' open copy, Section 1). A result covering the zero-distance case is also required.

Finite optimal ensembles for tensor powers, the regularized limit used by the source, the singlet entanglement value, and the pure-state and zero-weight cases of the dilution construction also require proof coverage. The identity remains open until the proof dependencies of all three lemma pages are covered. The additivity discussion in the statement is outside this expansion.

## Depends on

- [Distillable entanglement, entanglement cost and extremal monotone bounds](distillable-entanglement-and-entanglement-cost.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

- [Local operations and classical communication (LOCC) and separable operations](local-operations-and-classical-communication-locc.md)

## Proof depends on

- [Asymptotic reversibility of pure-state entanglement under LOCC (BBPS theorem)](asymptotic-reversibility-for-pure-bipartite-states.md)
- [Entanglement monotones, LOCC monotonicity and asymptotic continuity](entanglement-monotones-and-locc-monotonicity.md)
- [Alicki–Fannes–Winter tight continuity bound for conditional entropy](../entropic-inequalities-and-recovery/alicki-fannes-winter-continuity-bound.md)

- [Tensor-power additivity of entanglement cost](tensor-power-additivity-of-entanglement-cost.md)
- [Entanglement of formation bounds entanglement cost](entanglement-of-formation-bounds-entanglement-cost.md)
- [Regularized entanglement of formation is bounded by entanglement cost](regularized-entanglement-of-formation-is-bounded-by-entanglement-cost.md)

## Sources

- P. M. Hayden, M. Horodecki and B. M. Terhal, *The asymptotic entanglement cost of preparing a quantum state*, J. Phys. A: Math. Gen. 34 (2001), 6891–6898, Theorem 1. <https://doi.org/10.1088/0305-4470/34/35/314>
- P. W. Shor, *Equivalence of additivity questions in quantum information theory*, Commun. Math. Phys. 246 (2004), 453–472, Theorem 1. <https://doi.org/10.1007/s00220-003-0981-7>
- M. B. Hastings, *Superadditivity of communication capacity using entangled inputs*, Nature Physics 5 (2009), 255–257. <https://doi.org/10.1038/nphys1224>
- A. Winter, *Tight uniform continuity bounds for quantum entropies*, Commun. Math. Phys. 347 (2016), 291–313, Corollary 4. <https://doi.org/10.1007/s00220-016-2609-8>
