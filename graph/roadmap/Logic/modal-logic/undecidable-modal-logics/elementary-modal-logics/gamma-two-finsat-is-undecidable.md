# Finite global satisfiability over Γ₂ is undecidable

**Corollary (Michaliszyn, Otop and Witkowski).** The finite global satisfiability problem $\mathcal K_{\Gamma_2}$-FINSAT for unimodal formulas is undecidable, with the universal frame sentence $\Gamma_2$ fixed.

## Depends on

- [The universal frame sentence Γ₂](gamma-two-frame-condition.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A universal frame condition with undecidable global satisfiability and finite satisfiability](../a-universal-frame-condition-undecidable-globally.md)
- [The square-torus domino problem is undecidable](square-torus-domino-problem-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [The modal grid-label formula τ₂](tau-two-grid-label-formula.md)
- [Modal formulas](../../kripke-semantics/formula.md)

## Proof sketch

A computable many-one reduction from the square-torus domino problem to $\mathcal K_{\Gamma_2}$-FINSAT would transfer undecidability to $\mathcal K_{\Gamma_2}$-FINSAT.

## Expansion

- Define, for a domino system $\mathcal D = (D, D_H, D_V)$ with a fresh letter $P_d$ for each $d \in D$ and with the letters $P_{ij}$, $0 \le i, j \le 2$, of the [grid-label formula](tau-two-grid-label-formula.md) $\tau_2$, the [modal formula](../../kripke-semantics/formula.md) $\lambda_{\mathcal D} = \lambda_0 \wedge \bigwedge_{0 \le i, j \le 2} (\lambda^H_{ij} \wedge \lambda^V_{ij})$, where $\lambda_0$ says that every world satisfying some $P_{ij}$ satisfies some $P_d$, $\lambda^H_{ij} = \bigwedge_{d \in D} \big((P_d \wedge P_{ij}) \to \Box(P_{(i+1) \bmod 3,\, j} \to \bigvee_{(d, d') \in D_H} P_{d'})\big)$ and $\lambda^V_{ij}$ is defined likewise with $P_{i,\, (j+1) \bmod 3}$ and $D_V$ (Michaliszyn, Otop and Witkowski, 2012, Section 3, p. 146).
- Prove that if $\mathcal D$ tiles $\mathbb Z_m \times \mathbb Z_m$ for some $m$, then $\tau_2 \wedge \lambda_{\mathcal D}$, with $\tau_2$ the [grid-label formula](tau-two-grid-label-formula.md), has a finite model whose frame satisfies $\Gamma_2$ (Michaliszyn, Otop and Witkowski, 2012, Lemma 9 and its proof, pp. 150–152).
- Prove that every finite model of $\Gamma_2$ and $\tau_2 \wedge \lambda_{\mathcal D}$ contains, as a substructure, a finite model of $\Gamma$ and $\tau \wedge \lambda_{\mathcal D}$, where $\Gamma$ is the [universal frame condition](../a-universal-frame-condition-undecidable-globally.md) of Michaliszyn and Otop and $\tau$ is its grid formula (Michaliszyn, Otop and Witkowski, 2012, Section 3, pp. 145–146, and proof of Lemma 9, p. 152).
- Prove that if $\tau \wedge \lambda_{\mathcal D}$ has a finite model whose frame satisfies $\Gamma$, then $\mathcal D$ tiles $\mathbb Z_m \times \mathbb Z_m$ for some $m$ (stated without proof in Michaliszyn, Otop and Witkowski, 2012, Section 3, p. 146).

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>: §5.2, Corollary 10 (p. 152), using Lemma 9 (pp. 150–152) and Theorem 4(ii) (§2.1, p. 144).
- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, read in the published EPTCS version, arXiv:1210.2481v1 (EPTCS 96, pp. 141–154; 14 pages, SHA-256 b18ce73e38c3fe83ed311a1d612cebca2cf507ffb32c4d1977646872575d1b07): Section 3, p. 146, and Lemma 9 with its proof, pp. 150–152, for the three steps.
