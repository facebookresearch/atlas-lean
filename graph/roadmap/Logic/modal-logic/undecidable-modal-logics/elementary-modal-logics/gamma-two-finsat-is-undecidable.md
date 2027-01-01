# Finite global satisfiability over Γ₂ is undecidable

**Corollary (Michaliszyn, Otop and Witkowski).** The finite global satisfiability problem $\mathcal K_{\Gamma_2}$-FINSAT for unimodal formulas is undecidable, with the universal frame sentence $\Gamma_2$ fixed.

## Depends on

- [The universal frame sentence Γ₂](gamma-two-frame-condition.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The square-torus domino problem is undecidable](square-torus-domino-problem-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [The modal grid-label formula τ₂](tau-two-grid-label-formula.md)
- [The domino formula of a domino system](../universal-grid-frame-condition/domino-formula-of-a-domino-system.md)
- [The degree-guarded grid sentence Γ](../universal-grid-frame-condition/degree-guarded-grid-sentence.md)
- [The modal grid formula τ](../universal-grid-frame-condition/modal-grid-formula-tau.md)
- [A domino system tiles some square torus exactly when τ and its domino formula are finitely globally satisfiable over Γ](../universal-grid-frame-condition/torus-tilings-and-finite-global-models-over-gamma.md)
- [Modal formulas](../../kripke-semantics/formula.md)

## Proof sketch

A computable many-one reduction from the square-torus domino problem to $\mathcal K_{\Gamma_2}$-FINSAT would transfer undecidability to $\mathcal K_{\Gamma_2}$-FINSAT.

## Expansion

The remaining proof prerequisite is the finite-model reduction from the square-torus domino problem to $\mathcal K_{\Gamma_2}$-FINSAT along the approach of §5.2 (Lemma 9, pp. 150–152, and Corollary 10, p. 152). An expansion gives a computable map from encoded finite domino systems to unimodal formulas and proves that its output is globally satisfiable on a nonempty finite frame satisfying $\Gamma_2$ if and only if the input system tiles some square torus.

For a [domino system](square-torus-domino-tiling.md) $\mathcal D = (D, D_H, D_V)$ the map gives the [modal formula](../../kripke-semantics/formula.md) $\widehat\tau_2 \wedge \lambda^{\mathcal D}$. Here $\widehat\tau_2$ is the conjunction of the [grid-label formula](tau-two-grid-label-formula.md) $\tau_2$ and the clauses that $G^\ell_{ij}$ is followed by $B_{ij}$ for $i, j \in \{0, 1, 2\}$ and $\ell \in \{3, 4, 5\}$. The formula $\lambda^{\mathcal D}$ is the [domino formula](../universal-grid-frame-condition/domino-formula-of-a-domino-system.md) of $\mathcal D$, whose letters $P_d$, $d \in D$, are chosen distinct from all letters of $\tau_2$ (Michaliszyn, Otop and Witkowski, 2012, Section 3, p. 146). Two details of these formulas matter:

- The clauses for $\ell \in \{3, 4, 5\}$ are added here; the source prints this clause of $\tau_2$ for $\ell \in \{0, 1, 2\}$ only. With $\tau_2$ alone the map would accept every input. A frame with one world and no edge satisfies $\Gamma_2$, and if $G^3_{00}$ is the only letter true at this world, then $\tau_2 \wedge \lambda^{\mathcal D}$ holds there for every $\mathcal D$.
- The formula $\lambda^{\mathcal D}$ asks for exactly one letter $P_d$ at every world with a letter $P_{ij}$. With the same conditions $\lambda^H_{ij}$ and $\lambda^V_{ij}$ it would not be enough to ask for at least one. Let the pieces be the six permutations of $\{1, 2, 3\}$, let $a$ and $b$ be two of them with $ab \ne ba$, and let $D_H$ consist of the pairs $(g, ga)$ and $D_V$ of the pairs $(g, gb)$. This system tiles no torus, since a piece $g$ forces both $gab$ and $gba$ at the place diagonally above it. But if every world with a letter $P_{ij}$ carries all six letters $P_d$, then all conditions $\lambda^H_{ij}$ and $\lambda^V_{ij}$ hold.

The steps are:

- Prove that if $\mathcal D$ tiles $\mathbb Z_m \times \mathbb Z_m$ for some $m \ge 1$, then $\widehat\tau_2 \wedge \lambda^{\mathcal D}$ has a finite model whose frame satisfies $\Gamma_2$ (after Michaliszyn, Otop and Witkowski, 2012, Lemma 9 and its proof, pp. 150–152, for $\tau_2$). Repeat the tiling on the torus of side $3m$, so that the indices $i$ and $j$ can be read modulo $3$, and put one world for each letter with these indices at every place. Give each world exactly the successors that its clause names, but let the worlds with a letter $B_{ij}$ see all worlds. Only these worlds have seven or more successors, and the [grid clause](degree-guarded-frame-clauses.md) $G$ of $\Gamma_2$ has to be checked only for worlds $x$ with a letter $P_{ij}$.
- Prove that every finite model of $\Gamma_2$ and $\widehat\tau_2 \wedge \lambda^{\mathcal D}$ contains, as a substructure, a finite nonempty model of $\Gamma$ and $\tau \wedge \lambda^{\mathcal D}$, where $\Gamma$ is the [degree-guarded grid sentence](../universal-grid-frame-condition/degree-guarded-grid-sentence.md) of Michaliszyn and Otop and $\tau$ is its [grid formula](../universal-grid-frame-condition/modal-grid-formula-tau.md) (after Michaliszyn, Otop and Witkowski, 2012, Section 3, pp. 145–146, and proof of Lemma 9, p. 152, for $\tau_2$). From every world at most two steps lead to a world with a letter $P_{ij}$; this uses the added clauses. From there a path leads through $A_{ij}$ and $F_{ij}$ to a world with the letter $B_{ij}$. A path that goes on alternately through $G^0_{ij}$ and $B_{ij}$ returns to one of its worlds with the letter $B_{ij}$, since the model is finite. This world has at least seven successors, so by the transitivity clause $T$ it sees itself, and hence $G$ holds for all worlds of the model. Now keep only the worlds with a letter $P_{ij}$, $A_{ij}$ or $E^k_{ij}$. They keep all successors that $\tau$ asks for. A world $z$ that is reached from $x$ in two steps among them never carries a letter that a successor of $x$ may have. So $xRz$ fails, and $G$ becomes the clause of $\Gamma$.
- Use that $\mathcal D$ tiles $\mathbb Z_m \times \mathbb Z_m$ for some $m \ge 1$ if $\tau \wedge \lambda^{\mathcal D}$ has a finite model whose frame satisfies $\Gamma$: this is one direction of the [equivalence for square tori and finite models over Γ](../universal-grid-frame-condition/torus-tilings-and-finite-global-models-over-gamma.md) (stated without proof in Michaliszyn, Otop and Witkowski, 2012, Section 3, p. 146).

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>: §5.2, Corollary 10 (p. 152), using Lemma 9 (pp. 150–152) and Theorem 4(ii) (§2.1, p. 144).
- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, read in the published EPTCS version, arXiv:1210.2481v1 (EPTCS 96, pp. 141–154; 14 pages, SHA-256 b18ce73e38c3fe83ed311a1d612cebca2cf507ffb32c4d1977646872575d1b07): Section 3, p. 146, and Lemma 9 with its proof, pp. 150–152, for the three steps.
