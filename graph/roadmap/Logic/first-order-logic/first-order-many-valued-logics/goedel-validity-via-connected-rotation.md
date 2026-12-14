# A formula is valid in a complete Gödel chain if and only if its translation is valid in the connected rotation

Let $\mathcal{A}$ be a [Gödel chain](goedel-chains.md) and $\mathcal{A}_{\mathrm{NM}}$ its [connected rotation](connected-rotation-of-a-goedel-chain.md). Then for every formula $\varphi$ without $\exists$, with [squaring translation](squaring-translation.md) $\varphi^*$,

$$
\mathcal{A} \models \varphi \quad \text{if and only if} \quad \mathcal{A}_{\mathrm{NM}} \models \varphi^*,
$$

that is, $\varphi \in \mathrm{TAUT}_{\mathcal{A}}\forall$ if and only if $\varphi^* \in \mathrm{TAUT}_{\mathcal{A}_{\mathrm{NM}}}\forall$, with the sets of first-order tautologies defined on [Gödel chains](goedel-chains.md) and on [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md).

The page assumes that $\mathcal{A}$ is a [complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md) under its order.

## Remarks

The source states: "**Corollary 5.** Let $\varphi$ be a formula, $\mathcal{A}$ be a Gödel chain. We have that $\mathcal{A} \models \varphi$ iff $\mathcal{A}_{\mathrm{NM}} \models \varphi^*$." (p. 19), with the proof "An easy consequence of Theorems 15 and 16." (p. 20), and notes that "if $\mathbf{A}$ is a standard algebra or has a lattice-reduct that is a complete lattice, then each $\mathbf{A}$-model is safe" (p. 9). The page adds the assumption that $\mathcal{A}$ is complete, and states the result for the formulas without $\exists$, for which the source's Definition 2 defines $\varphi^*$.

## Depends on

- [Gödel chains](goedel-chains.md)
- [Connected rotation of a Gödel chain](connected-rotation-of-a-goedel-chain.md)
- [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md)
- [The squaring translation of formulas without existential quantifiers](squaring-translation.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md)

## Proof depends on

- [Validity of a translated formula is decided by the models whose atomic values are positive or 0](translated-validity-from-positive-models.md)
- [The value of a formula in a Gödel chain is the value of its translation in the connected rotation](rotation-transfers-values-of-translations.md)
- [A Gödel chain is complete if and only if its connected rotation is](connected-rotation-preserves-completeness.md)

## Sources

- M. Bianchi, "First-order nilpotent minimum logics: first steps", *Archive for Mathematical Logic* 52(3–4):295–316, 2013, doi:10.1007/s00153-012-0317-4; read as arXiv:1103.6025v2, <https://arxiv.org/abs/1103.6025v2>, whose page numbers are cited: Section 2.3, p. 9 (safety of models over complete chains), Remark 2, p. 7, Theorems 15 and 16, pp. 18–19, and Corollary 5 with its proof, pp. 19–20.
