# Adding a negation fixpoint to a complete NM-chain preserves validity of translated formulas

Let $\mathcal{B}$ be an NM-chain with universe $B$ and strong negation $n$, as on [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md), that is a [complete lattice](../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md) under its order and has no negation fixpoint, so that every element $x$ of $B$ is *positive* ($x > n(x)$) or *negative* ($x < n(x)$). Let $\mathcal{B}^f$, its version with negation fixpoint $f$, be the NM-chain whose universe is $B \cup \{f\}$ for a new element $f$, ordered as $\mathcal{B}$ with $y < f < x$ for every negative $y$ and every positive $x$ of $\mathcal{B}$, whose strong negation extends $n$ by $n(f) = f$, and whose operations are those of an NM-chain with this strong negation. Then for every formula $\varphi$ without $\exists$, with [squaring translation](squaring-translation.md) $\varphi^*$,

$$
\mathcal{B} \models \varphi^* \quad \text{if and only if} \quad \mathcal{B}^f \models \varphi^*,
$$

where $\mathcal{C} \models \psi$ means that $\psi$ takes the value $1$ in every safe $\mathcal{C}$-model under every evaluation of the variables.

## Remarks

The source's claims beyond the statement above. The source states the equivalence as part 2 of its Theorem 15, where it calls $\mathcal{B}^f$ the version of $\mathcal{B}$ with negation fixpoint $f$ and does not describe it further (p. 18). The page spells out $\mathcal{B}^f$ as above, and states the result for the formulas without $\exists$, for which the source's Definition 2 defines $\varphi^*$.

## Depends on

- [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)
- [The squaring translation of formulas without existential quantifiers](squaring-translation.md)

## Proof depends on

- [Validity of a translated formula is decided by the models whose atomic values are positive or 0](translated-validity-from-positive-models.md)

## Sources

- M. Bianchi, "First-order nilpotent minimum logics: first steps", *Archive for Mathematical Logic* 52(3–4):295–316, 2013, doi:10.1007/s00153-012-0317-4; read as arXiv:1103.6025v2, <https://arxiv.org/abs/1103.6025v2>, whose page numbers are cited: Section 2.2, p. 5 (negation fixpoints, positive and negative elements), and Theorem 15 (2) with its proof, pp. 18–19.
