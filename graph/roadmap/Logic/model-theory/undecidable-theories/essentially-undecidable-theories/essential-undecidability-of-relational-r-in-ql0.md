# Essential undecidability of relational Robinson arithmetic in QL0

For a set $T$ of formulas in the language of $\mathrm{QL}_0$, let $C(T)$ be the set of formulas $\psi$ with $T\vdash_{\mathrm{QL}_0}\psi$. The theory $T$ is $\Sigma_1$-consistent if there is no $\Sigma_1$ formula $\varphi$, with or without free variables, for which both $\varphi$ and $\neg\varphi$ belong to $C(T)$. The theory is decidable if membership in $C(T)$ is computable under a fixed effective coding of formulas. A theory $T$ strengthens $U$ if $U\subseteq C(T)$; literal inclusion of axiom sets is not required.

The relational Robinson theory $\mathrm R^{\sim}$ is essentially undecidable in $\mathrm{QL}_0$: it is $\Sigma_1$-consistent, and for every $\Sigma_1$-consistent theory $T$ in the same language such that $\mathrm R^{\sim}\subseteq C(T)$, the set $C(T)$ is not decidable.

## Depends on

- [Relational Robinson arithmetic over QL0](relational-robinson-arithmetic-over-ql0.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Standard-model soundness and bounded numerical completeness for relational Robinson arithmetic](relational-robinson-standard-model-agreement.md)
- [Relational Sigma-1 definitions and strong separation of enumerable pairs](relational-robinson-strong-separation.md)
- [Existence of a recursively inseparable enumerable pair](recursively-inseparable-enumerable-pairs.md)

## Sources

- Guillermo Badia, Petr Cintula, Petr Hájek, and Andrew Tedder, "How Much Propositional Logic Suffices for Rosser’s Essential Undecidability Theorem?", arXiv:2006.12275v1, <https://arxiv.org/abs/2006.12275v1>, Section 2 (the conventions preceding Definition 2.1 and Definition 2.1) and Section 4, Theorem 6.
