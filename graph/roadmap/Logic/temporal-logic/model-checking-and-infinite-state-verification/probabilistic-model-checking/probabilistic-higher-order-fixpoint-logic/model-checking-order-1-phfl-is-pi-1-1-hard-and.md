# Model checking order-1 PHFL is Π¹₁-hard and Σ¹₁-hard

With fixpoint alternation, model checking finite Markov chains against order-1 PHFL formulas is both Π¹₁-hard and Σ¹₁-hard, hence not in the arithmetical hierarchy.

**Theorem (Mitani, Kobayashi and Tsukada).** The model-checking problem for order-1 [PHFL](probabilistic-higher-order-fixpoint-logic.md) over finite Markov chains, given a finite Markov chain $M$ and a closed order-1 formula $\varphi$ of type $\mathrm{Prop}$, decide whether $M \models \varphi$, is $\Pi^1_1$-hard and $\Sigma^1_1$-hard.

## Depends on

- [Probabilistic higher-order fixpoint logic](probabilistic-higher-order-fixpoint-logic.md)
- [Order](order.md), for order-1 formulas.
- [Problem](problem.md), for the relation $M \models \varphi$.
- [$\Pi^1_n$-hardness under injective reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-hard.md)
- [$\Sigma^1_n$-hardness under injective reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/is-analytical-sigma-hard.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Truth in fixpoint arithmetic is Π¹₁-hard and Σ¹₁-hard](truth-in-fixpoint-arithmetic-is-pi-one-one-and-sigma-one-one-hard.md)
- [Fixpoint arithmetic in order-1 PHFL over a four-state Markov chain](fixpoint-arithmetic-in-order-one-phfl.md)

## Sources

- Y. Mitani, N. Kobayashi and T. Tsukada, "A Probabilistic Higher-order Fixpoint Logic", *Logical Methods in Computer Science* 17(4), 2021, paper 15, pp. 15:1–15:36, <https://doi.org/10.46298/lmcs-17(4:15)2021>; numbers from arXiv:2011.14303v4, <https://arxiv.org/abs/2011.14303v4>: Section 4: Theorem 4.1, Theorem 4.5, Remark 4.6 and Corollary 4.9.
