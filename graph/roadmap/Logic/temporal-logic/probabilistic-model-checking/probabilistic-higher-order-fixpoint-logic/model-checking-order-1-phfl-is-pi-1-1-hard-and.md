# Model checking order-1 PHFL is Π¹₁-hard and Σ¹₁-hard

With fixpoint alternation, model checking finite Markov chains against order-1 PHFL formulas is both Π¹₁-hard and Σ¹₁-hard, hence not in the arithmetical hierarchy.

**Theorem (Mitani, Kobayashi and Tsukada).** The model-checking problem for order-1 [PHFL](probabilistic-higher-order-fixpoint-logic.md) over finite Markov chains, given a finite Markov chain $M$ and a closed order-1 formula $\varphi$ of type $\mathrm{Prop}$, decide whether $M \models \varphi$, is $\Pi^1_1$-hard and $\Sigma^1_1$-hard.

## Depends on


- [Probabilistic higher-order fixpoint logic](probabilistic-higher-order-fixpoint-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Order](order.md)
- [Problem](problem.md)

## Proof depends on


- [Four-state Markov chain for the PHFL arithmetic encoding](phfl-arithmetic-chain.md)
- [The initial-state atom encodes zero](phfl-arithmetic-zero.md)
- [The PHFL successor formula preserves the number encoding](phfl-arithmetic-successor.md)
- [The PHFL comparison formula tests natural-number order](phfl-arithmetic-comparison.md)

## Expansion

The [four-state chain](phfl-arithmetic-chain.md) is independent of the input formula. On it, the two distinguished coordinates encode a natural number $n$ as $(2^{-n},1-2^{-n})$, with separate calculations for [zero](phfl-arithmetic-zero.md), [successor](phfl-arithmetic-successor.md), and [comparison](phfl-arithmetic-comparison.md).

The reduction also requires the syntax, typing, order, semantics, and validity problem of higher-order fixpoint arithmetic. Its first-order basis is Lubarsky’s $\mu$-arithmetic, with zero, successor, comparison, and least and greatest fixpoints of predicates on natural numbers; the higher-order language has typed $\lambda$-abstraction and application. The remaining translation steps are the full recursive definition of $\mathrm{tr}$ and its typing lemma (Lemma 4.7), the typed relation comparing arithmetic and PHFL denotations, and the proof that this relation is preserved, including the fixpoint cases (Theorem 4.8 and Appendix A.1). Corollary 4.9 then gives the effective, order-preserving reduction on closed formulas $\varphi$ of type $\Omega$: $\varphi$ is true exactly when $M_*\models\mathrm{tr}(\varphi)$.

Theorem 4.5 supplies the separate $\Pi^1_1$- and $\Sigma^1_1$-hardness claims for first-order fixpoint arithmetic validity. Its justification invokes Harel’s $\Pi^1_1$-completeness theorem for fair termination of programs and the reduction of fair termination to first-order fixpoint arithmetic validity; neither result is established by the encoding pages. The analytical hierarchy, the classes $\Pi^1_1$ and $\Sigma^1_1$, and the computable reductions defining their hardness remain prerequisites for the target statement. Lubarsky’s $\Delta^1_2$ upper bound for $\mu$-arithmetic-definable predicates on natural numbers (Remark 4.6) is a separate result and does not give an upper bound for PHFL model checking.

## Sources

- Y. Mitani, N. Kobayashi and T. Tsukada, "A Probabilistic Higher-order Fixpoint Logic", *Logical Methods in Computer Science* 17(4), 2021, paper 15, pp. 15:1–15:36, <https://doi.org/10.46298/lmcs-17(4:15)2021>; numbers from arXiv:2011.14303v4, <https://arxiv.org/abs/2011.14303v4>: Section 4: Theorem 4.1, Theorem 4.5, Remark 4.6 and Corollary 4.9.
