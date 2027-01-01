# Finitely many bounded bisimilarity types

Let $A$ be a finite set of agents, $\Pi$ a finite set of atoms and $n \in \mathbb N$. There are finitely many formulas $\varphi_0, \dots, \varphi_k$ of the epistemic language EL of the [announcement logics](../epistemic-logic-model-change-and-belief-revision/epistemic-logic/quantified-public-announcement-logics.md) such that, in every [epistemic model](../epistemic-logic-model-change-and-belief-revision/epistemic-logic/model.md) $M$, for all worlds $u, v$ of $M$:

1. some $\varphi_i$ holds at $u$; and
2. if some $\varphi_i$ holds at both $u$ and $v$, then $v \in \|u\|^\Pi_n$, the class of $u$ under [$n$-$\Pi$-bisimilarity](bounded-bisimilarity.md).

## Depends on

- [Bounded bisimilarity of worlds](bounded-bisimilarity.md)
- [Epistemic models](../epistemic-logic-model-change-and-belief-revision/epistemic-logic/model.md)
- [Arbitrary, group and coalition announcement logics](../epistemic-logic-model-change-and-belief-revision/epistemic-logic/quantified-public-announcement-logics.md)

## Proof depends on

- [Characteristic formulas of bounded bisimilarity](characteristic-formula-of-bounded-bisimilarity.md)

## Proof sketch

The formulas $\varphi^t_n$ built in the proof of the characteristic-formula lemma range, up to equivalence, over a finite set that depends only on $A$, $\Pi$ and $n$; list them.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §4, Corollary 4.3 and the sentence before it, p. 14.
