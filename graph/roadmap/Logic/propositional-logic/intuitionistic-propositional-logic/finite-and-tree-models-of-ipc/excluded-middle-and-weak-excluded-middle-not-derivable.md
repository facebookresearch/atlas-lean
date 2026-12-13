# Excluded middle and weak excluded middle are not derivable in IPC

For a propositional variable $P$, neither $P \vee \neg P$ nor $\neg P \vee \neg\neg P$ is derivable from the empty context in [natural deduction for IPC](../natural-deduction-for-intuitionistic-propositional-logic.md), where $\neg\psi$ stands for $\psi \to \bot$.

**Proof.** In the [Kripke model](../kripke-models-for-ipc.md) with states $k$, $k'$ and $k''$, ordered by $k < k'$ and $k < k''$ alone, in which $P$ is forced only at $k'$, the root $k$ forces neither formula; by [Kripke soundness](../kripke-soundness-of-ipc.md), neither is derivable.

## Depends on

- [Natural deduction for intuitionistic propositional logic](../natural-deduction-for-intuitionistic-propositional-logic.md)

## Proof depends on

- [Kripke models for intuitionistic propositional logic](../kripke-models-for-ipc.md)
- [Kripke soundness of intuitionistic propositional logic](../kripke-soundness-of-ipc.md)

## Sources

- J. Moschovakis, “Intuitionistic Logic”, *The Stanford Encyclopedia of Philosophy* (Summer 2024 Edition), E. N. Zalta and U. Nodelman (eds.), <https://plato.stanford.edu/archives/sum2024/entries/logic-intuitionistic/> (substantive revision of 16 December 2022), Section 5.1, the example in the paragraph that begins “Propositional Kripke semantics is particularly simple”: the three-state model and the two formulas it shows unprovable in IPC.
