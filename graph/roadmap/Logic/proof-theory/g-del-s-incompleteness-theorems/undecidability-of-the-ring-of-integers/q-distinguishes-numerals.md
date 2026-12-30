# Q proves the inequality of distinct numerals

Let $\mathbf Q$ be [Robinson's arithmetic with a defined order symbol](q-with-order.md), and let $\overline n$ denote the closed term obtained by applying successor $n$ times to $0$.

**Lemma.** The terms $(\overline n)_{n\in\mathbb N}$ form a [sequence of numerals](../../../model-theory/undecidable-theories/essentially-undecidable-theories/robinson-s-theory-r/sequence-of-numerals-of-a-theory.md) of $\mathbf Q$: for every $m,n\in\mathbb N$ with $m\ne n$, the theory [proves](../../../first-order-logic/first-order-natural-deduction/provable.md) $\overline m\ne\overline n$.

## Depends on

- [Robinson's arithmetic Q with a defined order symbol](q-with-order.md)
- [Sequence of numerals of a theory](../../../model-theory/undecidable-theories/essentially-undecidable-theories/robinson-s-theory-r/sequence-of-numerals-of-a-theory.md)
- [Provability from a set of formulas](../../../first-order-logic/first-order-natural-deduction/provable.md)

## Proof depends on

- [Symmetry of equality in natural deduction](../../../first-order-logic/first-order-natural-deduction/symm.md)

## Sources

- The Open Logic Project, *The Open Logic Text*, release `17052d6` (2026), CC BY 4.0: [axioms and numerals](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/representability-in-q/introduction.tex#L27-L44), lines 27–44; [lemma `lem:q-proves-neq` and proof](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/representability-in-q/basic-representable.tex#L73-L100), lines 73–100.
