# Finite rooted trees suffice for IPC formulas in ∧, ∨, → and ¬

Let $\varphi$ be a formula built from propositional variables with $\wedge$, $\vee$, $\to$ and $\neg$, where $\neg\psi$ stands for $\psi \to \bot$ as in [natural deduction for IPC](../natural-deduction-for-intuitionistic-propositional-logic.md). Then $\vdash \varphi$, that is, $\varphi$ is derivable from the empty context, if and only if $r \Vdash \varphi$ for every [Kripke model](../kripke-models-for-ipc.md) $(C, \le, \Vdash)$ such that

- the set $C$ of states is finite;
- $(C, \le)$ is a [tree](../../../../../SetTheory/infinitary-combinatorics/aronszajn-suslin-and-special-trees/trees-in-set-theory/tree-set-theory.md): for every state $c$, the states $c'$ with $c' < c$ form a chain (as $C$ is finite, $<$ is well-founded);
- $C$ has a least element $r$, the root.

## Depends on

- [Natural deduction for intuitionistic propositional logic](../natural-deduction-for-intuitionistic-propositional-logic.md)
- [Kripke models for intuitionistic propositional logic](../kripke-models-for-ipc.md)
- [Tree (set theory)](../../../../../SetTheory/infinitary-combinatorics/aronszajn-suslin-and-special-trees/trees-in-set-theory/tree-set-theory.md)

## Proof depends on

- [Kripke soundness of intuitionistic propositional logic](../kripke-soundness-of-ipc.md)
- [Finite model property of intuitionistic propositional logic](ipc-has-the-finite-model-property.md)
- [Forcing is unchanged in generated submodels](generated-submodels-preserve-forcing.md)
- [P-morphisms of Kripke models preserve forcing](p-morphisms-preserve-forcing.md)

## Expansion

The direction from forcing to derivability also needs a step that no page states: the unravelling of a finite Kripke model with a least state into a Kripke model on a finite tree, together with a p-morphism from the tree model onto the given model that sends the root of the tree to the least state. N. Bezhanishvili's thesis says that the theorem follows by filtration and unravelling (Section 2.1.2, p. 17) and refers for the proof to A. Chagrov and M. Zakharyaschev, *Modal Logic*, Oxford University Press, 1997, Corollary 2.33, which was not read for this page. A good expansion adds a page for the unravelling, on a settled source that proves it, and lists it under `## Proof depends on`.

## Sources

- J. Moschovakis, *Intuitionistic Logic*, *The Stanford Encyclopedia of Philosophy* (Summer 2024 Edition), E. N. Zalta and U. Nodelman (eds.), <https://plato.stanford.edu/archives/sum2024/entries/logic-intuitionistic/> (substantive revision of 16 December 2022), Section 5.1, the paragraph on propositional Kripke semantics: the statement. Section 2.1 gives the propositional language, built from proposition letters with $\wedge$, $\vee$, $\to$ and $\neg$, and Section 2.2 relates the Hilbert-style system to natural deduction.
- N. Bezhanishvili, *Lattices of intermediate and cylindric modal logics*, PhD thesis, University of Amsterdam, ILLC Dissertation Series DS-2006-02, 2006, Section 2.1.2, p. 17: the definition of a finite tree, a finite rooted Kripke frame in which the set of predecessors of each point is a chain, and Theorem 2.1.17, by which IPC is exactly the set of formulas valid in every finite tree (Definition 2.1.10, p. 15), which the text before it says follows by filtration and unravelling.
