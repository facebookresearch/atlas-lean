# P-morphisms of Kripke models preserve forcing

Let $\mathcal{C} = (C, \le, \Vdash)$ and $\mathcal{C}' = (C', \le', \Vdash')$ be [Kripke models](../kripke-models-for-ipc.md), and let $f : C \to C'$ be a p-morphism from $\mathcal{C}$ to $\mathcal{C}'$, that is, a [bounded morphism](../../../../modal-logic/kripke-semantics/bounded-morphism.md) for the accessibility relations $\le$ and $\le'$ and the forcing of propositional variables:

- if $c_1 \le c_2$, then $f(c_1) \le' f(c_2)$;
- if $f(c) \le' d$, then $d = f(c'')$ for some $c'' \in C$ with $c \le c''$;
- $c \Vdash p$ if and only if $f(c) \Vdash' p$, for every $c \in C$ and every propositional variable $p$.

Then for every formula $\varphi$ of [IPC](../natural-deduction-for-intuitionistic-propositional-logic.md) and every $c \in C$, $c \Vdash \varphi$ if and only if $f(c) \Vdash' \varphi$.

## Depends on

- [Kripke models for intuitionistic propositional logic](../kripke-models-for-ipc.md)
- [Bounded morphism](../../../../modal-logic/kripke-semantics/bounded-morphism.md)
- [Natural deduction for intuitionistic propositional logic](../natural-deduction-for-intuitionistic-propositional-logic.md)

## Sources

- N. Bezhanishvili and D. de Jongh, *Intuitionistic Logic*, lecture notes, ILLC Prepublication Series PP-2006-25, Institute for Logic, Language and Computation, University of Amsterdam, 2006, <https://eprints.illc.uva.nl/id/eprint/200/>, Section 3.3, p. 17: Definition 8, part 2 (p-morphisms of frames and of models), and Theorem 9, part 2.
