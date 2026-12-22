# Lindström's theorem: first-order logic is the maximal compact logic with the Löwenheim–Skolem property

First-order logic is characterized abstractly as the strongest regular logic that simultaneously satisfies countable compactness and the downward Löwenheim–Skolem property.

**Theorem (Lindström, 1969; Ebbinghaus, Flum, and Thomas, 1994, Chapter XIII, Section 1).** Let $\mathcal{L}$ be a *regular abstract logic* over first-order vocabularies (meaning that for every vocabulary $\tau$, $\mathcal{L}[\tau]$ is a class of sentences equipped with a satisfaction relation $\models_{\mathcal{L}}$ between $\tau$-structures and $\mathcal{L}[\tau]$-sentences satisfying: (1) *isomorphism invariance*; (2) *reduct property*: if $\tau \subseteq \tau'$, then $\mathcal{L}[\tau] \subseteq \mathcal{L}[\tau']$ and satisfaction of $\varphi \in \mathcal{L}[\tau]$ depends only on the $\tau$-reduct; (3) *finite occurrence*: every sentence uses only finitely many symbols; and (4) *regularity*: $\mathcal{L}$ extends first-order logic $\mathsf{FO}$, is closed under Boolean connectives $\mathrm{Boole}$ ($\neg, \land$), relativization $\mathrm{Rel}$ to unary predicates, and replacement $\mathrm{Repl}$ of function symbols and constants by relation symbols representing their graphs). Suppose $\mathcal{L}$ satisfies both:

1. (**Countable Compactness**) Every countable set of $\mathcal{L}$-sentences whose every finite subset has a model has a model;
2. (**Downward Löwenheim–Skolem**) Every satisfiable $\mathcal{L}$-sentence (in a finite or countable vocabulary) has a finite or countably infinite model.

Then $\mathcal{L}$ has the exact same expressive power as first-order logic $\mathsf{FO}$: for every vocabulary $\tau$ and every $\varphi \in \mathcal{L}[\tau]$, there exists a first-order sentence $\psi \in \mathsf{FO}[\tau]$ such that for all $\tau$-structures $\mathfrak{A}$, $\mathfrak{A} \models_{\mathcal{L}} \varphi \iff \mathfrak{A} \models \psi$.

## Depends on

- [Complete theory of a first-order structure](../first-order-logic/theory-of-structure.md)

## Proof depends on

- [Compactness theorem for first-order logic](compactness-theorem-for-first-order-logic.md)
- [Downward Löwenheim–Skolem theorem](downward-lowenheim-skolem-theorem.md)
- [Ehrenfeucht–Fraïssé theorem](../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md)

## Expansion

Add a planned definition page for regular abstract logics $(\mathcal{L}, \models_{\mathcal{L}})$ extending first-order logic ([the first-order theory of a structure](../first-order-logic/theory-of-structure.md)). Prove Lindström's theorem by contradiction (Ebbinghaus, Flum, and Thomas, 1994, Chapter XIII, Section 1): suppose $\varphi \in \mathcal{L}[\tau]$ is not equivalent to any first-order sentence over a finite relational vocabulary $\tau$ (using finite occurrence and $\mathrm{Repl}$). Then for every $m \in \mathbb{N}$, there exist $\tau$-structures $\mathfrak{A}_m \models_{\mathcal{L}} \varphi$ and $\mathfrak{B}_m \models_{\mathcal{L}} \neg \varphi$ agreeing on all first-order sentences of quantifier rank $\le m$, hence admitting an $m$-round back-and-forth system of partial isomorphisms ([the Ehrenfeucht–Fraïssé theorem](../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md)). Encode pairs $(\mathfrak{A}, \mathfrak{B})$ together with a strictly descending well-ordered index set $(I, <)$ and indexed partial isomorphisms in a single expanded vocabulary using $\mathrm{Rel}$ and $\mathrm{Boole}$. By Countable Compactness of $\mathcal{L}$, obtain a model where $(I, <)$ contains an infinite descending chain; by Downward Löwenheim–Skolem of $\mathcal{L}$, extract a countable model in which the infinite back-and-forth system builds an actual isomorphism $\mathfrak{A} \cong \mathfrak{B}$, contradicting isomorphism invariance since $\mathfrak{A} \models_{\mathcal{L}} \varphi$ and $\mathfrak{B} \models_{\mathcal{L}} \neg \varphi$.

## Sources

- P. Lindström, "On extensions of elementary logic", *Theoria* 35(1) (1969), 1–11.
- H.-D. Ebbinghaus, J. Flum, and W. Thomas, *Mathematical Logic*, 2nd ed., Springer, 1994, Chapter XIII, Section 1.
