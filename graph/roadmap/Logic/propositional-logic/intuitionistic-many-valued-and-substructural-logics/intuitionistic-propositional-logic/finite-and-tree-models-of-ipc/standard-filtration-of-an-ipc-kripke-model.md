# Standard filtration of a Kripke model for IPC

Let $\mathcal{C} = (C, \le, \Vdash)$ be a [Kripke model](../kripke-models-for-ipc.md) for [intuitionistic propositional logic](../natural-deduction-for-intuitionistic-propositional-logic.md), and let $\Sigma$ be a finite set of IPC formulas closed under subformulas (every subformula of a formula in $\Sigma$ belongs to $\Sigma$).

Define an [equivalence relation](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md) $\sim$ on $C$ by

$$c \sim d \iff \forall \psi \in \Sigma,\, (c \Vdash \psi \iff d \Vdash \psi),$$

and let $C' = C / {\sim}$ be the [quotient set](../../../../../SetTheory/sets-functions-relations/quotient-set.md), writing $[c]$ for the equivalence class of $c \in C$.

A *standard filtration* (or *filtration*) of $\mathcal{C}$ through $\Sigma$ is a [Kripke model](../kripke-models-for-ipc.md) $\mathcal{C}' = (C', \le', \Vdash')$ on $C'$ whose [partial order](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) $\le'$ and persistent forcing relation $\Vdash'$ satisfy:

1. for all $c, d \in C$, if $c \le d$, then $[c] \le' [d]$;
2. for all $c, d \in C$ and every $\psi \in \Sigma$, if $[c] \le' [d]$ and $c \Vdash \psi$, then $d \Vdash \psi$;
3. for every propositional variable $p \in \Sigma$, $\{x \in C' : x \Vdash' p\} = \{[c] : c \in C,\, c \Vdash p\}$.

The *greatest filtration relation* $\le^g$ on $C'$ is defined by

$$[c] \le^g [d] \iff \forall \psi \in \Sigma,\, (c \Vdash \psi \implies d \Vdash \psi).$$

The *least filtration relation* $\le^l$ on $C'$ is the transitive closure (the least transitive binary relation on $C'$ containing it) of the relation $\preceq$ on $C'$ given by $[c] \preceq [d]$ if and only if there exist $c', d' \in C$ with $c' \sim c$, $d' \sim d$, and $c' \le d'$.

## Depends on

- [Natural deduction for intuitionistic propositional logic](../natural-deduction-for-intuitionistic-propositional-logic.md)
- [Kripke models for intuitionistic propositional logic](../kripke-models-for-ipc.md)
- [Equivalence relation](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)
- [Quotient set: the set of equivalence classes](../../../../../SetTheory/sets-functions-relations/quotient-set.md)
- [Partially ordered set](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

None.

## Sources

- G. Bezhanishvili and N. Bezhanishvili, "An algebraic approach to filtrations for superintuitionistic logics", in *Liber Amicorum Alberti: A Tribute to Albert Visser*, J. van Eijck, R. Iemhoff, and J. J. Joosten (eds.), Tributes, College Publications, London, 2016, pp. 47–56, ISBN 9781848902046 (not read; unverified); read as the accepted author manuscript, <https://staff.fnwi.uva.nl/n.bezhanishvili/Papers/Albert_Volume_BB.pdf>, Section 2, p. 2: Definition 2.1, equations (1)–(4) (standard filtration), and equations (6)–(7) (least and greatest filtration relations), with valuation notation $w \in \nu(\psi)$ written as forcing $w \Vdash \psi$ as in [Kripke models for intuitionistic propositional logic](../kripke-models-for-ipc.md).
