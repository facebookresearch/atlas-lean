# Gentzen's consistency theorem for Peano arithmetic

Primitive recursive arithmetic together with transfinite induction up to $\varepsilon_0$ for primitive recursive predicates proves the consistency of Peano arithmetic:

$$\mathrm{PRA} + \mathrm{PR\text{-}TI}(\varepsilon_0) \vdash \mathrm{Con}(\mathrm{PA}).$$

The terms are as follows.

- $\mathrm{PRA}$, primitive recursive arithmetic, has a function symbol for every primitive recursive function. Its axioms are the Peano axioms for zero and successor, the defining equations of the primitive recursive functions, and induction for atomic formulas.
- The ordinal $\varepsilon_0$ is the least ordinal $\alpha$ with $\omega^\alpha = \alpha$. The ordinals below it are represented by natural numbers through their Cantor normal forms: there are a primitive recursive set $A_0 \subseteq \mathbb{N}$ and a primitive recursive relation $\prec$ on it such that $(A_0, \prec)$ is isomorphic to $(\varepsilon_0, <)$.
- $\mathrm{PR\text{-}TI}(\varepsilon_0)$ is the scheme $\forall x\,[\forall y\,(y \prec x \to P(y)) \to P(x)] \to \forall x\, P(x)$ for all primitive recursive predicates $P$.
- $\mathrm{Con}(\mathrm{PA})$ is the sentence $\forall x\, \neg \mathrm{Proof}_{\mathrm{PA}}(x, k)$, where $\mathrm{Proof}_{\mathrm{PA}}$ is the arithmetized proof predicate of Peano arithmetic and $k$ is the numeral of the Gödel number of the formula $0 = 1$.

The ordinal cannot be lowered: for every $\alpha < \varepsilon_0$, Peano arithmetic itself proves transfinite induction up to $\alpha$.

## Depends on

- [Peano arithmetic](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md)
- [Consistency of Peano arithmetic](../paconsistent.md)
- [Provability in Peano arithmetic](../paprovable.md)
- [Gödel numbering of sentences of arithmetic](../pacode.md)

## Expansion

This page is still to be broken down. A good expansion has definition pages for primitive recursive arithmetic, for the notation system for the ordinals below $\varepsilon_0$ with its primitive recursive order, for the scheme of transfinite induction along it, and for the arithmetized proof predicate and consistency statement of Peano arithmetic, so that the theorem relates the statement proved inside $\mathrm{PRA} + \mathrm{PR\text{-}TI}(\varepsilon_0)$ to the consistency of Peano arithmetic as defined on the page above. The proof is by cut elimination in an infinitary sequent calculus, or by Gentzen's reduction steps on derivations of the empty sequent, each of which lowers an ordinal below $\varepsilon_0$ assigned to the derivation. The provability in Peano arithmetic of transfinite induction below $\varepsilon_0$ belongs on a page of its own.

## Sources

- G. Gentzen, *Die Widerspruchsfreiheit der reinen Zahlentheorie*, Math. Ann. 112 (1936), 493–565.
- G. Gentzen, *Beweisbarkeit und Unbeweisbarkeit von Anfangsfällen der transfiniten Induktion in der reinen Zahlentheorie*, Math. Ann. 119 (1943), 140–161, for the provability of transfinite induction below $\varepsilon_0$.
- M. Rathjen and W. Sieg, *Proof Theory*, Stanford Encyclopedia of Philosophy, first published 13 August 2018, substantive revision 21 February 2024, <https://plato.stanford.edu/entries/proof-theory/>: Section 1.1 for primitive recursive arithmetic, Section 3.1 for the notation system and the scheme $\mathrm{PR\text{-}TI}(\varepsilon_0)$, and formula (6) of Section 3.2 for the theorem, there with a finitist theory $\mathbf{F}$ such as $\mathrm{PRA}$ as base.
