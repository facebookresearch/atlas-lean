# When a finite-type algebra is module-finite

Let $R$ be a commutative Artinian ring with identity and let $A$ be a commutative unital $R$-algebra of finite type. Then $A$ has a finite spanning set as an $R$-module if and only if $A$ is Artinian as a ring. Finite type refers to algebra generators; it is not a claim that either underlying set is finite.

## Idea

A finite list of algebra generators (a [finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)) need not span a module: even the powers of one polynomial variable give infinitely many independent vectors over a field. The criteria here use the ideal structure of the base and of the algebra to detect the stronger module property. The one-way result needs only a Jacobson base, whereas the equivalences use an Artinian base; [commutative Artinian rings are Jacobson](../fields-are-jacobson.md), so the one-way result also applies there. Over a field, [a finite-dimensional algebra is Artinian](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/finite-dimensional-algebra-artinian.md), and the [Akizuki–Hopkins theorem](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/akizuki-hopkins-theorem.md) relates Artinian rings to Noetherian rings in which every prime ideal is maximal.

## Statements

- [Over an Artinian base, module-finiteness is equivalent to being Artinian](artinian-base.md)
- [An Artinian finite-type algebra over a Jacobson ring is module-finite](artinian-algebra.md) — proves the direction from an Artinian algebra under the weaker Jacobson assumption on the base.
- [Module-finiteness detected by prime ideals of the algebra](prime-ideal-test.md) — gives the equivalent dimension-at-most-zero criterion over an Artinian base.

## Sources

- Altman and Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (19.8) p. 114 and solution p. 225, for the finite-type algebra over a field.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/RingTheory/Jacobson/Artinian.lean`, lines 33, 40 and 47.
