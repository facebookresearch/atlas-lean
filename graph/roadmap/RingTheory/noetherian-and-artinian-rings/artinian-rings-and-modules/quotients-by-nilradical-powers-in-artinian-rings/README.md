# Quotients by nilradical powers in Artinian rings

Let $R$ be a commutative Artinian ring with identity, $N$ its nilradical and $n\geq0$ an integer. Taking the residue modulo the $n$th power of each maximal ideal gives an isomorphism of $R$-algebras from $R/N^n$ onto the finite product of the rings $R/\mathfrak m^n$, one factor for each maximal ideal $\mathfrak m$ of $R$.

## Idea

A residue modulo the nilradical of a commutative Artinian ring records one value in each residue field. Taking a power of the nilradical changes the precision: the value at a maximal ideal is now taken modulo the same power of that maximal ideal. Distinct representatives in the ring give the same tuple exactly when their difference lies in that nilradical power, because that power is the intersection of the maximal-ideal powers; the Chinese remainder theorem for the pairwise comaximal powers gives the rest. For comparison, see [Structure theorem: an Artinian ring is a finite product of Artinian local rings](../artinian-product-of-local-rings.md), [Local decomposition for finitely many maximal ideals and a nil Jacobson radical](../product-of-localizations-finitely-many-maximal.md), and §4, “Noetherian and Artinian rings”, of [Reading route: core graduate commutative algebra](../../../ideals-and-constructions/core-commutative-algebra-reading-route.md), which gives the reduced case and links its [residue-field decomposition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L620-L628).

## Statements

- [The residue map for a quotient by a nilradical power](residues-at-every-power.md)
- [Nilradical powers are intersections of maximal-ideal powers](intersection-of-maximal-ideal-powers.md)
- [The Jacobson radical of an ideal in an Artinian ring](radical-of-an-ideal.md)

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Corollary 16.2, pp. 75–76: the nilradical equals the Jacobson radical of a commutative Artinian ring. This is the case $I=(0)$ only.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (1.14)(3)–(4), p. 5, with solution on p. 163: positive powers of comaximal ideals remain comaximal, and the finite Chinese remainder theorem identifies the quotient by their product with the product of the quotients. These are the Chinese remainder inputs only.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [the relative radical identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Ring.lean#L63-L66), [intersection of powers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L570-L577), and [quotient by a nilradical power](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L611-L618).
