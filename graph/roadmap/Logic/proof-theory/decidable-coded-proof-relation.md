# Decidability of the coded proof relation

Let $F$ be a first-order deductive system with decidable axiomhood. Assume there is an algorithm that, given a formula and a finite list of earlier formulas (possibly empty), decides whether the formula follows by one permitted inference using only lines from that list. A derivation of a sentence $B$ is a finite nonempty list of formulas ending in $B$, each of whose lines is an axiom of $F$ or passes this inference test with the list of all preceding lines. Fix injective numberings of formulas and of finite lists of formulas by natural numbers, each with decidable range and computable decoding on its range. Assume also that closedness of a decoded formula is decidable, for instance by a computable traversal of its syntax tree. Then the relation on pairs $(p,q)$ of natural numbers that holds precisely when $q$ codes a sentence and $p$ codes a derivation of that sentence in $F$ is decidable, taking pairs with invalid codes to be outside the relation.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Raatikainen, Gödel’s Incompleteness Theorems, Stanford Encyclopedia of Philosophy, substantive revision 8 October 2025, §1.1 (effective verification of finite derivations) and §2.3 (coding derivations and the proof relation).
