# The canonical unital semiring map from the natural numbers

Let $A$ be a semiring with identity, allowing multiplication to be nonassociative and noncommutative. The canonical map from $\mathbb N$ to $A$ sends $0$ to zero and $n+1$ to the image of $n$ plus one. As a unital semiring homomorphism it preserves zero, one, addition and multiplication. It need not be injective: no characteristic-zero hypothesis is imposed.

## Idea

This map interprets a natural-number coefficient without choosing a generator in the target: its value at one is already specified by the target's identity.

## Statements

- [The canonical unital semiring map from the natural numbers (`Nat.castRingHom`)](the-canonical-unital-semiring-map-from-the-natur.md).
- [Interpreting a natural numeral by iterated addition of one (`Nat.unaryCast`)](interpreting-a-natural-numeral-by-iterated-addit.md). Recursion produces the values before any compatibility with algebraic operations has been proved.
- [Natural-number coefficients commute with every semiring element (`Nat.cast_commute`)](natural-number-coefficients-commute-with-every-s.md). Repeated addition of the identity behaves differently from an arbitrary element of a noncommutative semiring.
- [Casting an exact natural quotient into a division semiring (`Nat.cast_div`)](casting-an-exact-natural-quotient-into-a-divisio.md). The divisibility assumption removes the remainder that natural-number division would otherwise discard.
- [Evaluating a natural numeral in a dependent function type (`Pi.natCast_apply`)](evaluating-a-natural-numeral-in-a-dependent-func.md). Although the fibres may be different, the same numeral supplies the input to every coordinate interpretation.
- [First projection of a natural-number cast into a product (`Prod.fst_natCast`)](first-projection-of-a-natural-number-cast-into-a.md). Projection forgets the second coordinate without needing to inspect how it represents the numeral.
