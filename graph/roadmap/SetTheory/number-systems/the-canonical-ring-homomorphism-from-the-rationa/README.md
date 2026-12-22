# The canonical ring homomorphism from the rationals to a division ring of characteristic zero

Let $D$ be a division ring of characteristic zero. The canonical unital ring homomorphism $\mathbb Q\to D$ sends a rational with reduced numerator $a\in\mathbb Z$ and positive denominator $b\in\mathbb N$ to the integer image of $a$ multiplied on the right by the inverse of the image of $b$. Characteristic zero ensures that this denominator is nonzero. The map preserves zero, one, addition and multiplication.

## Idea

Interpreting a fraction uses both the additive interpretation of an integer and the multiplicative inverse of a denominator.

## Statements

- [The canonical ring homomorphism from the rationals to a division ring of characteristic zero (`Rat.castHom`)](the-canonical-ring-homomorphism-from-the-rationa.md).
- [Casting a sum of a list of rationals (`Rat.cast_list_sum`)](casting-a-sum-of-a-list-of-rationals.md). The order and multiplicities in the input list need not be changed when interpreting the sum.
- [Casting an integer through the rationals (`Rat.cast_intCast`)](casting-an-integer-through-the-rationals.md). An integer has denominator one, so no denominator can disappear in positive characteristic.
- [Rational casts preserve natural powers in a division ring (`Rat.cast_pow`)](rational-casts-preserve-natural-powers-in-a-divi.md). This power identity has a wider scope than the characteristic-zero homomorphism: it does not claim preservation of arbitrary sums in positive characteristic.
- [The order embedding of the rationals into a linearly ordered field (`Rat.castOrderEmbedding`)](the-order-embedding-of-the-rationals-into-a-line.md). The order on the field distinguishes different rational numbers rather than identifying some numerals as can happen in finite characteristic.
