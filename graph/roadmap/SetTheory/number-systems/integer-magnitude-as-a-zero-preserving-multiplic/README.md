# Integer magnitude as a zero-preserving multiplicative map

The map from the integers to the natural numbers sending each integer to its magnitude is multiplicative and preserves zero and one. Its value is the integer itself regarded as a natural number when it is nonnegative, and the magnitude of its negation when it is negative.

## Idea

Forgetting the sign is compatible with multiplication, but is not asserted to preserve addition.

## Statements

- [Integer magnitude as a zero-preserving multiplicative map (`Int.natAbsHom`)](integer-magnitude-as-a-zero-preserving-multiplic.md).
- [Integer absolute value is the integer image of natural magnitude (`Int.abs_eq_natAbs`)](integer-absolute-value-is-the-integer-image-of-n.md). The distinction is the codomain: a natural magnitude can index a finite count without an additional nonnegativity proof.
- [Comparing integer magnitudes by comparing squares (`Int.natAbs_le_iff_mul_self_le`)](comparing-integer-magnitudes-by-comparing-square.md). Squaring retains the order of magnitudes because each magnitude is nonnegative.
