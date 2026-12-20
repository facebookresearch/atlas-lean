# Reconstructing a nonnegative rational from its natural numerator and denominator

For a nonnegative rational number $q$, forming the nonnegative fraction from its natural numerator and its positive natural denominator recovers $q$. The constructor interprets denominator zero as zero, but the denominator extracted from $q$ is never zero. The reduced representation of zero has numerator zero and denominator one.

## Idea

Numerator and denominator data can be used in place of a signed rational together with a proof of nonnegativity.

## Statements

- [Reconstructing a nonnegative rational from its natural numerator and denominator (`NNRat.num_divNat_den`)](reconstructing-a-nonnegative-rational-from-its-n.md).
- [Recursion on a nonnegative rational using pairs of naturals (`NNRat.rec`)](recursion-on-a-nonnegative-rational-using-pairs.md). Only the canonical representative is needed to produce the output; no hypothesis comparing the inputs supplied for different representatives is required.
