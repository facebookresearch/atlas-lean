# Casting an integer through the rationals

Given an integer $a$ and a division ring $D$, casting $a$ first to the rationals and then to $D$ gives the same element as casting it directly from the integers. The rational cast uses the reduced numerator divided by the denominator, with inverse of zero defined as zero in $D$. No characteristic-zero hypothesis is needed here.

## Sources

- Mathlib, [`Rat.cast_intCast`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Rat/Cast/Defs.lean#L114 "Rat.cast_intCast").
