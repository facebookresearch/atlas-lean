# Product coefficients when the right factor has coefficients in a left ideal

Let $I$ be a left ideal in a unital semiring $A$, which need not be commutative. Let $f,g\in A[[X]]$ be formal series in one central indeterminate and write $[X^i]$ for coefficient extraction. Then

$$(\forall i\ge0,\ [X^i]g\in I)\quad\Longrightarrow\quad (\forall i\ge0,\ [X^i]\,(fg)\in I),$$

where $i$ ranges over integers. This includes $I=A$ and does not require finite generation or closure under right multiplication.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`PowerSeries.coeff_mul_mem_ideal_of_coeff_right_mem_ideal'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/CoeffMulMem.lean#L59-L61), with the [semiring and ideal hypotheses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/CoeffMulMem.lean#L39-L41) and the left ideal convention in [`Ideal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Defs.lean#L37-L40).
