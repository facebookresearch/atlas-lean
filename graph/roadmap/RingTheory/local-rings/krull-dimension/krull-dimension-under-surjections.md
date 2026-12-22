# Krull dimension under surjections

Let $R$ and $S$ be commutative semirings with identity. If $f:R\to S$ is a surjective homomorphism preserving zero and one, then

$$
\dim S\leq \dim R.
$$

Here $\dim$ is the [Krull dimension](krull-dimension.md): the supremum of the numbers of strict inclusions in finite chains of prime ideals. It is $-\infty$ when there are no prime ideals, as in the zero semiring, and $+\infty$ when the chain lengths are unbounded.

## Sources

- Mathlib, [`ringKrullDim_le_of_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Basic.lean#L58-L63), with the [semiring hypotheses and dimension of the prime spectrum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Basic.lean#L26-L36) and the [chain length convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/KrullDimension.lean#L73-L80).
