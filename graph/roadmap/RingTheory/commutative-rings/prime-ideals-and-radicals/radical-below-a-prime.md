# Containment of a radical in a prime ideal

Let $I$ be an ideal and $P$ a prime ideal of a commutative semiring $A$ with identity. Here $P$ is proper and a product in $P$ has at least one factor in $P$. Write $\sqrt I=\{a\in A:a^n\in I\text{ for some }n\in\mathbb N\}$, allowing $n=0$. Then

$$\sqrt I\subseteq P\quad\Longleftrightarrow\quad I\subseteq P.$$

The ideal $I$ need not be proper or finitely generated.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Ideal.IsPrime.radical_le_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L925-L926), with [`Ideal.radical`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L794-L795) for the exponent convention.
