# Cardinality after removing a finite subset

Let $S\subseteq T$ be finite subsets of a type with decidable equality. The set of elements of $T$ outside $S$ has cardinality

$$
|T\setminus S|=|T|-|S|.
$$

The subtraction is in the natural numbers. This includes $S=\varnothing$ and $S=T$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Finset.card_sdiff_of_subset](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Card.lean#L598 "Finset.card_sdiff_of_subset").
