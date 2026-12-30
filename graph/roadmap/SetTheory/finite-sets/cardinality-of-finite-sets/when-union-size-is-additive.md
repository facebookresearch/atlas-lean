# When the size of a union equals the sum of the sizes

Let $A$ be a type with decidable equality, and let $S$ and $T$ be finite sets of elements of $A$. Write $|U|$ for the number of elements of a finite set $U$. Then

$$
|S\cup T|=|S|+|T|\quad\Longleftrightarrow\quad S\cap T=\varnothing.
$$

Either or both sets may be empty.

## Sources

- [Mathlib, `Finset.card_union_eq_card_add_card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Card.lean#L592-L593).
