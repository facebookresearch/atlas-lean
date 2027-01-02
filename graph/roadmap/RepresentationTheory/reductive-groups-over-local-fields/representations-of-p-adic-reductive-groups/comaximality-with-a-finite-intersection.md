# Comaximality with a finite intersection of two-sided ideals

Let $R$ be a semiring with identity, not necessarily commutative. Let $I$ be a left ideal of $R$,
$(J_i)_{i\in T}$ a family of two-sided ideals of $R$, and $F$ a finite subset of $T$.
Here a left ideal is an additive submonoid closed under left multiplication by elements of $R$;
a two-sided ideal is also closed under right multiplication. Write $I+J$ for the set of sums of an
element of $I$ and an element of $J$.

If $I+J_i=R$ for every $i\in F$, then

$$
I+\bigcap_{i\in F}J_i=R.
$$

The empty intersection is $R$.

## Sources

- Mathlib, [`Ideal.sup_iInf_eq_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L470 "Ideal.sup_iInf_eq_top").
