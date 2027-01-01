# Schur–Zassenhaus theorem: existence of complements

Let $N$ be a [normal subgroup](../../group-basics/normal-subgroup.md) of a group $G$.
Suppose that the order $|N|$ and the [index](../../group-basics/cosets-index-and-normality/subgroup-index.md) $[G:N]$ are coprime.
Then $N$ has a complement in $G$: there is a subgroup $H$ of $G$ such that each $g\in G$ has a unique expression $g=nh$ with $n\in N$ and $h\in H$.

An infinite order or index counts as $0$. For an infinite group $G$, the cases covered are $N=G$ and $N=1$.

## Sources

- Mathlib, [`Subgroup.exists_right_complement'_of_coprime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SchurZassenhaus.lean#L277 "Subgroup.exists_right_complement'_of_coprime").
