# Recognising Schreier generators in reduced words

Let $F$ be free on a basis $X$, let $H\le F$, and let $T$ be a prefix-closed set of reduced words representing each right coset of $H$ exactly once. Write $\overline{g}\in T$ for the representative of $Hg$. For $t\in T$ and $x\in X$, put

$$
a(t,x)=tx(\overline{tx})^{-1}\in H.
$$

For $h\in H$, let $w(h)$ be its reduced word and $p(h)$ the longest prefix of $w(h)$ belonging to $T$, possibly the empty word.

The map $(t,x)\mapsto a(t,x)$ is a bijection from the pairs in $T\times X$ with $a(t,x)\ne 1$ onto the elements $h\in H\setminus\{1\}$ for which

$$
w(h)=p(h)\,x\,p(h^{-1})^{-1}\qquad\text{for some }x\in X.
$$

This is equality of words without cancellation: the middle letter is positive and the inverse of a word reverses the order and inverts each letter. The inverse bijection sends $h$ to $(p(h),x)$. Neither the basis nor the index of $H$ need be finite. If $X=\varnothing$, both sets in the bijection are empty.

## Depends on

- [Free group](../free-group.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Right cosets](../../characters-of-finite-groups/brauer-s-splitting-field-theorem/right-cosets.md)
- [Reduced-word normal form](../reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Schreier transversal](schreier-bases-and-subgroup-presentations/schreier-transversal.md)
- [Schreier representative](../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-rep.md)
- [Schreier factor](../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-factor.md)

## Proof depends on

- [Schreier decomposition of a product](../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-factor-mul-schreier-rep.md)

## Expansion

Separate the normal form of a nonidentity factor from the converse criterion for a reduced word to represent one.

## Sources

The recognition criterion and inverse bijection are derived here. The [Schreier transversal](schreier-bases-and-subgroup-presentations/schreier-transversal.md) and [Schreier factor](../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-factor.md) pages supply the definitions; Mathlib's [`FreeGroup.toWord`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Reduce.lean#L192 "FreeGroup.toWord") supplies the reduced-word convention.
