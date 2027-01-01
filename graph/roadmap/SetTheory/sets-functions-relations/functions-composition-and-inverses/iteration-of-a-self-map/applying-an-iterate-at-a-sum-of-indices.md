# Applying an iterate at a sum of indices

Let $A$ be a set and $f:A\to A$ a map. Write $f^n$ for the $n$th [iterate](definition-of-iteration-of-a-self-map.md) of $f$, with $f^0$ the identity.

For all integers $m,n\ge 0$ and all $x\in A$,

$$
f^{m+n}(x)=f^m\bigl(f^n(x)\bigr).
$$

## Sources

- Mathlib, [`Function.iterate_add_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Iterate.lean#L75 "Function.iterate_add_apply").
