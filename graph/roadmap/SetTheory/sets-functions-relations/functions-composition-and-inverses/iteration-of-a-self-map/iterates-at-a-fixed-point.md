# Iterates at a fixed point

Let $f:A\to A$ be a map from a set $A$ to itself. Write $f^n$ for the $n$th [iterate](definition-of-iteration-of-a-self-map.md) of $f$, with $f^0$ the identity.

If $x\in A$ satisfies $f(x)=x$, then $f^n(x)=x$ for every integer $n\ge 0$.

## Sources

- Mathlib, [`Function.iterate_fixed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Iterate.lean#L90 "Function.iterate_fixed").
