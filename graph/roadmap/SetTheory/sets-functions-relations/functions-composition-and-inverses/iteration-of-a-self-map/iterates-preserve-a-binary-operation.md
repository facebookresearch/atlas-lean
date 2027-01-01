# Preservation of a binary operation under iteration

Let $A$ be a set with a binary operation $\star:A\times A\to A$. Suppose that $f:A\to A$ satisfies $f(x\star y)=f(x)\star f(y)$ for all $x,y\in A$. Write $f^n$ for the $n$th [iterate](definition-of-iteration-of-a-self-map.md) of $f$, with $f^0$ the identity.

For every integer $n\ge 0$ and all $x,y\in A$,

$$
f^n(x\star y)=f^n(x)\star f^n(y).
$$

## Sources

- Mathlib, [`Function.Semiconj₂.iterate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Iterate.lean#L164 "Function.Semiconj₂.iterate").
- Mathlib, [the binary operation identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Conjugate.lean#L155 "Function.Semiconj₂").
