# Lifting compatible maps of algebras over a fixed base

Let $B$ be a commutative ring with identity and let $A,S$ be commutative $B$-algebras. Fix an ideal $I$ of $S$ and assume $S$ is $I$-adically separated and complete, so $S\to\varprojlim_n S/I^n$ is bijective. For each $n\ge0$ let $h_n:A\to S/I^n$ be a $B$-algebra homomorphism. Assume that for every $m\le n$ the transition $S/I^n\to S/I^m$ carries $h_n$ to $h_m$.

The compatible family defines a $B$-algebra homomorphism $H:A\to S$. It sends each $x\in A$ to the element corresponding to $(h_n(x))_n$ under the inverse-limit identification. In particular it respects the specified maps from $B$, not only the underlying ring operations.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsAdicComplete.liftAlgHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/RingHom.lean#L108 "IsAdicComplete.liftAlgHom").
