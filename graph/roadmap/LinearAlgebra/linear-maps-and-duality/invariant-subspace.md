# Invariant subspace of a linear operator

Let $V$ be a vector space over a field $F$ and let $T \colon V \to V$ be a linear operator.
The *$T$-invariant subspaces* of $V$ are the subspaces $W$ such that $T(W) \subseteq W$,
or equivalently $T(x) \in W$ for every $x \in W$.

For the operator on $W$ itself, see [Restriction to an invariant subspace](restriction-to-an-invariant-subspace.md).

## Sources

- The mathlib Community, *mathlib4* v4.36.0, [Module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Defs.lean#L54-L59) and [Subspace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/Basic.lean#L178-L180). The latter identifies subspaces with submodules over a division ring, here the field $F$.
- The mathlib Community, *mathlib4* v4.36.0, [Module.End.invtSubmodule and its membership criteria](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/Invariant.lean#L27-L58): invariance expressed by image inclusion or by the condition on each vector.
- Stephen H. Friedberg, Arnold J. Insel and Lawrence E. Spence, *Linear Algebra*, 4th edition, Prentice Hall, 2003 (not read; unverified).
