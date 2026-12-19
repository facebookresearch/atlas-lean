# T-invariant subspace of a linear operator T on a vector space V, and the restriction T_W

Let $V$ be a vector space over a field $F$ and let $T \colon V \to V$ be a linear operator. A subspace $W$ of $V$ is *$T$-invariant* if $T(x) \in W$ for every $x \in W$, that is, $T(W) \subseteq W$. For a $T$-invariant subspace $W$, the *restriction* of $T$ to $W$ is the map $T_W \colon W \to W$ given by $T_W(x) = T(x)$, which is a linear operator on $W$.

## Depends on

- [Field](../../Algebra/rings-and-fields/field.md): the scalars $F$.
- [Module over a semiring](../../Algebra/modules/module.md): the vector space $V$ is a module over $F$ with $(V,+)$ an abelian group.
- [Submodule](../../Algebra/modules/submodule.md): the subspaces of $V$ are its $F$-submodules.
- [Linear map](../../Algebra/modules/linear-map.md): $T$ and $T_W$ are $F$-linear endomorphisms of $V$ and $W$, respectively.

## Proof depends on

None.

## Sources

- The mathlib Community, *mathlib4* v4.36.0, [Module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Defs.lean#L54-L59) and [Subspace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/Basic.lean#L178-L180). The latter identifies subspaces with submodules over a division ring, here the field $F$.
- The mathlib Community, *mathlib4* v4.36.0, [Module.End.invtSubmodule and its membership criteria](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/Invariant.lean#L27-L58): invariance expressed by image inclusion or by the condition on each vector.
- The mathlib Community, *mathlib4* v4.36.0, [LinearMap.restrict and LinearMap.coe_restrict_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/LinearMap.lean#L207-L215). Specialise the semilinear map to $T$ with the [identity scalar homomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LinearMap/Defs.lean#L94-L98) on $F$. Invariance allows both the domain and the codomain to be restricted to $W$.
- Stephen H. Friedberg, Arnold J. Insel and Lawrence E. Spence, *Linear Algebra*, 4th edition, Prentice Hall, 2003 (not read; unverified).
