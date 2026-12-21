# Restriction to an invariant subspace

Let $V$ be a vector space over a field $F$ and let $T \colon V \to V$ be a linear operator.
Suppose $W$ is an [invariant subspace](invariant-subspace.md) for $T$, so that $T(W) \subseteq W$.
The *restriction* of $T$ to $W$ is the linear operator $T_W \colon W \to W$ defined by
$T_W(x) = T(x)$ for every $x \in W$.

## Sources

- The mathlib Community, *mathlib4* v4.36.0, [LinearMap.restrict and LinearMap.coe_restrict_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/LinearMap.lean#L207-L215). Specialise the semilinear map to $T$ with the [identity scalar homomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LinearMap/Defs.lean#L94-L98) on $F$. Invariance allows both the domain and the codomain to be restricted to $W$.
