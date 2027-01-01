# Restriction to an invariant subspace

Let $R$ and $R_2$ be semirings, let $\sigma \colon R \to R_2$ be a ring homomorphism, let $M$ be a module over $R$
and $M_2$ a module over $R_2$, and let $f \colon M \to M_2$ be a $\sigma$-semilinear map, that is,
$f(x + y) = f(x) + f(y)$ and $f(rx) = \sigma(r) f(x)$ for all $x, y \in M$ and $r \in R$.
Let $p \subseteq M$ be a submodule over $R$ and $q \subseteq M_2$ a submodule over $R_2$ such that $f(x) \in q$
for every $x \in p$. The *restriction* of $f$ to $p$ and $q$ is the $\sigma$-semilinear map $f_{p,q} \colon p \to q$
defined by $f_{p,q}(x) = f(x)$ for every $x \in p$.

In particular, let $V$ be a vector space over a field $F$, let $T \colon V \to V$ be a linear operator, and let $W$
be an [invariant subspace](invariant-subspace.md) for $T$, so that $T(W) \subseteq W$. Taking $\sigma$ the identity
of $F$, $f = T$ and $p = q = W$ gives the *restriction* of $T$ to $W$: the linear operator $T_W \colon W \to W$
defined by $T_W(x) = T(x)$ for every $x \in W$.

## Sources

- The mathlib Community, *mathlib4* v4.36.0, [LinearMap.restrict and LinearMap.coe_restrict_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/LinearMap.lean#L207-L215). The case of an invariant subspace takes the [identity scalar homomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LinearMap/Defs.lean#L94-L98) on $F$.
