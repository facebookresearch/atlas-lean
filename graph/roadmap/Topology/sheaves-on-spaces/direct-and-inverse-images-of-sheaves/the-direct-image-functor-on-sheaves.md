# The direct image functor on sheaves

Let $f:X\to Y$ be a continuous map and $\mathcal C$ a category. The direct image functor sends a $\mathcal C$-valued sheaf $F$ on $X$ to the sheaf $f_{\ast}F$ on $Y$ with $f_{\ast}F(V)=F(f^{-1}(V))$ for open $V\subseteq Y$, and acts on morphisms of sheaves by the same formula.

## Sources

Source: Mathlib, [`TopCat.Sheaf.pushforward`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Functors.lean#L59 "TopCat.Sheaf.pushforward").
