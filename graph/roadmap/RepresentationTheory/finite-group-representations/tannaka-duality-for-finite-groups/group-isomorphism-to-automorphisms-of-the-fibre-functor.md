# Over an integral domain, a finite group is the group of monoidal automorphisms of its forgetful functor

Let $k$ be an integral domain and $G$ a finite group. Let $\mathrm{FDRep}(k,G)$ be the monoidal category of representations of $G$ on finitely generated $k$-modules, and let $F$ be its monoidal forgetful functor to finitely generated $k$-modules. Send each $g\in G$ to the monoidal natural automorphism of $F$ whose component at a representation $X$ is the action of $g$ on $X$. This map is an isomorphism of groups from $G$ to the group of monoidal natural automorphisms of $F$. All of $k$, $G$ and the underlying modules of the representations live in one common universe of types.

Source: Mathlib, [`TannakaDuality.FiniteGroup.equiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Tannaka.lean#L229 "TannakaDuality.FiniteGroup.equiv").
