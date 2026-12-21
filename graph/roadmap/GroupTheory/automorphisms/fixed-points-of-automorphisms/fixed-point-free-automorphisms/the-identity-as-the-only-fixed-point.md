# The identity as the only fixed point

An automorphism $\varphi$ of a group $G$ is called fixed-point-free if $\varphi(g)=g$ implies $g=1$. The identity itself is always fixed by a group automorphism, so the fixed-point set is exactly $\{1\}$, not empty. More generally, the underlying predicate on a self-map of a set with a distinguished element $1$ only requires that every fixed point equal $1$; it does not require an arbitrary self-map to fix $1$.

Source: Mathlib, [`MonoidHom.FixedPointFree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FixedPointFree.lean#L29 "MonoidHom.FixedPointFree").
