# Fixed-point-free automorphisms

An automorphism $\varphi$ of a group $G$ is called fixed-point-free if $\varphi(g)=g$ implies $g=1$. The identity itself is always fixed by a group automorphism, so the fixed-point set is exactly $\{1\}$, not empty. More generally, the underlying predicate on a self-map of a set with a distinguished element $1$ only requires that every fixed point equal $1$; it does not require an arbitrary self-map to fix $1$.

## Idea

The map $g\mapsto g\varphi(g)^{-1}$ measures how far $g$ is from being fixed. Equal values at $x$ and $y$ force $y^{-1}x=\varphi(y^{-1}x)$. If no nonidentity element is fixed, this forces $x=y$. For example, inversion on a cyclic group of odd order fixes only the identity, since a fixed point would have square equal to $1$.

## Statements

- [The identity as the only fixed point](the-identity-as-the-only-fixed-point.md) — `MonoidHom.FixedPointFree`.
- [Injectivity of the twisted difference map](injectivity-of-the-twisted-difference-map.md) — `MonoidHom.FixedPointFree.commutatorMap_injective`; the map detects whether a nonidentity element can be fixed.

## In Mathlib

- [`MonoidHom.FixedPointFree.commutatorMap_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FixedPointFree.lean#L48 "MonoidHom.FixedPointFree.commutatorMap_surjective") — on a finite group the injective map is also surjective.
- [`MonoidHom.FixedPointFree.coe_eq_inv_of_involutive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FixedPointFree.lean#L64 "MonoidHom.FixedPointFree.coe_eq_inv_of_involutive") — a fixed-point-free involutive endomorphism of a finite group acts by inversion.
