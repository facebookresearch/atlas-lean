# The induced homomorphism on unit groups

Let $M$ and $N$ be monoids and let $f:M\to N$ preserve multiplication and identity. It induces a homomorphism from the group of units of $M$ to the group of units of $N$: if $u,v\in M$ satisfy $uv=vu=1$, the unit with value $u$ and inverse $v$ is sent to the unit with value $f(u)$ and inverse $f(v)$.

## Idea

There is no need to search for an inverse in the target. Applying $f$ to the two inverse equations in the source already identifies the image of the old inverse as the new one.

Source: [Mathlib, `Units.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Units/Hom.lean#L75 "Units.map").

## Statements

- [Sending a unit and its inverse through a homomorphism](sending-a-unit-and-its-inverse-through-a-homomor.md)
- [The induced map on units respects composition](the-induced-map-on-units-respects-composition.md) — This verifies that passing to unit groups is compatible with composing the original maps.

## In Mathlib

- [Unit groups of products as products of the coordinate unit groups](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Pi/Units.lean#L25 "MulEquiv.piUnits")
