# Sending a unit and its inverse through a homomorphism

Let $M$ and $N$ be monoids and let $f:M\to N$ preserve multiplication and identity. It induces a homomorphism from the group of units of $M$ to the group of units of $N$: if $u,v\in M$ satisfy $uv=vu=1$, the unit with value $u$ and inverse $v$ is sent to the unit with value $f(u)$ and inverse $f(v)$.

Source: [Mathlib, `Units.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Units/Hom.lean#L75 "Units.map").
