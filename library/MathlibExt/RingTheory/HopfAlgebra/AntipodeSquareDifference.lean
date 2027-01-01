/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The difference between the identity and the antipode square

* `HopfAlgebra.antipodeSquareDifference`: for a Hopf algebra $H$ over a commutative ring $k$ with
  antipode $S$, the $k$-linear endomorphism $D = \mathrm{id}_H - S^2$ of $H$.
-/

public section

namespace HopfAlgebra

/-- **Difference between the identity and the antipode square.** Let $H$ be a Hopf algebra over a
commutative ring $k$ with identity and let $S : H \to H$ be its antipode. This is the $k$-linear
endomorphism

$$D = \mathrm{id}_H - S^2, \qquad D(x) = x - S(S(x)) \quad (x \in H).$$

As an element of the endomorphism ring of $H$, its powers are composition powers: $D^0 =
\mathrm{id}_H$ and $D^{j+1} = D \circ D^j$ for integers $j \ge 0$.

Source: as defined on the repository page `antipode-square-difference.md` in
`unipotence-from-commuting-degree-one-elements` under
`graph/roadmap/Algebra/associative-algebras/antipode-of-a-hopf-algebra`, which credits
[D. Grinberg, *On the square of the antipode in a connected filtered Hopf algebra* (§1, p. 305,
and Corollary 2.17, p. 313)][grinberg2023antipode] (not read; unverified). -/
@[expose] noncomputable def antipodeSquareDifference (k H : Type*) [CommRing k] [Ring H]
    [HopfAlgebra k H] : H →ₗ[k] H :=
  LinearMap.id - antipode k ∘ₗ antipode k

end HopfAlgebra
