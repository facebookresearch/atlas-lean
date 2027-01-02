/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants

/-!
# Top exterior basis coordinates

For a basis indexed by `Fin n` over a commutative ring, the exterior basis vector indexed by the
full set is the ordered wedge of the basis. If this wedge belongs to the determinant submodule,
its top coordinate in that submodule is one.
-/

set_option autoImplicit false

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants

/-- The full-set vector of the exterior algebra basis is the ordered wedge of the basis. -/
public theorem exteriorBasis_univ {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (b : Module.Basis (Fin n) R M) :
    b.ExteriorAlgebra Finset.univ = ExteriorAlgebra.ιMulti R n b := by
  rw [ExteriorAlgebra.basis_apply_ofCard b (Finset.card_fin n)]
  change ExteriorAlgebra.ιMulti R n (b ∘ Finset.univ.orderEmbOfFin (Finset.card_fin n)) = _
  rw [(Finset.univ.orderEmbOfFin (Finset.card_fin n)).strictMono.eq_id]
  rfl

/-- The top coordinate of a finite basis evaluates to one on its determinant wedge. -/
public theorem basisCoordinate_basisWedge {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (b : Module.Basis (Fin n) R M)
    (h : ExteriorAlgebra.ιMulti R n b ∈ ProjectiveDeterminantModules.determinantSubmodule R M) :
    basisCoordinate R b (basisWedge R b h) = 1 := by
  change b.ExteriorAlgebra.coord Finset.univ (ExteriorAlgebra.ιMulti R n b) = 1
  rw [← exteriorBasis_univ b]
  simp

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants
