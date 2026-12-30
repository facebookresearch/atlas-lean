/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Relative

/-!
# The relative shuffle on the regular module

Given a shuffle algebra functor and a native cofibrant module identified equivariantly
with the normalization of a simplicial module, the relative shuffle for the regular
first factor is an isomorphism. Its inverse inserts the coefficient identity.
The native module and its balanced tensor with any normalized first factor vanish
in positive degrees.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.Algebra.Homology
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGBarDiagonalModels (tensorElement)
open HomologicalComplex.Hom (isoApp)

universe u

namespace Coefficients

variable {k : Type u} [CommRing k] {R : SAlg k} {U V : Family R}
    {N : ShuffleAlgebraFunctor k} (P : Coefficients N V) {i p q t : ℤ}

private def one (N : ShuffleAlgebraFunctor k) (R : SAlg k) :
    (normalizeModule (Family.regular R).val).X 0 :=
  (N.model R).complexIso.hom.f 0 (dgId k (vertex (N.functor.obj R)))

private def insert (t : ℤ) :
    (normalizeModule V.val).X t ⟶ (P.tensor (Family.regular R)).X t :=
  ModuleCat.ofHom ((Balanced.pair ((Family.regular R).right N) P.L.map (zero_add t)
    (one N R)).comp (P.e.inv.f t).hom)

private theorem unit_action (x : (value _ (vertex (N.functor.obj R)) P.M.obj).X t) :
    P.L.map.f t (tensorElement (N.functor.obj R).X _ (zero_add t)
      (dgId k (vertex (N.functor.obj R))) x) = x :=
  (P.L.normalized 0 t t (zero_add t) _ x).trans ((graded P.M.obj).unit x)

private theorem insert_apply (x : (normalizeModule V.val).X t) :
    (P.relative V.left).lift.f t (P.insert t x) = x := by
  change (P.relative V.left).lift.f t
    (Balanced.pair ((Family.regular R).right N) P.L.map (zero_add t)
      (one N R) (P.e.inv.f t x)) = x
  rw [relative_pair]
  refine (P.act (zero_add t) (dgId k (vertex (N.functor.obj R))) (P.e.inv.f t x)).symm.trans ?_
  erw [unit_action]
  exact (isoApp P.e t).inv_hom_id_apply x

private theorem apply_insert (t : ℤ) :
    (P.relative V.left).lift.f t ≫ P.insert t = 𝟙 _ := by
  apply Balanced.hom_ext ((Family.regular R).right N) P.L.map
  intro p q h x y
  let a := (N.model R).complexIso.inv.f p x
  have ha : (N.model R).complexIso.hom.f p a = x :=
    (isoApp (N.model R).complexIso p).inv_hom_id_apply x
  rw [ModuleCat.comp_apply, relative_pair, ModuleCat.id_apply]
  have he := (P.act h a y).symm
  rw [ha] at he
  erw [he]
  change Balanced.pair ((Family.regular R).right N) P.L.map (zero_add t) (one N R)
    (P.e.inv.f t (P.e.hom.f _ _)) = _
  erw [(isoApp P.e t).hom_inv_id_apply]
  refine (Balanced.pair_balance ((Family.regular R).right N) P.L.map
    (zero_add p) h h (one N R) a y).symm.trans ?_
  have hu := Family.regular_right_id N a
  rw [ha] at hu
  exact congrArg (fun v => Balanced.pair ((Family.regular R).right N) P.L.map h v y) hu

/-- For a shuffle algebra functor and a cofibrant native module equivariantly identified with a
normalized simplicial module, the relative scalar shuffle for the regular first factor is a
cochain isomorphism. -/
theorem regular_isIso : IsIso (P.relative V.left).lift := by
  let : ∀ n : ℤ, IsIso ((P.relative V.left).lift.f n) := fun n =>
    ⟨⟨P.insert n, P.apply_insert n, by ext x; exact P.insert_apply x⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Given a shuffle functor and a native cofibrant module identified equivariantly with a
normalized simplicial module, every element of its value in a positive degree is zero. -/
theorem pos (hi : 0 < i) (x : (value _ (vertex (N.functor.obj R)) P.M.obj).X i) :
    x = 0 := by
  erw [← (isoApp P.e i).hom_inv_id_apply x, Moore.pos hi (P.e.hom.f i x), map_zero]

/-- Given a shuffle functor and a native cofibrant module identified equivariantly with a
normalized simplicial module, every positive degree of its balanced tensor with any normalized
first factor vanishes. -/
theorem tensor_pos (hi : 0 < i) (x : (P.tensor U).X i) : x = 0 := by
  have he : 𝟙 ((P.tensor U).X i) = 0 := by
    apply Balanced.hom_ext (U.right N) P.L.map
    intro p q h y z
    by_cases hp : 0 < p
    · rw [Moore.pos hp y, map_zero, LinearMap.zero_apply, map_zero, map_zero]
    rw [P.pos (by omega : 0 < q) z, map_zero, map_zero, map_zero]
  exact ConcreteCategory.congr_hom he x

end Coefficients
end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
