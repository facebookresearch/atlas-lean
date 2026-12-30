/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.Cycles

/-!
# Scalar extension of split acyclic complexes

Fix a bounded finite-projective complex and splittings of its terms into consecutive cycles,
compatible with the kernel inclusion and the boundary quotient. In a scalar cochain presentation
with the prescribed term sources, the new cycles are the extensions of the original cycles and
the boundary maps are surjective, without flatness of the ring map.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
open CategoryTheory MathlibExt.AlgebraicGeometry BoundedProjectiveDeterminants
open CanonicalKoszulDeterminants BoundedScalarDeterminants
open scoped TensorProduct ChangeOfRings

variable {R S : CommRingCat.{0}} (h : R ⟶ S) {C : BoundedProjectiveDeterminants.Complex R}
variable (D : ScalarPresentation h C)
variable (e : ∀ i : ℤ, C.cochain.X i ≃ₗ[R] cycles C i × cycles C (i + 1))

/-- The native scalar extension of the cycle module in a fixed degree. -/
abbrev extCycles (i : ℤ) := (ModuleCat.extendScalars h.hom).obj (ModuleCat.of R (cycles C i))

/-- After scalar extension a chosen term splitting identifies the new term with the product of the
extended consecutive cycles. -/
def afterSplit (i : ℤ) : D.target.cochain.X i ≃ₗ[S] extCycles h (C := C) i × extCycles h
    (C := C) (i + 1) := by
  letI alg := h.hom.toAlgebra
  exact ((HomologicalComplex.eval _ _ i).mapIso D.cochain).toLinearEquiv ≪≫ₗ
    ((ModuleCat.extendScalars h.hom).mapIso (e i).toModuleIso).toLinearEquiv ≪≫ₗ
    TensorProduct.prodRight R S S (cycles C i) (cycles C (i + 1))

/-- On original term vectors the extended splitting applies the scalar unit to both cycle
components. -/
theorem split_component (i : ℤ) (x : C.cochain.X i) :
    afterSplit h D e i (component h C D i x) =
      (DeterminantScalarTensorModels.vector h _ ((e i x).1),
       DeterminantScalarTensorModels.vector h _ ((e i x).2)) := by
  let alg := h.hom.toAlgebra
  let a := (HomologicalComplex.eval _ _ i).mapIso D.cochain
  let F := (ModuleCat.extendScalars h.hom).map (e i).toModuleIso.hom
  let v := DeterminantScalarTensorModels.vector h _ x
  let q := TensorProduct.prodRight R S S (cycles C i) (cycles C (i + 1))
  exact congrArg (fun y ↦ q (F y)) (a.toLinearEquiv.apply_symm_apply v)

/-- The scalar presentation's component map commutes with each cochain differential. -/
theorem diff_component (i j : ℤ) (x : C.cochain.X i) :
    (D.target.cochain.d i j) (component h C D i x) = component h C D j ((C.cochain.d i j) x) := by
  exact congrArg (fun f : (ModuleCat.extendScalars h.hom).obj (C.cochain.X i) ⟶ D.target.cochain.X
    j ↦
    f (DeterminantScalarTensorModels.vector h _ x)) (D.cochain.inv.comm i j)

variable (he₁ : ∀ i, (cycles C i).subtype = (e i).symm.toLinearMap.comp (LinearMap.inl R _ _))
  (he₂ : ∀ i, quotientMap C i = (LinearMap.snd R _ _).comp (e i).toLinearMap)

include he₁ he₂ in
private theorem split_d (i : ℤ) (x : C.cochain.X i) :
    e (i + 1) ((C.cochain.d i (i + 1)) x) = ((e i x).2, 0) := by
  have h₁ := DFunLike.congr_fun (he₁ (i + 1)) (quotientMap C i x)
  have h₂ := DFunLike.congr_fun (he₂ i) x
  symm
  apply (e (i + 1)).symm_apply_eq.mp
  exact (congrArg (fun z ↦ (e (i + 1)).symm (z, 0)) h₂.symm).trans h₁.symm

variable (T : TermSources h C D)
include he₁ he₂ T in
/-- In scalar-extended splitting coordinates the differential moves the second component to the
next first component. -/
theorem afterSplit_d (i : ℤ) (y : D.target.cochain.X i) :
    afterSplit h D e (i + 1) ((D.target.cochain.d i (i + 1)) y) = ((afterSplit h D e i y).2,
      0) := by
  let F := (afterSplit h D e (i + 1)).toLinearMap.comp (D.target.cochain.d i (i + 1)).hom
  let G := ((LinearMap.inl S (extCycles h (C := C) (i + 1)) (extCycles h (C := C) ((i + 1)+1))).comp
    (LinearMap.snd S (extCycles h (C := C) i) _)).comp (afterSplit h D e i).toLinearMap
  suffices F = G from DFunLike.congr_fun this y
  apply ((T.scalar i) (ModuleCat.of S (extCycles h (C := C) (i + 1) × extCycles h (C := C)
    ((i + 1)+1)))).injective
  apply LinearMap.ext
  intro x
  change afterSplit h D e (i + 1) ((D.target.cochain.d i (i + 1)) (component h C D i x)) =
    ((afterSplit h D e i (component h C D i x)).2, 0)
  rw [diff_component, split_component, split_component, split_d e he₁ he₂]
  exact Prod.ext rfl (map_zero _)

include he₁ he₂ T in
/-- In splitting coordinates a vector in the outgoing kernel has zero second component. -/
theorem snd_zero (i : ℤ) (z : cycles D.target i) : (afterSplit h D e i z.val).2 = 0 := by
  have eq := afterSplit_d h D e he₁ he₂ T i z.val
  have hz : (D.target.cochain.d i (i + 1)) z.val = 0 := z.property
  rw [hz, map_zero] at eq
  exact (congrArg Prod.fst eq).symm

/-- The cycles of the scalar-extended complex are linearly equivalent to the extended original
cycles. -/
def scalarCyclesIso (i : ℤ) : cycles D.target i ≃ₗ[S] extCycles h (C := C) i := by
  let E := afterSplit h D e i
  let f := (LinearMap.fst S _ _).comp (E.toLinearMap.comp (cycles D.target i).subtype)
  apply LinearEquiv.ofBijective f
  constructor
  · intro u v huv
    apply Subtype.ext
    apply E.injective
    exact Prod.ext huv ((snd_zero h D e he₁ he₂ T i u).trans (snd_zero h D e he₁ he₂ T i v).symm)
  · intro u
    let x := E.symm (u, 0)
    have hx : E x = (u, 0) := E.apply_symm_apply _
    have hd := afterSplit_d h D e he₁ he₂ T i x
    change _ = ((E x).2, 0) at hd
    rw [hx] at hd
    have hz : x ∈ cycles D.target i := (afterSplit h D e (i + 1)).injective (hd.trans
        (map_zero _).symm)
    exact ⟨⟨x, hz⟩, congrArg Prod.fst hx⟩

include he₁ he₂ T in
/-- An acyclic complex with consecutive cycle splittings remains acyclic after scalar extension.
-/
theorem scalar_acyclic (i : ℤ) : Function.Surjective (boundaryMap S D.target i) := by
  rintro ⟨z, hz⟩
  have hz' : z ∈ cycles D.target (i + 1) := by
    unfold cycles
    rw [show (i + 1)+1 = i + 2 by omega]
    exact hz
  let E := afterSplit h D e i
  let E' := afterSplit h D e (i + 1)
  let x := E.symm (0, (E' z).1)
  refine ⟨x, Subtype.ext ?_⟩
  change (D.target.cochain.d i (i + 1)) x = z
  apply E'.injective
  have hd := afterSplit_d h D e he₁ he₂ T i x
  change E' _ = ((E x).2, 0) at hd
  rw [show E x = _ from E.apply_symm_apply _] at hd
  exact hd.trans (Prod.ext rfl (snd_zero h D e he₁ he₂ T (i + 1) ⟨z, hz'⟩).symm)

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
