/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePointLineBundle
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.GluedBundle

@[expose] public noncomputable section

/-!
# Sections of the ideal sheaf of a point

A function on an open set containing a point lies in the kernel of the evaluation at the point
exactly when its germ lies in the maximal ideal of the local ring.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {x : X}

-- **Evaluation at a point and the maximal ideal.** A function on an open set containing `x`
-- evaluates to zero at `x` exactly when its germ lies in the maximal ideal of the local ring at
-- `x`.
theorem evalResidue_app_eq_zero_iff {O : X.Opens} (hx : x ∈ O) (a : Γ(X, O)) :
    (evalResidue x).app O a = 0 ↔ X.presheaf.germ O x hx a ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [← IsLocalRing.residue_eq_zero_iff]
  set y := X.presheaf.germ O x hx a
  have e1 : (X.fromSpecResidueField x).app O a = (Spec.map (X.residue x)).app
      (X.fromSpecStalk x ⁻¹ᵁ O) ((X.fromSpecStalk x).app O a) := rfl
  have e2 : (X.fromSpecStalk x).app O a = (Spec (X.presheaf.stalk x)).presheaf.map
      (homOfLE le_top).op ((Scheme.ΓSpecIso (X.presheaf.stalk x)).inv y) := by
    rw [Scheme.fromSpecStalk_app hx]
    rfl
  have e3 := ConcreteCategory.congr_hom ((Spec.map (X.residue x)).naturality
    (homOfLE (le_top : X.fromSpecStalk x ⁻¹ᵁ O ≤ ⊤)).op) ((Scheme.ΓSpecIso _).inv y)
  have e4 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (X.residue x)) y
  simp only [CategoryTheory.comp_apply] at e3 e4
  have key : (X.fromSpecResidueField x).app O a = (Spec (X.residueField x)).presheaf.map
      ((Opens.map (Spec.map (X.residue x)).base).map
        (homOfLE (le_top : X.fromSpecStalk x ⁻¹ᵁ O ≤ ⊤)).op.unop).op
      ((Scheme.ΓSpecIso (X.residueField x)).inv (X.residue x y)) := by
    rw [e1, e2, e3]
    congr 1
    exact e4.symm
  have hne : Nonempty ((Opens.map (Spec.map (X.residue x)).base).obj
      (X.fromSpecStalk x ⁻¹ᵁ O)) := by
    have := Scheme.fromSpecResidueField_preimage_eq_top x hx
    exact ⟨⟨Classical.arbitrary _, by
      change _ ∈ X.fromSpecResidueField x ⁻¹ᵁ O
      rw [this]; trivial⟩⟩
  constructor
  · intro h
    have h' : (X.fromSpecResidueField x).app O a = 0 := h
    rw [key] at h'
    have h2 := map_injective_of_isIntegral (Spec (X.residueField x))
      ((Opens.map (Spec.map (X.residue x)).base).map
        (homOfLE (le_top : X.fromSpecStalk x ⁻¹ᵁ O ≤ ⊤)).op.unop)
      (h'.trans (map_zero _).symm)
    have h3 := congrArg (ConcreteCategory.hom (Scheme.ΓSpecIso (X.residueField x)).hom) h2
    rw [← CategoryTheory.comp_apply, Iso.inv_hom_id, CategoryTheory.id_apply] at h3
    exact h3.trans (map_zero _)
  · intro h
    change (X.fromSpecResidueField x).app O a = 0
    have h' : X.residue x y = 0 := h
    rw [key, h', map_zero (ConcreteCategory.hom (Scheme.ΓSpecIso (X.residueField x)).inv)]
    exact map_zero _

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
