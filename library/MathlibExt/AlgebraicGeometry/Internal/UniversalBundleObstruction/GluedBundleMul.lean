/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Cohomology
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.GluedBundle

@[expose] public noncomputable section

/-!
# Changing the trivializations of a glued bundle

Multiplication by a matrix `S` of rational functions maps the sheaf with inverse gluing matrix `h₁`
to the one with inverse gluing matrix `h₂` when the second pair of charts is contained in the first,
`S` is regular over the second chart `V₂` and `h₂ S = M h₁` with `M` regular over `U₂`.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry

universe u

variable {Y : Scheme.{u}} [IsIntegral Y] {r : ℕ}

omit [_root_.AlgebraicGeometry.IsIntegral Y] in
-- Sections over an empty open set form a subsingleton.
theorem subsingleton_of_isEmpty_opens (M : Y.Modules) {W : Y.Opens} (hW : ¬ Nonempty W) :
    Subsingleton Γ(M, W) := by
  obtain rfl : W = ⊥ := by
    ext p
    exact ⟨fun hp ↦ absurd ⟨⟨p, hp⟩⟩ hW, fun hp ↦ hp.elim⟩
  exact ModulesCohomology.subsingleton_sections_bot M

variable {U₁ V₁ U₂ V₂ : Y.Opens} {h₁ h₂ S M : Matrix (Fin r) (Fin r) Y.functionField}
  (hU : U₂ ≤ U₁) (hV : V₂ ≤ V₁) (hS : ∀ i j, IsRegularOn V₂ (S i j))
  (hM : ∀ i j, IsRegularOn U₂ (M i j)) (hSM : h₂ * S = M * h₁)
include hU hV hS hM hSM

-- Compatible matrices preserve the gluing conditions on rational tuples.
private theorem gluedPred_mulVec (O : Y.Opens) (hO : Nonempty O) (s : Γ(gluedSheaf U₁ V₁ h₁, O)) :
    gluedPred U₂ V₂ h₂ O (ofRatTuple O hO (S.mulVec (ratTuple O hO (gluedIncl _ _ _ O s)))) := by
  intro hO'
  rw [show hO' = hO from Subsingleton.elim _ _, ratTuple_ofRatTuple]
  obtain ⟨h1, h2⟩ := s.2 hO
  refine ⟨IsRegularTuple.mulVec (fun i j ↦ (hS i j).mono inf_le_right)
    (fun i ↦ (h1 i).mono (inf_le_inf_left O hV)), ?_⟩
  rw [Matrix.mulVec_mulVec, hSM, ← Matrix.mulVec_mulVec]
  exact IsRegularTuple.mulVec (fun i j ↦ (hM i j).mono inf_le_right)
    (fun i ↦ (h2 i).mono (inf_le_inf_left O hU))

open scoped Classical in
-- Multiplication by `S` on sections.
def mulFun (O : Y.Opens) (s : Γ(gluedSheaf U₁ V₁ h₁, O)) : Γ(gluedSheaf U₂ V₂ h₂, O) :=
  if hO : Nonempty O then
    ⟨ofRatTuple O hO (S.mulVec (ratTuple O hO (gluedIncl _ _ _ O s))),
      by exact gluedPred_mulVec hU hV hS hM hSM O hO s⟩
  else 0

-- Multiplication of sections acts by the given matrix on rational coordinates.
theorem ratTuple_mulFun (O : Y.Opens) (hO : Nonempty O) (s : Γ(gluedSheaf U₁ V₁ h₁, O)) :
    ratTuple O hO (gluedIncl _ _ _ O (mulFun hU hV hS hM hSM O s)) =
      S.mulVec (ratTuple O hO (gluedIncl _ _ _ O s)) := by
  have e : mulFun hU hV hS hM hSM O s =
      ⟨ofRatTuple O hO (S.mulVec (ratTuple O hO (gluedIncl _ _ _ O s))),
        by exact gluedPred_mulVec hU hV hS hM hSM O hO s⟩ := dite_eq_left hO
  rw [e]
  exact ratTuple_ofRatTuple _ _ _

omit hU hV hS hM hSM in
-- Rational coordinates determine a section of a glued sheaf over a nonempty open.
theorem glued_ext (O : Y.Opens) (hO : Nonempty O) {m m' : Γ(gluedSheaf U₂ V₂ h₂, O)}
    (e : ratTuple O hO (gluedIncl _ _ _ O m) = ratTuple O hO (gluedIncl _ _ _ O m')) : m = m' :=
  Subtype.ext (ratTuple_injective hO e)

-- Multiplication by the chart matrices preserves addition.
private theorem mulFun_add (O : Y.Opens) (s s' : Γ(gluedSheaf U₁ V₁ h₁, O)) :
    mulFun hU hV hS hM hSM O (s + s') =
      mulFun hU hV hS hM hSM O s + mulFun hU hV hS hM hSM O s' := by
  by_cases hO : Nonempty O
  · apply glued_ext O hO
    rw [map_add, ratTuple_add, ratTuple_mulFun, ratTuple_mulFun, ratTuple_mulFun, map_add,
      ratTuple_add, Matrix.mulVec_add]
  · have := subsingleton_of_isEmpty_opens (gluedSheaf U₂ V₂ h₂) hO
    exact Subsingleton.elim _ _

-- Multiplication by the chart matrices commutes with scalar multiplication.
private theorem mulFun_smul (O : Y.Opens) (a : Γ(Y, O)) (s : Γ(gluedSheaf U₁ V₁ h₁, O)) :
    mulFun hU hV hS hM hSM O (a • s) = a • mulFun hU hV hS hM hSM O s := by
  by_cases hO : Nonempty O
  · apply glued_ext O hO
    rw [map_smul, ratTuple_smul, ratTuple_mulFun, ratTuple_mulFun, map_smul, ratTuple_smul,
      Matrix.mulVec_smul]
  · have := subsingleton_of_isEmpty_opens (gluedSheaf U₂ V₂ h₂) hO
    exact Subsingleton.elim _ _

-- Multiplication by the chart matrices commutes with restrictions.
private theorem mulFun_res {O O' : Y.Opens} (hle : O' ≤ O) (s : Γ(gluedSheaf U₁ V₁ h₁, O)) :
    mulFun hU hV hS hM hSM O' ((gluedSheaf U₁ V₁ h₁).presheaf.map (homOfLE hle).op s) =
      (gluedSheaf U₂ V₂ h₂).presheaf.map (homOfLE hle).op (mulFun hU hV hS hM hSM O s) := by
  by_cases hO' : Nonempty O'
  · have hO : Nonempty O := ⟨⟨hO'.some.1, hle hO'.some.2⟩⟩
    apply glued_ext O' hO'
    rw [ratTuple_mulFun]
    change S.mulVec (ratTuple O' hO' ((rationalPow Y r).presheaf.map (homOfLE hle).op
      (gluedIncl _ _ _ O s))) = ratTuple O' hO' ((rationalPow Y r).presheaf.map (homOfLE hle).op
      (gluedIncl _ _ _ O (mulFun hU hV hS hM hSM O s)))
    rw [ratTuple_map hO hO' hle, ratTuple_map hO hO' hle, ratTuple_mulFun]
  · have := subsingleton_of_isEmpty_opens (gluedSheaf U₂ V₂ h₂) hO'
    exact Subsingleton.elim _ _

-- Multiplication by the chart matrices preserves zero.
private theorem mulFun_zero (O : Y.Opens) : mulFun hU hV hS hM hSM O 0 = 0 := by
  have := mulFun_add hU hV hS hM hSM O 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

-- **Multiplication by a matrix.** Let `U₂ ≤ U₁` and `V₂ ≤ V₁`, let `S` be regular on `V₂` and `M`
-- regular on `U₂` with `h₂ S = M h₁`. Multiplication by `S` is a morphism from the glued sheaf with
-- inverse gluing matrix `h₁` to the one with inverse gluing matrix `h₂`.
def mulHom : gluedSheaf U₁ V₁ h₁ ⟶ gluedSheaf U₂ V₂ h₂ :=
  ⟨PresheafOfModules.homMk
    { app := fun O ↦ AddCommGrpCat.ofHom
        { toFun := mulFun hU hV hS hM hSM O.unop
          map_zero' := by exact mulFun_zero hU hV hS hM hSM O.unop
          map_add' := by exact mulFun_add hU hV hS hM hSM O.unop }
      naturality := fun O O' i ↦ by
        ext s
        exact mulFun_res hU hV hS hM hSM (leOfHom i.unop) s }
    (fun O a s ↦ by exact mulFun_smul hU hV hS hM hSM O.unop a s)⟩

-- Section formula for the morphism given by compatible matrices.
theorem mulHom_app (O : Y.Opens) (s : Γ(gluedSheaf U₁ V₁ h₁, O)) :
    (mulHom hU hV hS hM hSM).app O s = mulFun hU hV hS hM hSM O s := rfl

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
