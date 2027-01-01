/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.CartanEilenberg.HomProductAugmentation
import MathlibExt.Algebra.Homology.CartanEilenberg.MixedResolutionTotalExtension

/-!
# Signed mixed-resolution totals over the integers

Use the integer group in every nonnegative cell, with identity edges from
degree one to degree zero in both directions. Read the two components of
the native differential on the same diagonal, and use the zero-extension
and both coordinate restrictions on this bicomplex.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂
open CategoryTheory.ProjectiveResolution
open scoped CategoryTheory.ProjectiveResolution ZeroObject

namespace MathlibExtTest.CartanEilenberg.MixedResolutionTotal

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ
local notation "e" => ComplexShape.embeddingDownNatToInt

private abbrev cell : AddCommGrpCat.{0}ᵒᵖ := op (AddCommGrpCat.of ℤ)

private def resolutionEdge (p : ℕ) : cell ⟶ cell :=
  if p = 0 then 𝟙 cell else 0

private def row : ChainComplex (AddCommGrpCat.{0}ᵒᵖ) ℕ :=
  ChainComplex.of (fun _ => cell) resolutionEdge (by
    intro p
    simp [resolutionEdge])

private abbrev coefficientTerm (q : ℤ) : ChainComplex (AddCommGrpCat.{0}ᵒᵖ) ℕ :=
  match q with
  | .ofNat _ => row
  | .negSucc _ => 0

private def coefficientEdge (q : ℤ) : coefficientTerm (q + 1) ⟶ coefficientTerm q :=
  if h : q = 0 then
    eqToHom (by subst q; rfl) ≫ 𝟙 row ≫ eqToHom (by subst q; rfl)
  else 0

private theorem coefficientEdge_zero : coefficientEdge 0 = 𝟙 row := by
  change 𝟙 row ≫ 𝟙 row ≫ 𝟙 row = 𝟙 row
  simp

private theorem coefficientEdge_ne_zero (q : ℤ) (hq : q ≠ 0) :
    coefficientEdge q = 0 := by
  simp only [coefficientEdge, dite_eq_right hq]

private def sample : HomologicalComplex₂ (AddCommGrpCat.{0}ᵒᵖ) cZ cN :=
  ChainComplex.of coefficientTerm coefficientEdge (by
    intro q
    by_cases hq : q = 0
    · subst q
      rw [coefficientEdge_ne_zero (0 + 1) (by decide), zero_comp]
    · rw [coefficientEdge_ne_zero q hq, comp_zero])

private theorem resolutionAtOne : (sample.X (1 : ℤ)).d (1 : ℕ) 0 = 𝟙 cell :=
  (ChainComplex.of_d (fun _ : ℕ => cell) resolutionEdge 0).trans (if_pos rfl)

private theorem coefficientAtOne : (sample.d (1 : ℤ) 0).f (1 : ℕ) = 𝟙 cell :=
  congrArg (fun f : row ⟶ row => f.f (1 : ℕ))
    ((ChainComplex.of_d coefficientTerm coefficientEdge 0).trans coefficientEdge_zero)

private def diagonalProjection (q : ℤ) (p : ℕ) (i : ℤ) (j : ℕ) :
    (sample.X i).X j ⟶ (sample.X q).X p :=
  if h : (i, j) = (q, p) then
    eqToHom (congrArg (fun a : ℤ × ℕ => (sample.X a.1).X a.2) h)
  else 0

private def projection (q : ℤ) (p : ℕ) (n : ℤ) :
    (sample.total cZ).X n ⟶ (sample.X q).X p :=
  sample.totalDesc (c₁₂ := cZ) (i₁₂ := n) (fun i j _ => diagonalProjection q p i j)

private theorem summand_projection (q : ℤ) (p : ℕ) (n : ℤ) (h : q + (p : ℤ) = n) :
    sample.ιTotal cZ q p n h ≫ projection q p n = 𝟙 _ :=
  (sample.ι_totalDesc (c₁₂ := cZ) (i₁₂ := n)
    (fun i j _ => diagonalProjection q p i j) q p h).trans
    (by simp [diagonalProjection])

private theorem coefficientSigned :
    sample.d₁ cZ (1 : ℤ) (1 : ℕ) (1 : ℤ) = sample.ιTotal cZ 0 1 1 rfl := by
  let edge : cell ⟶ cell := (sample.d (1 : ℤ) 0).f (1 : ℕ)
  let inclusion : cell ⟶ (sample.total cZ).X (1 : ℤ) := sample.ιTotal cZ 0 1 1 rfl
  have h := sample.d₁_eq cZ (i₁ := (1 : ℤ)) (i₁' := (0 : ℤ)) rfl (1 : ℕ) 1 rfl
  change _ = (1 : ℤˣ) • (edge ≫ inclusion) at h
  have edge_id : edge = 𝟙 cell := coefficientAtOne
  have hcomp : edge ≫ inclusion = inclusion :=
    (congrArg (fun f : cell ⟶ cell => f ≫ inclusion) edge_id).trans (Category.id_comp inclusion)
  have hsign : (1 : ℤˣ) • (edge ≫ inclusion) = inclusion :=
    (congrArg (fun f : cell ⟶ (sample.total cZ).X (1 : ℤ) => (1 : ℤˣ) • f) hcomp).trans
      (one_smul (ℤˣ) inclusion)
  exact h.trans hsign

private theorem resolutionSigned :
    sample.d₂ cZ (1 : ℤ) (1 : ℕ) (1 : ℤ) = -sample.ιTotal cZ 1 0 1 rfl := by
  let edge : cell ⟶ cell := (sample.X (1 : ℤ)).d (1 : ℕ) 0
  let inclusion : cell ⟶ (sample.total cZ).X (1 : ℤ) := sample.ιTotal cZ 1 0 1 rfl
  have h := sample.d₂_eq cZ (1 : ℤ) (i₂ := (1 : ℕ)) (i₂' := (0 : ℕ)) rfl 1 rfl
  change _ = (1 : ℤ).negOnePow • (edge ≫ inclusion) at h
  have edge_id : edge = 𝟙 cell := resolutionAtOne
  have hcomp : edge ≫ inclusion = inclusion :=
    (congrArg (fun f : cell ⟶ cell => f ≫ inclusion) edge_id).trans (Category.id_comp inclusion)
  have hsign : (1 : ℤ).negOnePow • inclusion = -inclusion := by
    rw [Int.negOnePow_one, Units.neg_smul, one_smul]
  exact h.trans
    ((congrArg (fun f : cell ⟶ (sample.total cZ).X (1 : ℤ) => (1 : ℤ).negOnePow • f) hcomp).trans
      hsign)

-- The coefficient edge has sign +1 on the diagonal from (1, 1) to (0, 1).
example :
    (((sample.ιTotal cZ 1 1 2 rfl ≫ sample.D₁ cZ 2 1) ≫ projection 0 1 1).unop :
      AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ) (3 : ℤ) = (3 : ℤ) := by
  have h₁ : sample.ιTotal cZ 1 1 2 rfl ≫ sample.D₁ cZ 2 1 = sample.ιTotal cZ 0 1 1 rfl :=
    (sample.ι_D₁ cZ 2 1 1 1 rfl).trans coefficientSigned
  have h : (sample.ιTotal cZ 1 1 2 rfl ≫ sample.D₁ cZ 2 1) ≫ projection 0 1 1 = 𝟙 cell :=
    (congrArg (fun f => f ≫ projection 0 1 1) h₁).trans (summand_projection 0 1 1 rfl)
  exact (congrArg (fun f : cell ⟶ cell => f.unop (3 : ℤ)) h).trans rfl

-- The resolution edge has sign -1 on the diagonal from (1, 1) to (1, 0).
example :
    (((sample.ιTotal cZ 1 1 2 rfl ≫ sample.D₂ cZ 2 1) ≫ projection 1 0 1).unop :
      AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ) (3 : ℤ) = (-3 : ℤ) := by
  have h₂ : sample.ιTotal cZ 1 1 2 rfl ≫ sample.D₂ cZ 2 1 = -sample.ιTotal cZ 1 0 1 rfl :=
    (sample.ι_D₂ cZ 2 1 1 1 rfl).trans resolutionSigned
  have h : (sample.ιTotal cZ 1 1 2 rfl ≫ sample.D₂ cZ 2 1) ≫ projection 1 0 1 = -(𝟙 cell) :=
    (congrArg (fun f => f ≫ projection 1 0 1) h₂).trans
      ((Preadditive.neg_comp _ _).trans
        (congrArg Neg.neg (summand_projection 1 0 1 rfl)))
  exact (congrArg (fun f : cell ⟶ cell => f.unop (3 : ℤ)) h).trans (by
    rw [CategoryTheory.unop_neg] <;> rfl)

private theorem coefficientNegative (q : ℤ) (hq : q < 0) : IsZero (sample.X q) := by
  cases q with
  | ofNat n => exact (not_lt_of_ge (Int.natCast_nonneg n) hq).elim
  | negSucc n =>
      change IsZero (0 : ChainComplex (AddCommGrpCat.{0}ᵒᵖ) ℕ)
      exact CategoryTheory.Limits.isZero_zero _

private abbrev extended := extendResolutionAxis sample

local instance (B : HomologicalComplex₂ (AddCommGrpCat.{0}ᵒᵖ) cZ cZ) : B.HasTotal cZ := by
  intro n
  infer_instance

private theorem coefficientNegative_after_flip (q p : ℤ) (hp : p < 0) :
    IsZero ((extended.flip.X q).X p) := by
  change IsZero ((extended.X p).X q)
  exact (HomologicalComplex.eval (AddCommGrpCat.{0}ᵒᵖ) cZ q).map_isZero
    (((e).extendFunctor (AddCommGrpCat.{0}ᵒᵖ)).map_isZero (coefficientNegative p hp))

-- Truncating the resolution axis recovers its total from the extended bicomplex.
example : (restrictResolutionAxis extended).total cZ ≅ extended.total cZ :=
  restrictResolutionTotalIso extended (extendResolutionAxis_isZero_of_neg sample)

-- The other restriction applies to the actual flip, with the original coefficient support.
example : (restrictResolutionAxis extended.flip).total cZ ≅ extended.flip.total cZ :=
  restrictResolutionTotalIso extended.flip coefficientNegative_after_flip

-- The transposed mixed product total uses the actual extension on the natural axis.
example : (sample.flip.total cZ).unop ≅ (extended.total cZ).unop :=
  resolutionProductTotalFlipIso sample ≪≫ resolutionProductTotalExtensionIso sample

-- The retained coordinate (1, 1) is the canonical native summand under extension.
example :
    sample.ιTotal cZ (1 : ℤ) (1 : ℕ) (2 : ℤ) rfl ≫
        (extendResolutionTotalIso sample).hom.f (2 : ℤ) =
      ((sample.X (1 : ℤ)).extendXIso e (show (e).f (1 : ℕ) = (1 : ℤ) from rfl)).inv ≫
        extended.ιTotal cZ (1 : ℤ) (1 : ℤ) (2 : ℤ) rfl :=
  ι_extendResolutionTotalIso_hom_f sample (1 : ℤ) (1 : ℕ) (2 : ℤ) rfl

end MathlibExtTest.CartanEilenberg.MixedResolutionTotal
