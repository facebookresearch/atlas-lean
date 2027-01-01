/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplex

/-!
# Actual retained-coordinate projectors on a total term

The supplied total-object coproduct defines a projector by retaining selected
second coordinates and using zero on the others. The construction acts on
one total degree. Differential stability is a separate property for the
prefix-complex construction.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C]
  {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (K : HomologicalComplex₂ C c₁ c₂)
  (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂]
  [DecidableEq I₁₂] [K.HasTotal c₁₂]

/-- The actual full-total desc retains the specified second-coordinate terms. -/
noncomputable def totalTermProjector (keep : I₂ → Prop) (n : I₁₂) :
    (K.total c₁₂).X n ⟶ (K.total c₁₂).X n := by
  letI : DecidablePred keep := fun i => Classical.propDecidable (keep i)
  exact K.totalDesc (c₁₂ := c₁₂) (fun i₁ i₂ h =>
    if keep i₂ then K.ιTotal c₁₂ i₁ i₂ n h else 0)

lemma ι_totalTermProjector_of_keep (keep : I₂ → Prop) (n : I₁₂)
    (i₁ : I₁) (i₂ : I₂) (h : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n)
    (hi : keep i₂) :
    K.ιTotal c₁₂ i₁ i₂ n h ≫ K.totalTermProjector c₁₂ keep n =
      K.ιTotal c₁₂ i₁ i₂ n h := by
  dsimp only [totalTermProjector]
  rw [HomologicalComplex₂.ι_totalDesc, if_pos hi]

lemma ι_totalTermProjector_of_not_keep (keep : I₂ → Prop) (n : I₁₂)
    (i₁ : I₁) (i₂ : I₂) (h : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n)
    (hi : ¬keep i₂) :
    K.ιTotal c₁₂ i₁ i₂ n h ≫ K.totalTermProjector c₁₂ keep n = 0 := by
  dsimp only [totalTermProjector]
  rw [HomologicalComplex₂.ι_totalDesc, if_neg hi]

/-- Retaining a set of coordinates twice is idempotent. -/
lemma totalTermProjector_idempotent (keep : I₂ → Prop) (n : I₁₂) :
    K.totalTermProjector c₁₂ keep n ≫ K.totalTermProjector c₁₂ keep n =
      K.totalTermProjector c₁₂ keep n := by
  letI : DecidablePred keep := fun i => Classical.propDecidable (keep i)
  let p := K.totalTermProjector c₁₂ keep n
  change p ≫ p = p
  apply HomologicalComplex₂.total.hom_ext (K := K) (c₁₂ := c₁₂)
  intro i₁ i₂ h
  by_cases hi : keep i₂
  · have hp : K.ιTotal c₁₂ i₁ i₂ n h ≫ p = K.ιTotal c₁₂ i₁ i₂ n h :=
      K.ι_totalTermProjector_of_keep c₁₂ keep n i₁ i₂ h hi
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ p) hp)
  · have hp : K.ιTotal c₁₂ i₁ i₂ n h ≫ p = 0 :=
      K.ι_totalTermProjector_of_not_keep c₁₂ keep n i₁ i₂ h hi
    calc
      _ = (K.ιTotal c₁₂ i₁ i₂ n h ≫ p) ≫ p := (Category.assoc _ _ _).symm
      _ = 0 ≫ p := congrArg (fun f => f ≫ p) hp
      _ = 0 := by simp only [Limits.zero_comp]
      _ = K.ιTotal c₁₂ i₁ i₂ n h ≫ p := hp.symm

/-- Nested retained-coordinate projectors compose to the smaller projector. -/
lemma totalTermProjector_comp_of_le (keep keep' : I₂ → Prop)
    (hle : ∀ i, keep i → keep' i) (n : I₁₂) :
    K.totalTermProjector c₁₂ keep n ≫ K.totalTermProjector c₁₂ keep' n =
      K.totalTermProjector c₁₂ keep n := by
  letI : DecidablePred keep := fun i => Classical.propDecidable (keep i)
  let p := K.totalTermProjector c₁₂ keep n
  let q := K.totalTermProjector c₁₂ keep' n
  change p ≫ q = p
  apply HomologicalComplex₂.total.hom_ext (K := K) (c₁₂ := c₁₂)
  intro i₁ i₂ h
  by_cases hi : keep i₂
  · have hp : K.ιTotal c₁₂ i₁ i₂ n h ≫ p = K.ιTotal c₁₂ i₁ i₂ n h :=
      K.ι_totalTermProjector_of_keep c₁₂ keep n i₁ i₂ h hi
    have hq : K.ιTotal c₁₂ i₁ i₂ n h ≫ q = K.ιTotal c₁₂ i₁ i₂ n h :=
      K.ι_totalTermProjector_of_keep c₁₂ keep' n i₁ i₂ h (hle i₂ hi)
    calc
      _ = (K.ιTotal c₁₂ i₁ i₂ n h ≫ p) ≫ q := (Category.assoc _ _ _).symm
      _ = K.ιTotal c₁₂ i₁ i₂ n h ≫ q := congrArg (fun f => f ≫ q) hp
      _ = K.ιTotal c₁₂ i₁ i₂ n h := hq
      _ = K.ιTotal c₁₂ i₁ i₂ n h ≫ p := hp.symm
  · have hp : K.ιTotal c₁₂ i₁ i₂ n h ≫ p = 0 :=
      K.ι_totalTermProjector_of_not_keep c₁₂ keep n i₁ i₂ h hi
    calc
      _ = (K.ιTotal c₁₂ i₁ i₂ n h ≫ p) ≫ q := (Category.assoc _ _ _).symm
      _ = 0 ≫ q := congrArg (fun f => f ≫ q) hp
      _ = 0 := by simp only [Limits.zero_comp]
      _ = K.ιTotal c₁₂ i₁ i₂ n h ≫ p := hp.symm

end HomologicalComplex₂
