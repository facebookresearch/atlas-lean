/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalTermProjector

/-!
# Stability of actual signed total differentials under coordinate projectors

A predicate closed under the second complex shape retains both signed pieces
of a total differential. The integer-unit signs are the original native ones.
The full total-object injection equations prove stability of the projector's
image, using only the supplied HasTotal.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C]
  {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (K : HomologicalComplex₂ C c₁ c₂)
  (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂]
  [DecidableEq I₁₂] [K.HasTotal c₁₂]

lemma ιMapObjOrZero_totalTermProjector (keep : I₂ → Prop)
    (i₁ : I₁) (i₂ : I₂) (n : I₁₂) (hi : keep i₂) :
    K.toGradedObject.ιMapObjOrZero (ComplexShape.π c₁ c₂ c₁₂) (i₁, i₂) n ≫
        K.totalTermProjector c₁₂ keep n =
      K.toGradedObject.ιMapObjOrZero (ComplexShape.π c₁ c₂ c₁₂) (i₁, i₂) n := by
  change K.ιTotalOrZero c₁₂ i₁ i₂ n ≫ K.totalTermProjector c₁₂ keep n =
    K.ιTotalOrZero c₁₂ i₁ i₂ n
  by_cases h : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n
  · rw [K.ιTotalOrZero_eq c₁₂ i₁ i₂ n h]
    exact K.ι_totalTermProjector_of_keep c₁₂ keep n i₁ i₂ h hi
  · rw [K.ιTotalOrZero_eq_zero c₁₂ i₁ i₂ n h, Limits.zero_comp]

lemma d₁_totalTermProjector (keep : I₂ → Prop)
    (i₁ : I₁) (i₂ : I₂) (n : I₁₂) (hi : keep i₂) :
    K.d₁ c₁₂ i₁ i₂ n ≫ K.totalTermProjector c₁₂ keep n = K.d₁ c₁₂ i₁ i₂ n := by
  let f : (K.X i₁).X i₂ ⟶ (K.X (c₁.next i₁)).X i₂ :=
    (K.d i₁ (c₁.next i₁)).f i₂
  let u : (K.X (c₁.next i₁)).X i₂ ⟶ (K.total c₁₂).X n :=
    K.ιTotalOrZero c₁₂ (c₁.next i₁) i₂ n
  let p := K.totalTermProjector c₁₂ keep n
  let ε := ComplexShape.ε₁ c₁ c₂ c₁₂ (i₁, i₂)
  change (ε • (f ≫ u)) ≫ p = ε • (f ≫ u)
  have hu : u ≫ p = u :=
    K.ιMapObjOrZero_totalTermProjector c₁₂ keep (c₁.next i₁) i₂ n hi
  rw [CategoryTheory.Linear.units_smul_comp, Category.assoc, hu]

lemma d₂_totalTermProjector (keep : I₂ → Prop)
    (hclosed : ∀ i j, c₂.Rel i j → keep i → keep j)
    (i₁ : I₁) (i₂ : I₂) (n : I₁₂) (hi : keep i₂) :
    K.d₂ c₁₂ i₁ i₂ n ≫ K.totalTermProjector c₁₂ keep n = K.d₂ c₁₂ i₁ i₂ n := by
  let f : (K.X i₁).X i₂ ⟶ (K.X i₁).X (c₂.next i₂) :=
    (K.X i₁).d i₂ (c₂.next i₂)
  let u : (K.X i₁).X (c₂.next i₂) ⟶ (K.total c₁₂).X n :=
    K.ιTotalOrZero c₁₂ i₁ (c₂.next i₂) n
  let p := K.totalTermProjector c₁₂ keep n
  let ε := ComplexShape.ε₂ c₁ c₂ c₁₂ (i₁, i₂)
  change (ε • (f ≫ u)) ≫ p = ε • (f ≫ u)
  by_cases hrel : c₂.Rel i₂ (c₂.next i₂)
  · have hu : u ≫ p = u :=
      K.ιMapObjOrZero_totalTermProjector c₁₂ keep i₁ (c₂.next i₂) n
        (hclosed i₂ (c₂.next i₂) hrel hi)
    rw [CategoryTheory.Linear.units_smul_comp, Category.assoc, hu]
  · have hzero : f = 0 := (K.X i₁).shape i₂ (c₂.next i₂) hrel
    simp only [hzero, Limits.zero_comp, smul_zero]

/-- The image of the retained-coordinate projector is stable under the actual signed differential. -/
lemma totalTermProjector_d_stable (keep : I₂ → Prop)
    (hclosed : ∀ i j, c₂.Rel i j → keep i → keep j) (n m : I₁₂) :
    K.totalTermProjector c₁₂ keep n ≫ (K.total c₁₂).d n m ≫
        K.totalTermProjector c₁₂ keep m =
      K.totalTermProjector c₁₂ keep n ≫ (K.total c₁₂).d n m := by
  letI : DecidablePred keep := fun i => Classical.propDecidable (keep i)
  let p := K.totalTermProjector c₁₂ keep n
  let q := K.totalTermProjector c₁₂ keep m
  let d := (K.total c₁₂).d n m
  change p ≫ d ≫ q = p ≫ d
  apply HomologicalComplex₂.total.hom_ext (K := K) (c₁₂ := c₁₂)
  intro i₁ i₂ h
  let u : (K.X i₁).X i₂ ⟶ (K.total c₁₂).X n := K.ιTotal c₁₂ i₁ i₂ n h
  change u ≫ (p ≫ d ≫ q) = u ≫ (p ≫ d)
  by_cases hi : keep i₂
  · have hp : u ≫ p = u := K.ι_totalTermProjector_of_keep c₁₂ keep n i₁ i₂ h hi
    have hd : d = K.D₁ c₁₂ n m + K.D₂ c₁₂ n m := rfl
    have hf : (u ≫ d) ≫ q = u ≫ d := by
      calc
        _ = ((u ≫ K.D₁ c₁₂ n m) + (u ≫ K.D₂ c₁₂ n m)) ≫ q := by
          rw [hd, Preadditive.comp_add]
        _ = (u ≫ K.D₁ c₁₂ n m) ≫ q + (u ≫ K.D₂ c₁₂ n m) ≫ q :=
          Preadditive.add_comp ((K.X i₁).X i₂) ((K.total c₁₂).X m) ((K.total c₁₂).X m)
            (u ≫ K.D₁ c₁₂ n m) (u ≫ K.D₂ c₁₂ n m) q
        _ = K.d₁ c₁₂ i₁ i₂ m ≫ q + K.d₂ c₁₂ i₁ i₂ m ≫ q := by
          rw [HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
        _ = K.d₁ c₁₂ i₁ i₂ m + K.d₂ c₁₂ i₁ i₂ m := by
          rw [K.d₁_totalTermProjector c₁₂ keep i₁ i₂ m hi,
            K.d₂_totalTermProjector c₁₂ keep hclosed i₁ i₂ m hi]
        _ = u ≫ d := by
          rw [hd, Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
    calc
      u ≫ (p ≫ d ≫ q) = ((u ≫ p) ≫ d) ≫ q := by simp only [Category.assoc]
      _ = (u ≫ d) ≫ q := congrArg (fun f => (f ≫ d) ≫ q) hp
      _ = u ≫ d := hf
      _ = (u ≫ p) ≫ d := congrArg (fun f => f ≫ d) hp.symm
      _ = u ≫ (p ≫ d) := Category.assoc _ _ _
  · have hp : u ≫ p = 0 := K.ι_totalTermProjector_of_not_keep c₁₂ keep n i₁ i₂ h hi
    calc
      u ≫ (p ≫ d ≫ q) = ((u ≫ p) ≫ d) ≫ q := by simp only [Category.assoc]
      _ = (u ≫ p) ≫ d := by simp only [hp, Limits.zero_comp]
      _ = u ≫ (p ≫ d) := Category.assoc _ _ _

end HomologicalComplex₂
