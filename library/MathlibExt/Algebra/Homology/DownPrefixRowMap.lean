/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DownPrefixProjectorRowDecomposition
public import MathlibExt.Algebra.Homology.ProductPrefixTails
public import Mathlib.CategoryTheory.Linear.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# The actual retained-prefix projection to its horizontal row

Native total injections compute the signed differential followed by the
row coordinate. The horizontal coefficient is one; every vertical piece
from a retained resolution degree misses row p. The resulting prefix
projection is therefore a genuine chain map.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits

private lemma down_next_eq_sub_one (i : ℤ) : (ComplexShape.down ℤ).next i = i - 1 := by
  have h : (ComplexShape.down ℤ).Rel i (i - 1) := by
    change (i - 1) + 1 = i
    omega
  have h' : (ComplexShape.down ℤ).symm.prev i = i - 1 :=
    (ComplexShape.down ℤ).symm.prev_eq' h
  change (ComplexShape.down ℤ).next i = i - 1 at h'
  exact h'

section

variable {C : Type*} [Category* C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

private lemma gradedRowProjection_zero (p i j m : ℤ) (hj : j ≠ p) :
    K.toGradedObject.ιMapObjOrZero
        (ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ))
        (i, j) m ≫ K.downTotalRowProjection p m = 0 := by
  by_cases h : ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ)
      (ComplexShape.down ℤ) (i, j) = m
  · rw [CategoryTheory.GradedObject.ιMapObjOrZero_eq _ _ _ _ h]
    change K.ιTotal (ComplexShape.down ℤ) i j m h ≫ K.downTotalRowProjection p m = 0
    exact K.ι_downTotalRowProjection_of_ne p i j m h hj
  · rw [CategoryTheory.GradedObject.ιMapObjOrZero_eq_zero _ _ _ _ h, Limits.zero_comp]

private lemma down_d₁_rowProjection_zero (p i j m : ℤ) (hj : j ≠ p) :
    K.d₁ (ComplexShape.down ℤ) i j m ≫ K.downTotalRowProjection p m = 0 := by
  let f : (K.X i).X j ⟶ (K.X ((ComplexShape.down ℤ).next i)).X j :=
    (K.d i ((ComplexShape.down ℤ).next i)).f j
  let u : (K.X ((ComplexShape.down ℤ).next i)).X j ⟶ (K.total (ComplexShape.down ℤ)).X m :=
    K.ιTotalOrZero (ComplexShape.down ℤ) ((ComplexShape.down ℤ).next i) j m
  let r := K.downTotalRowProjection p m
  let ε : ℤ := (ComplexShape.down ℤ).ε₁ (ComplexShape.down ℤ) (ComplexShape.down ℤ) (i, j)
  change (ε • (f ≫ u)) ≫ r = 0
  have hu : u ≫ r = 0 := gradedRowProjection_zero K p ((ComplexShape.down ℤ).next i) j m hj
  rw [Preadditive.zsmul_comp (f ≫ u) r ε, Category.assoc, hu, Limits.comp_zero, smul_zero]

private lemma down_d₂_rowProjection_zero (p i j m : ℤ) (hj : j ≤ p) :
    K.d₂ (ComplexShape.down ℤ) i j m ≫ K.downTotalRowProjection p m = 0 := by
  have hj' : (ComplexShape.down ℤ).next j ≠ p := by
    rw [down_next_eq_sub_one]
    omega
  let f : (K.X i).X j ⟶ (K.X i).X ((ComplexShape.down ℤ).next j) :=
    (K.X i).d j ((ComplexShape.down ℤ).next j)
  let u : (K.X i).X ((ComplexShape.down ℤ).next j) ⟶ (K.total (ComplexShape.down ℤ)).X m :=
    K.ιTotalOrZero (ComplexShape.down ℤ) i ((ComplexShape.down ℤ).next j) m
  let r := K.downTotalRowProjection p m
  let ε : ℤ := (ComplexShape.down ℤ).ε₂ (ComplexShape.down ℤ) (ComplexShape.down ℤ) (i, j)
  change (ε • (f ≫ u)) ≫ r = 0
  have hu : u ≫ r = 0 := gradedRowProjection_zero K p i ((ComplexShape.down ℤ).next j) m hj'
  rw [Preadditive.zsmul_comp (f ≫ u) r ε, Category.assoc, hu, Limits.comp_zero, smul_zero]

private lemma down_d₁_rowProjection (p n m : ℤ) (hnm : m + 1 = n) :
    K.d₁ (ComplexShape.down ℤ) (n - p) p m ≫ K.downTotalRowProjection p m =
      (K.d (n - p) (m - p)).f p := by
  have hnext : (ComplexShape.down ℤ).next (n - p) = m - p := by
    rw [down_next_eq_sub_one]
    omega
  have hπ : ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ)
      (ComplexShape.down ℤ) (m - p, p) = m := by
    change (m - p) + p = m
    omega
  dsimp only [HomologicalComplex₂.d₁]
  change ((1 : ℤˣ) • ((K.d (n - p) ((ComplexShape.down ℤ).next (n - p))).f p ≫
      K.toGradedObject.ιMapObjOrZero
        (ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ))
        ((ComplexShape.down ℤ).next (n - p), p) m)) ≫ K.downTotalRowProjection p m = _
  rw [hnext, CategoryTheory.GradedObject.ιMapObjOrZero_eq _ _ _ _ hπ]
  change ((1 : ℤˣ) • ((K.d (n - p) (m - p)).f p ≫
      K.downTotalRowInclusion p m)) ≫ K.downTotalRowProjection p m = _
  rw [one_smul]
  let f : (K.downIntegerRowComplex p).X n ⟶ (K.downIntegerRowComplex p).X m :=
    (K.d (n - p) (m - p)).f p
  change (f ≫ K.downTotalRowInclusion p m) ≫ K.downTotalRowProjection p m = f
  rw [Category.assoc, K.downTotalRowInclusion_projection, Category.comp_id]

lemma downTotalPrefixRowProjection_comm (p n m : ℤ) :
    K.totalTermProjector (ComplexShape.down ℤ) (fun j => j ≤ p) n ≫
        (K.total (ComplexShape.down ℤ)).d n m ≫ K.downTotalRowProjection p m =
      K.downTotalRowProjection p n ≫ (K.downIntegerRowComplex p).d n m := by
  classical
  by_cases hrel : (ComplexShape.down ℤ).Rel n m
  · have hnm : m + 1 = n := by change m + 1 = n at hrel; exact hrel
    apply HomologicalComplex₂.total.hom_ext
    intro i j hi
    simp only [← Category.assoc]
    dsimp only [totalTermProjector]
    rw [HomologicalComplex₂.ι_totalDesc]
    by_cases hj : j ≤ p
    · simp only [hj, ↓reduceIte, ↓reduceDIte]
      change (K.ιTotal (ComplexShape.down ℤ) i j n hi ≫
          (K.D₁ (ComplexShape.down ℤ) n m + K.D₂ (ComplexShape.down ℤ) n m)) ≫
          K.downTotalRowProjection p m =
        (K.ιTotal (ComplexShape.down ℤ) i j n hi ≫ K.downTotalRowProjection p n) ≫
          (K.downIntegerRowComplex p).d n m
      rw [Preadditive.comp_add, Preadditive.add_comp,
        K.ι_D₁ (ComplexShape.down ℤ) n m i j hi, K.ι_D₂ (ComplexShape.down ℤ) n m i j hi]
      by_cases he : j = p
      · subst j
        have hi' : i = n - p := by change i + p = n at hi; omega
        subst i
        rw [down_d₁_rowProjection K p n m hnm,
          down_d₂_rowProjection_zero K p (n - p) p m (le_refl p)]
        let d := (K.downIntegerRowComplex p).d n m
        change d + 0 = (K.downTotalRowInclusion p n ≫ K.downTotalRowProjection p n) ≫ d
        rw [add_zero, K.downTotalRowInclusion_projection, Category.id_comp]
      · rw [down_d₁_rowProjection_zero K p i j m he,
          down_d₂_rowProjection_zero K p i j m hj, zero_add,
          K.ι_downTotalRowProjection_of_ne p i j n hi he, Limits.zero_comp]
    · have he : j ≠ p := by omega
      simp only [hj, ↓reduceIte, ↓reduceDIte, Limits.zero_comp]
      rw [K.ι_downTotalRowProjection_of_ne p i j n hi he, Limits.zero_comp]
  · rw [(K.total (ComplexShape.down ℤ)).shape n m hrel,
      (K.downIntegerRowComplex p).shape n m hrel,
      Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]

lemma downPrefixRowProjection_comm (p n m : ℤ) :
    K.downPrefixRowProjection p n ≫ (K.downIntegerRowComplex p).d n m =
      (K.totalPrefixComplex (ComplexShape.down ℤ) p).d n m ≫
        K.downPrefixRowProjection p m := by
  let P := K.totalTermProjector (ComplexShape.down ℤ) (fun j => j ≤ p) n
  have hs : (K.totalPrefixInclusion (ComplexShape.down ℤ) p).f n ≫ P =
      (K.totalPrefixInclusion (ComplexShape.down ℤ) p).f n := by
    change image.ι P ≫ P = image.ι P
    calc
      image.ι P ≫ P = image.ι P ≫ (factorThruImage P ≫ image.ι P) := by rw [image.fac]
      _ = (image.ι P ≫ factorThruImage P) ≫ image.ι P := (Category.assoc _ _ _).symm
      _ = image.ι P := by
        rw [image_inclusion_projection P
          (K.totalTermProjector_idempotent (ComplexShape.down ℤ) (fun j => j ≤ p) n),
          Category.id_comp]
  let s (i : ℤ) := (K.totalPrefixInclusion (ComplexShape.down ℤ) p).f i
  let r (i : ℤ) := K.downTotalRowProjection p i
  let dTotal := (K.total (ComplexShape.down ℤ)).d n m
  let dPrefix := (K.totalPrefixComplex (ComplexShape.down ℤ) p).d n m
  let dRow := (K.downIntegerRowComplex p).d n m
  change (s n ≫ r n) ≫ dRow = dPrefix ≫ (s m ≫ r m)
  have hProjection : P ≫ dTotal ≫ r m = r n ≫ dRow :=
    K.downTotalPrefixRowProjection_comm p n m
  have hInclusion : s n ≫ dTotal = dPrefix ≫ s m :=
    (K.totalPrefixInclusion (ComplexShape.down ℤ) p).comm n m
  calc
    _ = s n ≫ (r n ≫ dRow) := Category.assoc _ _ _
    _ = s n ≫ (P ≫ dTotal ≫ r m) := congrArg (fun f => s n ≫ f) hProjection.symm
    _ = (s n ≫ P) ≫ (dTotal ≫ r m) := (Category.assoc _ _ _).symm
    _ = s n ≫ (dTotal ≫ r m) := congrArg (fun f => f ≫ (dTotal ≫ r m)) hs
    _ = (s n ≫ dTotal) ≫ r m := (Category.assoc _ _ _).symm
    _ = (dPrefix ≫ s m) ≫ r m := congrArg (fun f => f ≫ r m) hInclusion
    _ = _ := Category.assoc _ _ _

noncomputable def downPrefixRowMap (p : ℤ) :
    K.totalPrefixComplex (ComplexShape.down ℤ) p ⟶ K.downIntegerRowComplex p where
  f := K.downPrefixRowProjection p
  comm' n m _ := K.downPrefixRowProjection_comm p n m

end

section

variable {D : Type*} [Category* D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

noncomputable def productRowPrefixInclusion (p : ℤ) :
    K.productIntegerRowComplex p ⟶ K.productPrefixComplex (ComplexShape.down ℤ) p :=
  (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map ((K.downPrefixRowMap p).op)

lemma productRowPrefixInclusion_f (p n : ℤ) :
    (K.productRowPrefixInclusion p).f n = (K.downPrefixRowProjection p n).unop := rfl

end

end HomologicalComplex₂
