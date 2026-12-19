/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic

/-! Finite prefixes of chain complexes indexed by the natural numbers. -/

@[expose] public noncomputable section

open CategoryTheory Limits
open scoped ZeroObject

namespace ChainComplex

universe u v

variable {D : Type u} [Category.{v} D]

private lemma prefix_transport_comp_eq_zero [HasZeroMorphisms D]
    {X₀ X₁ X₂ Y₀ Y₁ Y₂ : D}
    (e₀ : X₀ = Y₀) (e₁ : X₁ = Y₁) (e₂ : X₂ = Y₂)
    (f : Y₂ ⟶ Y₁) (g : Y₁ ⟶ Y₀) (h : f ≫ g = 0) :
    (eqToHom e₂ ≫ f ≫ eqToHom e₁.symm) ≫
      (eqToHom e₁ ≫ g ≫ eqToHom e₀.symm) = 0 := by
  cases e₀
  cases e₁
  cases e₂
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

private lemma prefix_transport_comm
    {X₁ X₀ Y₁ Y₀ Z₁ Z₀ : D}
    (e₁ : X₁ = Y₁) (e₀ : X₀ = Y₀)
    (f₁ : Z₁ = Y₁) (f₀ : Z₀ = Y₀) (d : Y₁ ⟶ Y₀) :
    (eqToHom e₁ ≫ eqToHom f₁.symm) ≫
      (eqToHom f₁ ≫ d ≫ eqToHom f₀.symm) =
    (eqToHom e₁ ≫ d ≫ eqToHom e₀.symm) ≫
      (eqToHom e₀ ≫ eqToHom f₀.symm) := by
  cases e₁
  cases e₀
  cases f₁
  cases f₀
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

variable [HasZeroMorphisms D] [HasZeroObject D]

/-- The terms retained in the prefix ending at degree N. -/
noncomputable def rowPrefixX (Q : ChainComplex D ℕ) (N q : ℕ) : D :=
  if q ≤ N then Q.X q else 0

lemma rowPrefixX_of_le (Q : ChainComplex D ℕ) (N q : ℕ) (h : q ≤ N) :
    rowPrefixX Q N q = Q.X q := by
  simp only [rowPrefixX, if_pos h]

lemma rowPrefixX_of_not_le (Q : ChainComplex D ℕ) (N q : ℕ) (h : ¬q ≤ N) :
    rowPrefixX Q N q = 0 := by
  simp only [rowPrefixX, if_neg h]

/-- A retained differential is transported from Q; all other differentials vanish. -/
noncomputable def rowPrefixD (Q : ChainComplex D ℕ) (N q : ℕ) :
    rowPrefixX Q N (q + 1) ⟶ rowPrefixX Q N q :=
  if h : q + 1 ≤ N then
    eqToHom (rowPrefixX_of_le Q N (q + 1) h) ≫ Q.d (q + 1) q ≫
      eqToHom (rowPrefixX_of_le Q N q (Nat.le_trans (Nat.le_succ q) h)).symm
  else 0

lemma rowPrefixD_sq (Q : ChainComplex D ℕ) (N q : ℕ) :
    rowPrefixD Q N (q + 1) ≫ rowPrefixD Q N q = 0 := by
  by_cases h₂ : q + 2 ≤ N
  · have h₁ : q + 1 ≤ N := Nat.le_trans (Nat.le_succ (q + 1)) h₂
    have h₀ : q ≤ N := Nat.le_trans (Nat.le_succ q) h₁
    simp only [rowPrefixD, dif_pos h₂, dif_pos h₁]
    exact prefix_transport_comp_eq_zero
      (rowPrefixX_of_le Q N q h₀)
      (rowPrefixX_of_le Q N (q + 1) h₁)
      (rowPrefixX_of_le Q N (q + 2) h₂)
      (Q.d (q + 2) (q + 1)) (Q.d (q + 1) q)
      (Q.d_comp_d (q + 2) (q + 1) q)
  · simp only [rowPrefixD, dif_neg h₂, Limits.zero_comp]

/-- The chain complex formed by the first N+1 terms of Q. -/
noncomputable def rowPrefix (Q : ChainComplex D ℕ) (N : ℕ) : ChainComplex D ℕ :=
  ChainComplex.of (rowPrefixX Q N) (rowPrefixD Q N) (rowPrefixD_sq Q N)

@[simp] lemma rowPrefix_X (Q : ChainComplex D ℕ) (N q : ℕ) :
    (rowPrefix Q N).X q = rowPrefixX Q N q := rfl

/-- The inclusion of a finite prefix in Q. -/
noncomputable def rowPrefixι (Q : ChainComplex D ℕ) (N : ℕ) : rowPrefix Q N ⟶ Q :=
  ChainComplex.ofHom
    (fun q => if h : q ≤ N then eqToHom (rowPrefixX_of_le Q N q h) else 0)
    (by
      intro q
      by_cases h₁ : q + 1 ≤ N
      · have h₀ : q ≤ N := Nat.le_trans (Nat.le_succ q) h₁
        simp only [rowPrefix, ChainComplex.of_d, rowPrefixD, dif_pos h₁, dif_pos h₀]
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
          (prefix_transport_comm
            (rowPrefixX_of_le Q N (q + 1) h₁)
            (rowPrefixX_of_le Q N q h₀)
            (rfl : Q.X (q + 1) = Q.X (q + 1))
            (rfl : Q.X q = Q.X q) (Q.d (q + 1) q))
      · simp only [rowPrefix, ChainComplex.of_d, rowPrefixD, dif_neg h₁,
          Limits.zero_comp])

/-- The inclusion obtained by retaining one further row. -/
noncomputable def rowPrefixStep (Q : ChainComplex D ℕ) (N : ℕ) :
    rowPrefix Q N ⟶ rowPrefix Q (N + 1) :=
  ChainComplex.ofHom
    (fun q => if h : q ≤ N then
      eqToHom (rowPrefixX_of_le Q N q h) ≫
        eqToHom (rowPrefixX_of_le Q (N + 1) q
          (Nat.le_trans h (Nat.le_succ N))).symm
      else 0)
    (by
      intro q
      by_cases h₁ : q + 1 ≤ N
      · have h₀ : q ≤ N := Nat.le_trans (Nat.le_succ q) h₁
        have h₁' : q + 1 ≤ N + 1 := Nat.le_trans h₁ (Nat.le_succ N)
        have h₀' : q ≤ N + 1 := Nat.le_trans h₀ (Nat.le_succ N)
        simp only [rowPrefix, ChainComplex.of_d, rowPrefixD,
          dif_pos h₁, dif_pos h₀, dif_pos h₁', dif_pos h₀']
        exact prefix_transport_comm
          (rowPrefixX_of_le Q N (q + 1) h₁)
          (rowPrefixX_of_le Q N q h₀)
          (rowPrefixX_of_le Q (N + 1) (q + 1) h₁')
          (rowPrefixX_of_le Q (N + 1) q h₀') (Q.d (q + 1) q)
      · simp only [rowPrefix, ChainComplex.of_d, rowPrefixD, dif_neg h₁,
          Limits.zero_comp])

lemma rowPrefixι_f_of_le (Q : ChainComplex D ℕ) (N q : ℕ) (h : q ≤ N) :
    (rowPrefixι Q N).f q = eqToHom (rowPrefixX_of_le Q N q h) := by
  simp only [rowPrefixι, dif_pos h]

lemma rowPrefixι_f_of_not_le (Q : ChainComplex D ℕ) (N q : ℕ) (h : ¬q ≤ N) :
    (rowPrefixι Q N).f q = 0 := by
  simp only [rowPrefixι, dif_neg h]

lemma rowPrefixStep_f_of_le (Q : ChainComplex D ℕ) (N q : ℕ) (h : q ≤ N) :
    (rowPrefixStep Q N).f q =
      eqToHom (rowPrefixX_of_le Q N q h) ≫
        eqToHom (rowPrefixX_of_le Q (N + 1) q
          (Nat.le_trans h (Nat.le_succ N))).symm := by
  simp only [rowPrefixStep, dif_pos h]

lemma rowPrefixStep_f_of_not_le (Q : ChainComplex D ℕ) (N q : ℕ) (h : ¬q ≤ N) :
    (rowPrefixStep Q N).f q = 0 := by
  simp only [rowPrefixStep, dif_neg h]

@[reassoc] lemma rowPrefixStep_comp_ι (Q : ChainComplex D ℕ) (N : ℕ) :
    rowPrefixStep Q N ≫ rowPrefixι Q (N + 1) = rowPrefixι Q N := by
  ext q
  change (rowPrefixStep Q N).f q ≫ (rowPrefixι Q (N + 1)).f q =
    (rowPrefixι Q N).f q
  by_cases h : q ≤ N
  · have h' : q ≤ N + 1 := Nat.le_trans h (Nat.le_succ N)
    rw [rowPrefixStep_f_of_le Q N q h, rowPrefixι_f_of_le Q (N + 1) q h',
      rowPrefixι_f_of_le Q N q h]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · rw [rowPrefixStep_f_of_not_le Q N q h, rowPrefixι_f_of_not_le Q N q h]
    simp only [Limits.zero_comp]

end ChainComplex
