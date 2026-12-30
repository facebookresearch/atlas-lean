/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DownPrefixRowCoordinates
public meta import Lean.Elab.Tactic.Omega

/-!
# The finite prefix projector decomposes into its previous prefix and row

At every total degree, integer resolution degree at most p is the disjoint
union of degree at most p-1 and degree p. Native total injections and the
actual row coordinate prove the corresponding projector sum identity.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

lemma downIntegerPrefixProjector_row_decomposition (p n : ℤ) :
    K.totalTermProjector (ComplexShape.down ℤ) (fun j => j ≤ p) n =
      K.totalTermProjector (ComplexShape.down ℤ) (fun j => j ≤ p - 1) n +
        K.downTotalRowProjection p n ≫ K.downTotalRowInclusion p n := by
  classical
  apply HomologicalComplex₂.total.hom_ext
  intro i j hi
  dsimp only [totalTermProjector]
  rw [HomologicalComplex₂.ι_totalDesc, Preadditive.comp_add,
    HomologicalComplex₂.ι_totalDesc, ← Category.assoc]
  by_cases hj : j = p
  · subst j
    have hi' : i = n - p := by
      change i + p = n at hi
      omega
    subst i
    have hp : ¬ p ≤ p - 1 := by omega
    simp only [le_refl, hp, ↓reduceIte, ↓reduceDIte, zero_add]
    change K.downTotalRowInclusion p n =
      (K.downTotalRowInclusion p n ≫ K.downTotalRowProjection p n) ≫
        K.downTotalRowInclusion p n
    rw [K.downTotalRowInclusion_projection, Category.id_comp]
  · rw [K.ι_downTotalRowProjection_of_ne p i j n hi hj, Limits.zero_comp, add_zero]
    by_cases hl : j ≤ p - 1
    · have hu : j ≤ p := by omega
      simp only [hl, hu, ↓reduceIte, ↓reduceDIte]
    · have hu : ¬ j ≤ p := by omega
      simp only [hl, hu, ↓reduceIte, ↓reduceDIte]

lemma downLowerPrefixProjector_rowProjection_zero (p n : ℤ) :
    K.totalTermProjector (ComplexShape.down ℤ) (fun j => j ≤ p - 1) n ≫
      K.downTotalRowProjection p n = 0 := by
  classical
  apply HomologicalComplex₂.total.hom_ext
  intro i j hi
  rw [Limits.comp_zero, ← Category.assoc]
  dsimp only [totalTermProjector]
  rw [HomologicalComplex₂.ι_totalDesc]
  by_cases hj : j ≤ p - 1
  · have hne : j ≠ p := by omega
    simp only [hj, ↓reduceIte, ↓reduceDIte]
    exact K.ι_downTotalRowProjection_of_ne p i j n hi hne
  · simp only [hj, ↓reduceIte, ↓reduceDIte, Limits.zero_comp]

end HomologicalComplex₂
