/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityPage
public import Mathlib.CategoryTheory.Preadditive.Basic

/-! # Initial-page annihilation and support on actual native spectral pages -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- A zero initial-page object has zero actual finite cycle stages. -/
theorem nativeStage_isZero_of_initial_isZero (E : SpectralSequence C c r₀) (pq : κ)
    (h : IsZero ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq)) (k : ℕ) :
    IsZero (nativeStage E pq k).Z := by
  apply IsZero.iff_id_eq_zero.2
  apply (cancel_mono (nativeStage E pq k).inclusion).1
  simpa only [Category.id_comp, zero_comp] using
    h.eq_of_tgt (nativeStage E pq k).inclusion 0

/-- A zero initial-page object stays zero on every actual native page. -/
theorem nativePage_isZero_of_initial_isZero (E : SpectralSequence C c r₀) (pq : κ)
    (h : IsZero ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq)) (k : ℕ) :
    IsZero ((E.page (r₀ + (k : ℤ)) (by omega)).X pq) := by
  apply IsZero.iff_id_eq_zero.2
  apply (cancel_epi (nativeStage E pq k).projection).1
  simpa only [Category.comp_id, comp_zero] using
    (nativeStage_isZero_of_initial_isZero E pq h k).eq_of_src
      (nativeStage E pq k).projection
      0

/-- Initial-page integer annihilation passes to the original finite cycle subobjects. -/
theorem nativeStage_annihilated_of_initial (E : SpectralSequence C c r₀) (pq : κ) (a : ℤ)
    (h : a • 𝟙 ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq) = 0) (k : ℕ) :
    a • 𝟙 (nativeStage E pq k).Z = 0 := by
  apply (cancel_mono (nativeStage E pq k).inclusion).1
  simpa only [comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp,
    comp_zero, zero_comp] using
    congrArg (fun f => (nativeStage E pq k).inclusion ≫ f) h

/-- Initial-page integer annihilation passes to every actual native page term. -/
theorem nativePage_annihilated_of_initial (E : SpectralSequence C c r₀) (pq : κ) (a : ℤ)
    (h : a • 𝟙 ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq) = 0) (k : ℕ) :
    a • 𝟙 ((E.page (r₀ + (k : ℤ)) (by omega)).X pq) = 0 := by
  apply (cancel_epi (nativeStage E pq k).projection).1
  simpa only [comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp,
    comp_zero, zero_comp] using
    congrArg (fun f => f ≫ (nativeStage E pq k).projection)
      (nativeStage_annihilated_of_initial E pq a h k)

/-- A morphism from a three-annihilated object to a four-annihilated object is zero. -/
theorem three_four_morphism_eq_zero {X Y : C} (f : X ⟶ Y)
    (hX : (3 : ℤ) • 𝟙 X = 0) (hY : (4 : ℤ) • 𝟙 Y = 0) : f = 0 := by
  have h₃ : (3 : ℤ) • f = 0 := by
    simpa only [zsmul_comp, Category.id_comp, zero_comp] using
      congrArg (fun g => g ≫ f) hX
  have h₄ : (4 : ℤ) • f = 0 := by
    simpa only [comp_zsmul, Category.comp_id, comp_zero] using
      congrArg (fun g => f ≫ g) hY
  calc
    f = (4 : ℤ) • f - (3 : ℤ) • f := by
      rw [← sub_smul, show (4 : ℤ) - 3 = 1 by decide, one_smul]
    _ = 0 := by rw [h₄, h₃, sub_self]

/-- Coprime initial-page annihilation kills the actual outgoing differentials at a pole. -/
theorem nativePole_outgoing_zero_of_three_four
    (E : SpectralSequence C c r₀) (pq : κ)
    (h₃ : (3 : ℤ) • 𝟙 ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq) = 0)
    (h₄ : ∀ k j, (c (r₀ + (k : ℤ))).Rel pq j →
      (4 : ℤ) • 𝟙 ((E.page (r₀ + (0 : ℕ)) (by omega)).X j) = 0) :
    ∀ k j, (E.page (r₀ + (k : ℤ)) (by omega)).d pq j = 0 := by
  intro k j
  by_cases hj : (c (r₀ + (k : ℤ))).Rel pq j
  · exact three_four_morphism_eq_zero _ (nativePage_annihilated_of_initial E pq 3 h₃ k)
      (nativePage_annihilated_of_initial E j 4 (h₄ k j hj) k)
  · exact HomologicalComplex.shape _ _ _ hj

/-- Initial-page incoming support conditions kill every actual incoming differential at a pole. -/
theorem nativePole_incoming_zero_of_initial_support
    (E : SpectralSequence C c r₀) (pq : κ)
    (h : ∀ k i, (c (r₀ + (k : ℤ))).Rel i pq →
      IsZero ((E.page (r₀ + (0 : ℕ)) (by omega)).X i)) :
    ∀ k i, (E.page (r₀ + (k : ℤ)) (by omega)).d i pq = 0 := by
  intro k i
  by_cases hi : (c (r₀ + (k : ℤ))).Rel i pq
  · exact (nativePage_isZero_of_initial_isZero E i (h k i hi) k).eq_of_src _ 0
  · exact HomologicalComplex.shape _ _ _ hi

end CategoryTheory.SpectralSequence
