/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityPage
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeStageAnnihilation

/-! # Stabilization of original native boundaries when incoming differentials vanish -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- A zero actual incoming differential makes the native homology projection an isomorphism. -/
theorem nativePage_homologyπ_isIso_of_incoming_zero
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ)
    (h : ∀ i, (E.page (r₀ + (k : ℤ)) (by omega)).d i pq = 0) :
    IsIso ((E.page (r₀ + (k : ℤ)) (by omega)).homologyπ pq) :=
  ((E.page (r₀ + (k : ℤ)) (by omega)).sc pq).isIso_homologyπ
    (h ((c (r₀ + (k : ℤ))).prev pq))

/-- With zero actual incoming differential, the next projection kernel has zero
second pullback component. -/
theorem nativeNextBoundary_snd_zero_of_incoming_zero
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ)
    (h : ∀ i, (E.page (r₀ + (k : ℤ)) (by omega)).d i pq = 0) :
    kernel.ι (nativeStage E pq (k + 1)).projection ≫
        pullback.snd (nativeStage E pq k).projection
          ((E.page (r₀ + (k : ℤ)) (by omega)).iCycles pq) = 0 := by
  letI := nativePage_homologyπ_isIso_of_incoming_zero E pq k h
  apply (cancel_mono
    ((E.page (r₀ + (k : ℤ)) (by omega)).homologyπ pq ≫
      (E.iso (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ)) pq
        (by omega) (by omega)).hom)).1
  simpa only [Category.assoc, nativeStage, zero_comp] using
    kernel.condition (nativeStage E pq (k + 1)).projection

/-- The next actual boundary maps to the preceding projection kernel when
the actual incoming differential vanishes. -/
def nativeBoundaryReverseMapOfIncomingZero
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ)
    (h : ∀ i, (E.page (r₀ + (k : ℤ)) (by omega)).d i pq = 0) :
    kernel (nativeStage E pq (k + 1)).projection ⟶ kernel (nativeStage E pq k).projection :=
  kernel.lift _ (kernel.ι (nativeStage E pq (k + 1)).projection ≫
    nativeStageTransition E pq k) (by
      change (kernel.ι (nativeStage E pq (k + 1)).projection ≫ pullback.fst _ _) ≫
        (nativeStage E pq k).projection = 0
      rw [Category.assoc, pullback.condition, ← Category.assoc,
        nativeNextBoundary_snd_zero_of_incoming_zero E pq k h, zero_comp])

/-- Vanishing incoming differential makes the two actual native boundary stages equal. -/
theorem nativeBoundaries_succ_eq_of_incoming_zero
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ)
    (h : ∀ i, (E.page (r₀ + (k : ℤ)) (by omega)).d i pq = 0) :
    nativeBoundaries E pq (k + 1) = nativeBoundaries E pq k := by
  apply le_antisymm
  · refine Subobject.mk_le_mk_of_comm (nativeBoundaryReverseMapOfIncomingZero E pq k h) ?_
    simp only [nativeBoundaryReverseMapOfIncomingZero, kernel.lift_ι_assoc, Category.assoc,
      nativeStageTransition_inclusion]
  · exact nativeBoundaries_succ_le E pq k

/-- Original boundaries stabilize on a finite tail with no actual incoming differentials. -/
theorem nativeBoundaries_tail_eq_of_incoming_zero
    (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ)
    (h : ∀ k, N ≤ k → ∀ i, (E.page (r₀ + (k : ℤ)) (by omega)).d i pq = 0) (n : ℕ) :
    nativeBoundaries E pq (N + n) = nativeBoundaries E pq N := by
  induction n with
  | zero => simp only [Nat.add_zero]
  | succ n ih =>
    rw [Nat.add_succ, nativeBoundaries_succ_eq_of_incoming_zero E pq (N + n)
      (h _ (by omega)), ih]

section Infinity

variable [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]

/-- The genuine native infinity boundary is the actual finite stabilized boundary stage. -/
theorem nativeInfinityBoundaries_eq_of_incoming_zero
    (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ)
    (h : ∀ k, N ≤ k → ∀ i, (E.page (r₀ + (k : ℤ)) (by omega)).d i pq = 0) :
    nativeInfinityBoundaries E pq = nativeBoundaries E pq N := by
  apply le_antisymm
  · apply iSup_le
    intro k
    by_cases hk : k ≤ N
    · exact nativeBoundaries_monotone E pq hk
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ k by omega)
      exact le_of_eq (nativeBoundaries_tail_eq_of_incoming_zero E pq N h n)
  · exact le_iSup (nativeBoundaries E pq) N

end Infinity

end CategoryTheory.SpectralSequence
