/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AlternatingSwapSplitting

/-! # Tests for splitting the symmetric group at a transposition -/

open scoped Pointwise
open WantedExt.GroupTheory.AlternatingSwapSplittingWanted

namespace MathlibExtTest.GroupTheory.AlternatingSwapSplitting

-- Boundary case `n = 2`: `A₂` is trivial and `T = S₂`.
example :
    let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let A := alternatingGroup (Fin 2)
    A.Normal ∧ ∃ T : Subgroup (Equiv.Perm (Fin 2)),
      (T : Set _) = {1, τ} ∧ (↑A * ↑T : Set (Equiv.Perm (Fin 2))) = Set.univ ∧
        A ⊓ T = ⊥ ∧
      ∃ φ : T →* MulAut A, (∀ (t : T) (σ : A), (φ t σ).val = MulAut.conj t.val σ.val) ∧
        ∃ e : A ⋊[φ] T ≃* Equiv.Perm (Fin 2),
          (∀ (σ : A) (t : T), e ⟨σ, t⟩ = σ.val * t.val) ∧
          ∃ ht : τ ∈ T, e ⟨1, ⟨τ, ht⟩⟩ = τ := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτ : τ.IsSwap := ⟨0, 1, by decide, rfl⟩
  obtain ⟨hN, T, hT, hmul, hinf, φ, hφ, e, he⟩ :=
    alternatingGroup_semidirectProduct_of_isSwap 2 τ (by decide) hτ
  have ht : τ ∈ T := by
    have : τ ∈ (T : Set (Equiv.Perm (Fin 2))) := by rw [hT]; exact Or.inr rfl
    exact this
  refine ⟨hN, T, hT, hmul, hinf, φ, hφ, e, he, ht, ?_⟩
  simpa using he 1 ⟨τ, ht⟩

-- Non-abelian case `n = 3`: conjugation by `swap 0 1` acts nontrivially on a 3-cycle.
example :
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    ∃ (hc : c ∈ alternatingGroup (Fin 3)) (T : Subgroup (Equiv.Perm (Fin 3)))
      (ht : τ ∈ T) (φ : T →* MulAut (alternatingGroup (Fin 3)))
      (e : alternatingGroup (Fin 3) ⋊[φ] T ≃* Equiv.Perm (Fin 3)),
      φ ⟨τ, ht⟩ ⟨c, hc⟩ ≠ ⟨c, hc⟩ ∧
      e ⟨⟨c, hc⟩, ⟨τ, ht⟩⟩ = c * τ := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hτ : τ.IsSwap := ⟨0, 1, by decide, rfl⟩
  have hc : c ∈ alternatingGroup (Fin 3) := by
    change Equiv.Perm.sign c = 1
    simp [c, map_mul]
  obtain ⟨_, T, hT, _, _, φ, hφ, e, he⟩ :=
    alternatingGroup_semidirectProduct_of_isSwap 3 τ (by decide) hτ
  have ht : τ ∈ T := by
    have : τ ∈ (T : Set (Equiv.Perm (Fin 3))) := by rw [hT]; exact Or.inr rfl
    exact this
  refine ⟨hc, T, ht, φ, e, ?_, he ⟨c, hc⟩ ⟨τ, ht⟩⟩
  intro hfix
  have hval : MulAut.conj τ c = c := by
    rw [← hφ ⟨τ, ht⟩ ⟨c, hc⟩, hfix]
  have h0 : (MulAut.conj τ c) 0 = c 0 := congrArg (fun σ => σ 0) hval
  simp [MulAut.conj_apply, τ, c] at h0
  exact absurd h0 (by decide)

-- Non-standard transposition `swap 1 3` in `S₄`.
example :
    let τ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    ∃ (hσ : σ ∈ alternatingGroup (Fin 4)) (T : Subgroup (Equiv.Perm (Fin 4)))
      (ht : τ ∈ T) (φ : T →* MulAut (alternatingGroup (Fin 4)))
      (e : alternatingGroup (Fin 4) ⋊[φ] T ≃* Equiv.Perm (Fin 4)),
      (T : Set _) = {1, τ} ∧ alternatingGroup (Fin 4) ⊓ T = ⊥ ∧
      e ⟨⟨σ, hσ⟩, ⟨τ, ht⟩⟩ = σ * τ ∧
      e.symm (σ * τ) = ⟨⟨σ, hσ⟩, ⟨τ, ht⟩⟩ := by
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hτ : τ.IsSwap := ⟨1, 3, by decide, rfl⟩
  have hσ : σ ∈ alternatingGroup (Fin 4) := by
    change Equiv.Perm.sign σ = 1
    simp [σ, map_mul]
  obtain ⟨_, T, hT, _, hinf, φ, _, e, he⟩ :=
    alternatingGroup_semidirectProduct_of_isSwap 4 τ (by decide) hτ
  have ht : τ ∈ T := by
    have : τ ∈ (T : Set (Equiv.Perm (Fin 4))) := by rw [hT]; exact Or.inr rfl
    exact this
  refine ⟨hσ, T, ht, φ, e, hT, hinf, he ⟨σ, hσ⟩ ⟨τ, ht⟩, ?_⟩
  exact e.symm_apply_eq.mpr (he ⟨σ, hσ⟩ ⟨τ, ht⟩).symm

end MathlibExtTest.GroupTheory.AlternatingSwapSplitting
