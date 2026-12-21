/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.TannerExpansionImprovement
import Mathlib.Algebra.Field.ZMod

/-! # Boundary cases for Tanner vertex expansion -/

namespace Cslib.CodingTheory.LinearCodeTests.TannerExpansion

open LinearCode Finset

private abbrev F := ZMod 2
private def P (_ : Unit) : Fin 3 ↪ Fin 3 := Function.Embedding.refl _
private abbrev rep : F →ₗ[F] (Fin 3 → F) := LinearMap.pi (fun _ ↦ LinearMap.id)
private abbrev D := rep.range
private noncomputable abbrev C := leftTannerCode P D

-- The one right check enforces length-three repetition, not even parity: 111 passes the check.
private lemma ones_mem : (1 : Fin 3 → F) ∈ C := by
  apply (Submodule.mem_iInf _).mpr
  intro _
  exact ⟨1, rfl⟩

private lemma hdist : (3 : ℕ∞) ≤ minDist D := by
  rw [minDist_eq_minWeight, le_minWeight_iff]
  rintro _ ⟨a, rfl⟩ hne
  have h : ∀ z : F, rep z ≠ 0 → 3 ≤ hammingNorm (rep z) := by decide
  exact_mod_cast h a hne

private lemma regular (i : Fin 3) : #{p : Unit × Fin 3 | P p.1 p.2 = i} = 1 :=
  (show ∀ j : Fin 3, #{p : Unit × Fin 3 | P p.1 p.2 = j} = 1 by decide) i

private lemma expansion (S : Finset (Fin 3)) (hS : S.Nonempty) (hs : (S.card : ℝ) ≤ 3 / 2) :
    (1 : ℝ) * S.card ≤ (#{v : Unit | ∃ j, P v j ∈ S} : ℕ) := by
  obtain ⟨i, hi⟩ := hS
  have hN : univ.filter (fun v : Unit ↦ ∃ j, P v j ∈ S) = univ := by
    apply filter_true_of_mem
    exact fun _ _ ↦ ⟨i, hi⟩
  have h1 : S.card ≤ 1 := by
    by_contra! hn
    have : (2 : ℝ) ≤ S.card := by exact_mod_cast hn
    linarith
  rw [hN]
  simpa using (show (S.card : ℝ) ≤ 1 by exact_mod_cast h1)

-- For K=1, c=α=1 and Δ=3, the improved lower bound is exactly the distance, not strictly below it.
example : C.minDist = 3 := by
  have h := leftTannerCode_distance_of_expansion P D (c := 1) (Δ := 3) (by decide) (by decide)
    hdist regular (B := 1) (α := 1) (by norm_num) (by norm_num)
    (fun S hS h ↦ expansion S hS (h.trans (by norm_num)))
  apply le_antisymm
  · have hu := minDist_le (C := C) ones_mem C.zero_mem (by decide)
    exact hu.trans (by decide)
  · simpa using h.2

-- For B=3/2 the same graph meets every hypothesis, but the unrounded prediction 9/2 fails.
example : (3 / 2 : ℝ) < hammingNorm (1 : Fin 3 → F) ∧
    (hammingNorm (1 : Fin 3 → F) : ℝ) < 1 * 3 * (3 / 2) / 1 := by
  have h := leftTannerCode_distance_of_expansion P D (c := 1) (Δ := 3) (by decide) (by decide)
    hdist regular (B := 3 / 2) (α := 1) (by norm_num) (by norm_num) expansion
  refine ⟨(h.1 1 ones_mem (by decide)).1, ?_⟩
  rw [show hammingNorm (1 : Fin 3 → F) = 3 by decide]
  norm_num

end Cslib.CodingTheory.LinearCodeTests.TannerExpansion
