/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DownUpOddGeneratingFunction

/-! # The three-part slice and the boundary contribution of the empty prefix -/

open MetaMathlibExt Finset MvPowerSeries

-- A two-part prefix ending at a must be (p-a,a), with 0 < a < p-a.
private lemma two_parts (p a : ℕ) : downUpCompositionCount p 2 a =
    if 0 < a ∧ 2 * a < p then 1 else 0 := by
  let C := (Finset.Nat.antidiagonalTuple 2 p).filter (fun c ↦
    (∀ i, 0 < c i) ∧
      (∀ i i' : Fin 2, i'.val = i + 1 →
        (i.val % 2 = 0 → c i' < c i) ∧ (i.val % 2 = 1 → c i < c i')) ∧ c 1 = a)
  change C.card = _
  have mem (c : Fin 2 → ℕ) : c ∈ C ↔ c 0 + c 1 = p ∧ 0 < c 1 ∧ c 1 < c 0 ∧ c 1 = a := by
    simp [C, Fin.sum_univ_two, Fin.forall_fin_two, Finset.Nat.mem_antidiagonalTuple]; omega
  split_ifs with h
  · have e : C = {![p - a, a]} := by
      ext c; rw [mem, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, _, _, he⟩; funext i; fin_cases i <;> simp <;> omega
      · rintro rfl; simp; omega
    simp [e]
  · apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc; obtain ⟨hs, ha, hlt, he⟩ := (mem c).mp hc; omega

-- For last part j, a triple of weight p+j is (p-a,a,j). Both strict inequalities matter.
private lemma three_parts (p j : ℕ) :
    downUpCompositionCount (p + j) 3 j = min (j - 1) ((p - 1) / 2) := by
  rw [downUpCompositionCount_append_peak p 2 j (by decide)]
  simp_rw [two_parts]; rw [Finset.sum_boole]
  have shape : (Finset.range j).filter (fun a ↦ 0 < a ∧ 2 * a < p) =
      Finset.Icc 1 (min (j - 1) ((p - 1) / 2)) := by
    ext a; simp [Nat.le_min]; omega
  simp [shape]

-- Read this entire slice from the *right-hand side* of the series identity.
private noncomputable abbrev deg (n k j : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![n, k, j]

private noncomputable abbrev peaks : MvPowerSeries (Fin 3) ℚ := X 0 * X 1 * X 2 *
  (1 - X 0 * X 2)⁻¹ * subst ![X 0, X 1, X 0 * X 2] downUpEvenGF

example (p j : ℕ) : coeff (deg (p + j) 3 j) peaks = (min (j - 1) ((p - 1) / 2) : ℕ) := by
  simp [peaks, ← downUpOddGF_eq, coeff_apply, downUpOddGF, deg, three_parts]

example : coeff (deg 12 3 4) peaks = 3 ∧ coeff (deg 7 1 7) peaks = 1 ∧
    coeff (deg 12 4 4) peaks = 0 := by
  simp only [peaks, ← downUpOddGF_eq]
  change ((downUpCompositionCount 12 3 4 : ℚ) = 3) ∧ ((downUpCompositionCount 7 1 7 : ℚ) = 1) ∧ _
  exact ⟨by exact_mod_cast (show downUpCompositionCount 12 3 4 = 3 by decide),
    by exact_mod_cast (show downUpCompositionCount 7 1 7 = 1 by decide), rfl⟩
