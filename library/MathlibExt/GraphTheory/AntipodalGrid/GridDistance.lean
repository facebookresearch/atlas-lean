/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.AntipodalGrid.FibreEntropy
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distance between two subsets of a finite grid

Match a pair of occupied first-coordinate fibres, then repeat on the tails. The two
logarithms charged for each coordinate cancel the changes in the two log densities.
-/

open Finset Real

namespace MathlibExt.GraphTheory.AntipodalGrid

@[expose] public noncomputable section

variable {m k : ℕ}

private def fibre (A : Finset (Fin (k + 1) → Fin m)) (i : Fin m) :=
  univ.filter fun x : Fin k → Fin m => Fin.cons i x ∈ A

private theorem fibre_sum (A : Finset (Fin (k + 1) → Fin m)) :
    ∑ i, (fibre A i).card = A.card := by
  have he := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Fin m))
    (fun p : Fin m × (Fin k → Fin m) => if Fin.cons p.1 p.2 ∈ A then (1 : ℕ) else 0)
    (fun z => if z ∈ A then 1 else 0) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at he
  simpa [fibre, ← sum_filter] using he

private theorem log_child (hm : 0 < m) {a A : ℕ} (ha : 0 < a) (hA : 0 < A) (k : ℕ) :
    log (a / (m : ℝ) ^ k) = log (A / (m : ℝ) ^ (k + 1)) + log (m * (a : ℝ) / A) := by
  have he : (a : ℝ) / m ^ k = (A / (m : ℝ) ^ (k + 1)) * (m * (a : ℝ) / A) := by
    rw [pow_succ]; field_simp
  rw [he, log_mul (by positivity) (by positivity)]

/-- For `m > 0`, two nonempty subsets of the `k`-dimensional grid with `m` choices
per coordinate have a pair at squared Euclidean distance at most `3k` minus `12 m²`
times the sum of their natural log densities. The two points need not be distinct. -/
theorem grid_distance (hm : 0 < m) (A B : Finset (Fin k → Fin m)) (ha : A.Nonempty)
    (hb : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, (∑ i, ((x i).val - ((y i).val : ℝ)) ^ 2) ≤
      3 * k - 12 * (m : ℝ) ^ 2 *
        (log (A.card / (m : ℝ) ^ k) + log (B.card / (m : ℝ) ^ k)) := by
  induction k with
  | zero =>
    have h₁ : A.card = 1 := Nat.le_antisymm (by simpa using card_le_univ A) (card_pos.mpr ha)
    have h₂ : B.card = 1 := Nat.le_antisymm (by simpa using card_le_univ B) (card_pos.mpr hb)
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x, hx, y, hy, by simp [h₁, h₂]⟩
  | succ k ih =>
    obtain ⟨i, j, hi, hj, hc⟩ := quantile_pair hm _ _ (fibre_sum A) (fibre_sum B)
      (card_pos.mpr ha) (card_pos.mpr hb)
    obtain ⟨x, hx, y, hy, hxy⟩ := ih (fibre A i) (fibre B j) (card_pos.mp hi) (card_pos.mp hj)
    refine ⟨Fin.cons i x, (mem_filter.mp hx).2, Fin.cons j y, (mem_filter.mp hy).2, ?_⟩
    rw [log_child hm hi (card_pos.mpr ha), log_child hm hj (card_pos.mpr hb)] at hxy
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
    linarith only [hc, hxy]

end

end MathlibExt.GraphTheory.AntipodalGrid
