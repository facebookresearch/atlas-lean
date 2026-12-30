/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Sort
public import MathlibExt.NumberTheory.ErdosProblem884.BlockSums
public import MathlibExt.NumberTheory.ErdosProblem884.GapBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unbounded reciprocal divisor-gap ratios

Sorting preserves the full energy. Each consecutive gap is charged to its larger endpoint,
and the iterated block construction makes the full energy exceed any constant comparison.
-/

namespace MathlibExt.NumberTheory.ReciprocalDivisorGaps
open Finset

private theorem sum_sorted (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i, f (S.orderEmbOfFin rfl i)) = ∑ x ∈ S, f x := by
  conv_rhs => rw [← S.image_orderEmbOfFin_univ rfl]
  rw [sum_image (S.orderEmbOfFin rfl).injective.injOn]

/-- Listing a finite set in increasing order identifies the sum over index pairs `i < j`
with the all-pairs energy of the set. -/
public theorem sorted_energy (S : Finset ℕ) :
    let d := S.orderEmbOfFin rfl
    (∑ i, ∑ j, if i < j then (1 : ℝ) / ((d j - d i : ℕ) : ℝ) else 0) = energy S := by
  let d := S.orderEmbOfFin rfl
  change (∑ i, ∑ j, if i < j then (1 : ℝ) / ((d j - d i : ℕ) : ℝ) else 0) = _
  calc
    _ = ∑ i, ∑ j, (weight (d i) (d j) : ℝ) := by
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      by_cases h : i < j
      · simp [h, one_div]
      · simp [h, Nat.sub_eq_zero_of_le (d.monotone (le_of_not_gt h))]
    _ = ∑ i, ∑ y ∈ S, (weight (d i) y : ℝ) := sum_congr rfl fun i _ ↦
      sum_sorted S (fun y ↦ (weight (d i) y : ℝ))
    _ = energy S := by
      rw [energy, sum_product]
      exact sum_sorted S (fun x ↦ ∑ y ∈ S, (weight x y : ℝ))

/-- The consecutive reciprocal-gap sum in the increasing enumeration is bounded by the
sum of charges over right endpoints. -/
public theorem sorted_budget (S : Finset ℕ) :
    let d := S.orderEmbOfFin rfl
    (∑ i, ∑ j, if j.val = i.val + 1 then (1 : ℝ) / ((d j - d i : ℕ) : ℝ) else 0) ≤ budget S := by
  let d := S.orderEmbOfFin rfl
  change (∑ i, ∑ j, if j.val = i.val + 1 then (1 : ℝ) / ((d j - d i : ℕ) : ℝ) else 0) ≤ _
  rw [sum_comm, budget, ← sum_sorted S]
  apply sum_le_sum
  intro j _
  by_cases h : ∃ i : Fin S.card, j.val = i.val + 1
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i, ite_eq_left hi]
    · have hh : weight (d i) (d j) ≤ charge S (d j) := Finset.le_sup (f := fun x ↦ weight x (d j))
        (S.orderEmbOfFin_mem rfl i)
      simpa [one_div] using (show (weight (d i) (d j) : ℝ) ≤ (charge S (d j) : ℝ) from hh)
    · intro b _ hb
      apply ite_eq_right
      exact fun heq ↦ hb (Fin.ext (by omega))
    · simp
  · simp only [not_exists] at h
    simp [h]


/-- For every positive `C`, a positive integer exists whose full divisor-gap energy
exceeds `C` times one plus its divisor-set budget. -/
public theorem unbounded_energy (C : ℝ) (hC : 0 < C) :
    ∃ n : ℕ, 0 < n ∧ C * (1 + budget n.divisors) < energy n.divisors := by
  obtain ⟨γ, hγ, hblock⟩ := prime_blocks
  have iter (j : ℕ) (η : ℝ) (hη : 0 < η) : ∃ M : ℕ, 0 < M ∧
      (j : ℝ) * γ ≤ energy M.divisors ∧ budget M.divisors ≤ j * η := by
    induction j with
    | zero => exact ⟨1, by decide, by simp [energy, weight], by simp [budget, charge, weight]⟩
    | succ j ih =>
      obtain ⟨M, hM, hA, hB⟩ := ih
      obtain ⟨P, hp, hq⟩ := hblock M M.divisors.card η (Nat.cast_nonneg _) hη
      refine ⟨P.whole, P.whole_pos hM, ?_, ?_⟩
      · have hh := P.energy_step hM
        push_cast
        linarith
      · have hh := P.budget_step hM
        push_cast
        linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * C / γ)
  have hpos : 0 < (j : ℝ) + 1 := by positivity
  obtain ⟨M, hM, hA, hB⟩ := iter j ((j : ℝ) + 1)⁻¹ (inv_pos.mpr hpos)
  have hfrac : (j : ℝ) * ((j : ℝ) + 1)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hpos]; linarith
  have hlim := (div_lt_iff₀ hγ).mp hj
  exact ⟨M, hM, by linarith [mul_le_mul_of_nonneg_left (hB.trans hfrac) hC.le]⟩

end MathlibExt.NumberTheory.ReciprocalDivisorGaps
