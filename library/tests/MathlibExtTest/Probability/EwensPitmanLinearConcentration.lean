/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EwensPitmanLinearConcentration
import MathlibExt.Probability.ChineseRestaurant
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A family of labeled seating laws for the triangular block-count theorem

Build finite labeled-partition rows from seating probabilities, rather than assuming a family
satisfying the recursion. At discount $1/2$ and concentration $n/3$, the first two customers
open distinct tables with probability $7/10$ when $n=2$. The theorem gives centering $2n/3$
and variance scale $n/3$ for the full sequence. The zero-discount coefficient uses logarithms.
-/

namespace MathlibExtTest.Probability.EwensPitmanLinearConcentration

open WantedExt.Biology.EwensPitmanLinearConcentrationWanted
open MathlibExt.Biology.PopulationGenetics.ChineseRestaurant
open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

local instance instMeasurableSpaceSample (k : ℕ) : MeasurableSpace (SamplePartition k) := ⊤
local instance instDiscreteMeasurableSpaceSample (k : ℕ) :
    DiscreteMeasurableSpace (SamplePartition k) := ⟨fun _ ↦ trivial⟩

private def w (θ : ℝ) {k : ℕ} (π : SamplePartition k) : Option π.parts → ℝ
  | none => (θ + (1 / 2 : ℝ) * blockCount π) / (θ + k)
  | some B => ((B.val.card : ℝ) - 1 / 2) / (θ + k)

private lemma weights {θ : ℝ} (ht : 0 < θ) {k : ℕ} (π : SamplePartition k) :
    (∀ c, 0 ≤ w θ π c) ∧ ∑ c, w θ π c = 1 := by
  have hd : 0 < θ + k := by positivity
  constructor
  · intro c; cases c with
    | none => unfold w blockCount; positivity
    | some B =>
      have h : (1 : ℝ) ≤ B.val.card := by exact_mod_cast (π.nonempty_of_mem_parts B.2).card_pos
      exact div_nonneg (by linarith) hd.le
  · have h : ∑ B : π.parts, (B.val.card : ℝ) = k := by
      rw [sum_coe_sort π.parts (fun b ↦ (b.card : ℝ))]
      exact_mod_cast (show ∑ b ∈ π.parts, b.card = k by simpa using π.sum_card_parts)
    rw [Fintype.sum_option]
    simp only [w, ← sum_div, sum_sub_distrib, h, sum_const, card_univ, Fintype.card_coe,
      nsmul_eq_mul, blockCount]
    field_simp
    ring

private def kernel {θ : ℝ} (ht : 0 < θ) {k : ℕ} (π : SamplePartition k) : PMF (Option π.parts) :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (w θ π c)) (by rw [← ENNReal.ofReal_sum_of_nonneg
    (fun c _ ↦ (weights ht π).1 c), (weights ht π).2, ENNReal.ofReal_one])

private def row {θ : ℝ} (ht : 0 < θ) : (k : ℕ) → PMF (SamplePartition k)
  | 0 => PMF.pure ⊥
  | k + 1 => (row ht k).bind (fun π ↦ (kernel ht π).map (seat π))

private lemma row_seat {θ : ℝ} (ht : 0 < θ) {k : ℕ} (π : SamplePartition k) (c : Option π.parts) :
    row ht (k + 1) (seat π c) = row ht k π * ENNReal.ofReal (w θ π c) := by
  classical
  change ((row ht k).bind _) _ = _
  rw [PMF.bind_apply, tsum_fintype, sum_eq_single π]
  · congr 1; rw [PMF.map_apply, tsum_fintype, sum_eq_single c]
    · simp [kernel]
    · intro d _ ne; split_ifs with e; exact (ne (seat_injective π e.symm)).elim; rfl
    · simp
  · intro σ _ ne; rw [PMF.map_apply, tsum_fintype, sum_eq_zero, mul_zero]; intro d _
    split_ifs with e
    · exact (ne ((comap_castSucc_seat σ d).symm.trans ((congrArg
        (Finpartition.comap Fin.castSucc) e.symm).trans (comap_castSucc_seat π c)))).elim
    · rfl
  · simp

private def concentration (n : ℕ) : ℝ := (1 / 3 : ℝ) * max n 1

private lemma concentration_pos (n : ℕ) : 0 < concentration n := by
  unfold concentration
  have h : 0 < max n 1 := by omega
  exact mul_pos (by norm_num) (Nat.cast_pos.mpr h)

private def family (n k : ℕ) : ProbabilityMeasure (SamplePartition k) :=
    ⟨(row (concentration_pos n) k).toMeasure, inferInstance⟩

private lemma same_parent {k : ℕ} (π : SamplePartition k) (σ : SamplePartition (k + 1))
    (hr : ∀ i j : Fin k, i ∈ π.part j ↔ i.castSucc ∈ σ.part j.castSucc) : σ.comap Fin.castSucc =
      π := by
  classical
  have part (j : Fin k) : (σ.comap Fin.castSucc).part j = π.part j := by
    let B := σ.part j.castSucc; let A := univ.filter (fun x : Fin k ↦ x.castSucc ∈ B)
    have hj : j ∈ A := by simp [A, B, Finpartition.mem_part_self]
    have hA : A ∈ (σ.comap Fin.castSucc).parts := Finpartition.mem_comap_parts.mpr ⟨⟨_, hj⟩, B,
      σ.part_mem.mpr (mem_univ _), rfl⟩
    rw [(σ.comap Fin.castSucc).part_eq_of_mem hA hj]
    ext i
    simpa [A, B] using (hr i j).symm
  ext B; constructor
  · intro hb; obtain ⟨j, hj⟩ := (σ.comap Fin.castSucc).nonempty_of_mem_parts hb
    rw [← (σ.comap Fin.castSucc).part_eq_of_mem hb hj, part]
    exact π.part_mem.mpr (mem_univ _)
  · intro hb; obtain ⟨j, hj⟩ := π.nonempty_of_mem_parts hb
    rw [← π.part_eq_of_mem hb hj, ← part]
    exact (σ.comap Fin.castSucc).part_mem.mpr (mem_univ _)

private lemma coeffs : meanCoeff (1 / 2) (1 / 3) = 2 / 3 ∧ varianceCoeff (1 / 2) (1 / 3) = 1 / 3 :=
    by
  norm_num [meanCoeff, varianceCoeff, ← Real.sqrt_eq_rpow]

example : TendstoInDistribution (fun (n : ℕ) (π : SamplePartition n) ↦
    (blockCount π - (n : ℝ) * (2 / 3)) / Real.sqrt ((n : ℝ) * (1 / 3))) atTop (id : ℝ → ℝ)
    (fun n ↦ (family n n : Measure (SamplePartition n))) (gaussianReal 0 1) := by
  have result := tendsto_blockCount_linear_concentration (1 / 2) (1 / 3) (by norm_num)
    (by norm_num) (by norm_num) family
  simp only [coeffs.1, coeffs.2] at result; apply (fun h ↦ (result h).2.2.2.1)
  intro n k hn _ π σ hrel
  obtain ⟨c, rfl⟩ : ∃ c, seat π c = σ := by
    rw [← same_parent π σ hrel]
    exact exists_seat_eq σ
  simp only [family, ProbabilityMeasure.coe_mk,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), row_seat]
  congr 2; rcases c with _ | B
  · have part : (newTable π).part (Fin.last k) =
      {Fin.last k} := (newTable π).part_eq_of_mem (by simp) (by simp)
    simp [w, seat, part, concentration, Nat.max_eq_left hn]
  · have part : (joinTable π B.val B.2).part (Fin.last k) = insert
      (Fin.last k) (B.val.map Fin.castSuccEmb) := (joinTable π B.val B.2).part_eq_of_mem (by simp)
      (by simp)
    have nb := (π.nonempty_of_mem_parts B.2).card_pos
    simp [w, seat, part, concentration, Nat.max_eq_left hn,
      card_insert_of_notMem (show Fin.last k ∉ B.val.map Fin.castSuccEmb
      by simp [Fin.castSucc_ne_last]), π.ne_empty B.2]

example : meanCoeff 0 1 = Real.log 2 ∧ varianceCoeff 0 1 = Real.log 2 - 1 / 2 :=
    by norm_num [meanCoeff, varianceCoeff]

-- The formulas accept all real arguments, but α = 2 lies outside the seating model.
-- In particular this value of varianceCoeff cannot be a variance per customer.
example : meanCoeff 2 1 = 3 / 2 ∧ varianceCoeff 2 1 = -2 := by
  norm_num [meanCoeff, varianceCoeff, Real.rpow_ofNat]

private lemma two_seat (π : SamplePartition 1) : row (concentration_pos 2) 2 (newTable π) =
    row (concentration_pos 2) 1 π * ENNReal.ofReal (7 / 10) := by
  have card : π.parts.card = 1 := by
    have le := π.card_parts_le_card
    have pos := (π.parts_nonempty (by simp)).card_pos
    simp at le
    omega
  have h := row_seat (concentration_pos 2) π none
  norm_num [seat, w, concentration, blockCount, card] at h ⊢; exact h

-- The first table is certain. This verifies an unconditional probability for the second step.
example : row (concentration_pos 2) 2 (newTable (newTable (⊥ : SamplePartition 0))) =
    ENNReal.ofReal (7/10) := by
  let π : SamplePartition 0 := ⊥
  have h := row_seat (concentration_pos 2) π none
  have empty : π.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr (by simp)
  have first : row (concentration_pos 2) 1 (newTable π) = 1 := by
    simpa [seat, row, w, blockCount, empty, π, concentration] using h
  rw [two_seat, first, one_mul]

end
end MathlibExtTest.Probability.EwensPitmanLinearConcentration
