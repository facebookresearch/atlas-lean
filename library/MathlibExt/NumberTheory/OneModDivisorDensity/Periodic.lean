/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OneModDivisorDensity.Basic
import MathlibExt.NumberTheory.ExactlyOneDivisorDensity
import Mathlib.Tactic.Positivity

/-!
# Computing the density over one period

A common multiple of the admissible divisors gives an exact finite counting formula,
including the residue zero. The least common multiple is not required.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensityErdosProblem697Wanted

open Filter Finset
open scoped Topology

private theorem count_eq (S : Set ℕ) (N : ℕ) [DecidablePred (· ∈ S)] :
    (S ∩ Set.Iio N).ncard = ((range N).filter (· ∈ S)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm]

private theorem tendsto_count_full {P : ℕ → Prop} [DecidablePred P] {L : ℕ} (hL : 0 < L)
    (hP : ∀ x, P (x % L) ↔ P x) :
    Tendsto (fun N : ℕ ↦ (((range N).filter P).card : ℝ) / N) atTop
      (𝓝 ((((range L).filter P).card : ℝ) / L)) := by
  let s (N : ℕ) := (range N).filter P
  have he (N : ℕ) : (range N).filter (fun x ↦ 0 < x ∧ P x) = (s N).erase 0 := by
    ext x
    simp [s, Nat.pos_iff_ne_zero, and_left_comm, and_comm, and_assoc]
  have ht := MathlibExt.NumberTheory.ExactlyOneDivisorDensity.tendsto_count_below_pos_div hL hP
  simp_rw [he] at ht
  have herr := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ht (by simpa using ht.add herr)
  · intro N
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_erase_le) (Nat.cast_nonneg _)
  · intro N
    change ((s N).card : ℝ) / N ≤ _ / N + (N : ℝ)⁻¹
    rw [← one_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    by_cases h : 0 ∈ s N
    · exact_mod_cast (card_erase_add_one h).symm.le
    · simp [erase_eq_of_notMem h]

/-- **Density over a common period.** If the positive integer $L$ is divisible by every
$d\equiv 1\pmod m$ with $1<d<\exp(m^\alpha)$, then the density of their multiples is the
fraction of integers in $[0,L)$ divisible by at least one such $d$. -/
public theorem oneModDensity_eq_period {m L : ℕ} {α : ℝ} (hL : 0 < L)
    (hcommon : ∀ d : ℕ, d ≡ 1 [MOD m] → 1 < d → (d : ℝ) < Real.exp ((m : ℝ) ^ α) → d ∣ L) :
    oneModDensity m α = ((oneModDivisible m α ∩ Set.Iio L).ncard : ℝ) / L := by
  classical
  have hperiod (x : ℕ) : x % L ∈ oneModDivisible m α ↔ x ∈ oneModDivisible m α := by
    constructor <;> rintro ⟨d, hc, hd, hx, hdiv⟩ <;> refine ⟨d, hc, hd, hx, ?_⟩
    · exact ((Nat.mod_modEq x L).dvd_iff (hcommon d hc hd hx)).mp hdiv
    · exact ((Nat.mod_modEq x L).dvd_iff (hcommon d hc hd hx)).mpr hdiv
  unfold oneModDensity
  simp_rw [count_eq]
  exact (tendsto_count_full hL hperiod).limUnder_eq

end MathlibExt.NumberTheory.OneModDivisorDensityErdosProblem697Wanted
