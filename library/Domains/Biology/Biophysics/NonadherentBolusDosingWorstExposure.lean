/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.NonadherentBolusDosing

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Worst-case relative exposure of missed-dose protocols

For the single-dose, boost, triple-dose and all-dose protocols of the nonadherent bolus dosing
model, `worstExposure_missed_dose_protocols` gives the supremum of the relative exposure over all
adherence records.

## References

* [E. D. Counterman and S. D. Lawley, *What should patients do if they miss a dose of medication? A
  theoretical approach*][countermanLawley2021missed]
-/

public section

namespace Domains.Biology.Biophysics.NonadherentBolusDosingWorstExposure

open WantedExt.Biology.NonadherentBolusDosingWanted
open scoped ENNReal

/- The dose multipliers of the canonical protocols, as the model's main theorem gives them. -/
private lemma dose_formulas :
    (∀ ξ n, dose (boost 0) ξ n = dose single ξ n) ∧
    (∀ b : ℝ, ∀ ξ n, dose (boost b) ξ n =
      if ξ n then if ξ (n - 1) then 1 else 1 + b else 0) ∧
    (∀ ξ n, dose triple ξ n =
      if ξ n then if ξ (n - 1) then 1 else if ξ (n - 2) then 2 else 3 else 0) ∧
    (∀ ξ n, dose allDose ξ n =
      if 0 ≤ missHistory ξ n then (missHistory ξ n : ℝ) + 1 else 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h₀, hb, ht, ha, -⟩ :=
    nonadherent_bolus_dosing 1 1 1 1 1 0 ⟨1 / 2, by norm_num, by norm_num⟩ one_pos one_pos le_rfl
      one_pos one_pos one_pos le_rfl (by norm_num) (by norm_num)
  exact ⟨h₀, hb, ht, ha⟩

/- If a nonnegative `V` absorbs every dose, that is `dose q ξ n + α * V (n - 1) ≤ V n`, then it
bounds every discounted sum of doses, and so the exposure. -/
private lemma extendedExposure_le {α : ℝ} {q : Protocol} {ξ : Adherence} {V : ℤ → ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hd : ∀ n, 0 ≤ dose q ξ n) (hV₀ : ∀ n, 0 ≤ V n)
    (hV : ∀ n, dose q ξ n + α * V (n - 1) ≤ V n) :
    extendedExposure α q ξ ≤ ENNReal.ofReal ((1 - α) * V 0) := by
  have hS (N : ℕ) : ∀ t : ℤ, ∑ n ∈ Finset.range N, α ^ n * dose q ξ (t - n) ≤ V t := by
    induction N with
    | zero => intro t; simpa using hV₀ t
    | succ N ih =>
      intro t
      have h : ∑ n ∈ Finset.range N, α ^ (n + 1) * dose q ξ (t - ((n + 1 : ℕ) : ℤ)) =
          α * ∑ n ∈ Finset.range N, α ^ n * dose q ξ (t - 1 - n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [show t - ((n + 1 : ℕ) : ℤ) = t - 1 - n by push_cast; ring]
        ring
      rw [Finset.sum_range_succ', h]
      have h1 := mul_le_mul_of_nonneg_left (ih (t - 1)) hα₀
      have h2 := hV t
      simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero]
      linarith
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ =>
    mul_nonneg (mul_nonneg (sub_nonneg.2 hα₁) (pow_nonneg hα₀ n)) (hd _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := mul_le_mul_of_nonneg_left (hS N 0) (sub_nonneg.2 hα₁)
  rw [Finset.mul_sum] at h
  simpa only [zero_sub, mul_assoc] using h

/- A record whose dose at each of the times `0, -k, -2k, …` is `c` has exposure at least
`(1 - α) c / (1 - α ^ k)`. -/
private lemma le_extendedExposure {α c : ℝ} {k : ℕ} {q : Protocol} {ξ : Adherence} (hk : 0 < k)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hc : 0 ≤ c)
    (hd : ∀ n : ℕ, dose q ξ (-((k * n : ℕ) : ℤ)) = c) :
    ENNReal.ofReal ((1 - α) * c / (1 - α ^ k)) ≤ extendedExposure α q ξ := by
  have hsum : HasSum (fun n : ℕ => (1 - α) * α ^ (k * n) * c) ((1 - α) * c / (1 - α ^ k)) := by
    have h := (hasSum_geometric_of_lt_one (pow_nonneg hα₀ k)
      (pow_lt_one₀ hα₀ hα₁ hk.ne')).mul_left ((1 - α) * c)
    rw [← div_eq_mul_inv] at h
    refine h.congr_fun fun n => ?_
    rw [pow_mul]
    ring
  calc ENNReal.ofReal ((1 - α) * c / (1 - α ^ k))
      = ∑' n : ℕ, ENNReal.ofReal ((1 - α) * α ^ (k * n) * c) := by
        rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg
          (mul_nonneg (sub_nonneg.2 hα₁.le) (pow_nonneg hα₀ _)) hc) hsum.summable]
    _ = ∑' n : ℕ, ENNReal.ofReal
          ((1 - α) * α ^ (k * n) * dose q ξ (-((k * n : ℕ) : ℤ))) := by simp only [hd]
    _ ≤ extendedExposure α q ξ :=
        tsum_comp_le_tsum_of_injective (mul_right_injective₀ hk.ne')
          fun n => ENNReal.ofReal ((1 - α) * α ^ n * dose q ξ (-(n : ℤ)))

private lemma worstExposure_boost {α b : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hb : 0 ≤ b) :
    worstExposure α (boost b) = ENNReal.ofReal (max 1 ((1 + b) / (1 + α))) := by
  have hdose := dose_formulas.2.1 b
  have h1 : 0 < 1 - α := sub_pos.2 hα₁
  have h2 : 0 < 1 + α := by linarith
  apply le_antisymm
  · refine iSup_le fun ξ => ?_
    obtain ⟨M, hM⟩ : ∃ M, (1 - α) * M = max 1 ((1 + b) / (1 + α)) :=
      ⟨_, mul_div_cancel₀ _ h1.ne'⟩
    have hM1 : 1 ≤ (1 - α) * M := hM ▸ le_max_left _ _
    have hM2 : 1 + b ≤ (1 + α) * ((1 - α) * M) := by
      rw [hM, mul_comm, ← div_le_iff₀ h2]
      exact le_max_right _ _
    have hM0 : 0 ≤ M := by
      by_contra h
      nlinarith
    rw [← hM]
    refine (extendedExposure_le (V := fun n => if ξ n then M else α * M) hα₀.le hα₁.le ?_ ?_
      ?_).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ h1.le))
    · intro n
      rw [hdose]
      split_ifs <;> linarith
    · intro n
      split_ifs <;> positivity
    · intro n
      rw [hdose]
      split_ifs <;> nlinarith [mul_nonneg hα₀.le hM0]
    · split_ifs
      · exact le_rfl
      · nlinarith
  · rcases le_total 1 ((1 + b) / (1 + α)) with h | h
    · rw [max_eq_right h]
      refine le_iSup_of_le (fun n => decide (2 ∣ n)) ?_
      refine le_trans (le_of_eq ?_) (le_extendedExposure (c := 1 + b) (k := 2) two_pos hα₀.le hα₁
        (by linarith) fun n => ?_)
      · congr 1
        rw [show 1 - α ^ 2 = (1 - α) * (1 + α) by ring, mul_div_mul_left _ _ h1.ne']
      · rw [hdose, ite_eq_left (by simp), ite_eq_right (by simp; omega)]
    · rw [max_eq_left h]
      refine le_iSup_of_le (fun _ => true) ?_
      refine le_trans (le_of_eq ?_) (le_extendedExposure (c := 1) (k := 1) one_pos hα₀.le hα₁
        zero_le_one fun n => ?_)
      · rw [pow_one, mul_one, div_self h1.ne']
      · rw [hdose]
        simp

private lemma worstExposure_triple {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    worstExposure α triple = ENNReal.ofReal (3 / (1 + α + α ^ 2)) := by
  have hdose := dose_formulas.2.2.1
  have h1 : 0 < 1 - α := sub_pos.2 hα₁
  have h2 : 0 < 1 + α + α ^ 2 := by positivity
  apply le_antisymm
  · refine iSup_le fun ξ => ?_
    obtain ⟨M, hM⟩ : ∃ M, (1 - α) * M = 3 / (1 + α + α ^ 2) := ⟨_, mul_div_cancel₀ _ h1.ne'⟩
    have hM3 : (1 + α + α ^ 2) * ((1 - α) * M) = 3 := by rw [hM, mul_div_cancel₀ _ h2.ne']
    have hM0 : 0 ≤ M := by
      by_contra h
      nlinarith [mul_pos h2 h1]
    have hM1 : 1 ≤ (1 - α) * M := by
      rw [hM, le_div_iff₀ h2]
      nlinarith
    have hM2 : 2 ≤ (1 + α) * ((1 - α) * M) := by
      rw [hM, ← mul_div_assoc, le_div_iff₀ h2]
      nlinarith
    rw [← hM]
    refine (extendedExposure_le
      (V := fun n => if ξ n then M else if ξ (n - 1) then α * M else α ^ 2 * M) hα₀.le hα₁.le ?_ ?_
      ?_).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ h1.le))
    · intro n
      rw [hdose]
      split_ifs <;> norm_num
    · intro n
      split_ifs <;> positivity
    · intro n
      rw [hdose]
      rw [show n - 1 - 1 = n - 2 by ring]
      have h3 : α * (α * M) ≤ α * M := by nlinarith [mul_nonneg hα₀.le hM0]
      split_ifs <;> nlinarith
    · split_ifs
      · exact le_rfl
      · nlinarith
      · nlinarith [mul_nonneg hα₀.le hM0]
  · refine le_iSup_of_le (fun n => decide (3 ∣ n)) ?_
    refine le_trans (le_of_eq ?_) (le_extendedExposure (c := 3) (k := 3) three_pos hα₀.le hα₁
      (by norm_num) fun n => ?_)
    · congr 1
      rw [show 1 - α ^ 3 = (1 - α) * (1 + α + α ^ 2) by ring, mul_div_mul_left _ _ h1.ne']
    · rw [hdose, ite_eq_left (by simp), ite_eq_right (by simp; omega),
        ite_eq_right (by simp; omega)]

/- When the doses taken are those at the times `0` and `-(k + 1)`, the consecutive-miss history at
time `0` is `k`. -/
private lemma missHistory_zero (k : ℕ) :
    missHistory (fun n => decide (n = 0 ∨ n = -((k : ℤ) + 1))) 0 = k := by
  have h : ∃ j : ℕ, (fun n : ℤ => decide (n = 0 ∨ n = -((k : ℤ) + 1))) (0 - 1 - (j : ℤ)) = true :=
    ⟨k, by simp; omega⟩
  have hlast : lastSuccess (fun n => decide (n = 0 ∨ n = -((k : ℤ) + 1))) (0 - 1) = some k := by
    unfold lastSuccess
    rw [dite_eq_left h, Option.some_inj, Nat.find_eq_iff]
    exact ⟨by simp; omega, fun j hj => by simp; omega⟩
  rw [missHistory, hlast]
  simp

private lemma worstExposure_allDose {α : ℝ} (hα₁ : α < 1) : worstExposure α allDose = ⊤ := by
  have h1 : 0 < 1 - α := sub_pos.2 hα₁
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨k, hk⟩ := exists_nat_ge ((r : ℝ) / (1 - α))
  refine le_iSup_of_le (fun n => decide (n = 0 ∨ n = -((k : ℤ) + 1))) ?_
  refine le_trans ?_ (le_tsum _ 0)
  rw [show -((0 : ℕ) : ℤ) = 0 by simp, dose_formulas.2.2.2, missHistory_zero,
    ite_eq_left (Int.natCast_nonneg k), pow_zero, mul_one, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ h1] at hk
  push_cast
  nlinarith

/-- **Worst-case relative exposure of missed-dose protocols.** In the nonadherent bolus dosing
model, let $\alpha$, with $0 < \alpha < 1$, be the fraction of the drug that survives one dosing
interval. The worst-case relative exposure $\lambda$ of a protocol (`worstExposure`) is the
supremum, over all adherence records $\xi \in \{0, 1\}^{\mathbb Z}$, of the relative exposure
$(1 - \alpha) \sum_{n \ge 0} \alpha^n f_{-n} \in [0, \infty]$, where $f_{-n}$ is the number of doses
that the protocol gives at time $-n$. At a missed dose this number is $0$.

* When a dose is taken, a boost protocol gives $1 + b$ doses, with $b \ge 0$, if the previous dose
  was missed, and one dose otherwise. Its worst case is
  $\lambda = \max\{1, (1 + b)/(1 + \alpha)\}$.
* In particular, $\lambda = 1$ for the single-dose protocol, which gives one dose whenever a dose is
  taken; $\lambda = 2/(1 + \alpha)$ for the double-dose protocol ($b = 1$); $\lambda = 1$ for the
  fractional protocol ($b = \alpha$); and $\lambda = \max\{1, 3/(2(1 + \alpha))\}$ for the
  $1.5$-dose protocol ($b = 1/2$).
* The triple-dose protocol gives one dose if the previous dose was taken, two if it was missed and
  the one before was taken, and three if both were missed. Its worst case is
  $\lambda = 3/(1 + \alpha + \alpha^2)$.
* The all-dose protocol gives $k + 1$ doses after exactly $k$ consecutive misses, and one dose if no
  earlier dose was taken. Its worst case is $\lambda = \infty$.

Source: [E. D. Counterman and S. D. Lawley, *What should patients do if they miss a dose of
medication? A theoretical approach* (Section 2.1.5, Theorem 1, and Appendix Section A.4, Theorem 3;
in arXiv:2102.05442, Theorems 1 and 7)][countermanLawley2021missed]. -/
theorem worstExposure_missed_dose_protocols {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (∀ b : ℝ, 0 ≤ b →
      worstExposure α (boost b) = ENNReal.ofReal (max 1 ((1 + b) / (1 + α)))) ∧
    worstExposure α single = 1 ∧
    worstExposure α (boost 1) = ENNReal.ofReal (2 / (1 + α)) ∧
    worstExposure α (boost α) = 1 ∧
    worstExposure α (boost (1 / 2)) = ENNReal.ofReal (max 1 (3 / (2 * (1 + α)))) ∧
    worstExposure α triple = ENNReal.ofReal (3 / (1 + α + α ^ 2)) ∧
    worstExposure α allDose = ⊤ := by
  have h2 : 0 < 1 + α := by linarith
  refine ⟨fun b hb => worstExposure_boost hα₀ hα₁ hb, ?_, ?_, ?_, ?_,
    worstExposure_triple hα₀ hα₁, worstExposure_allDose hα₁⟩
  · have h : worstExposure α single = worstExposure α (boost 0) := by
      simp only [worstExposure, extendedExposure, dose_formulas.1]
    rw [h, worstExposure_boost hα₀ hα₁ le_rfl, add_zero, max_eq_left, ENNReal.ofReal_one]
    rw [div_le_one h2]
    linarith
  · rw [worstExposure_boost hα₀ hα₁ zero_le_one, one_add_one_eq_two, max_eq_right]
    rw [le_div_iff₀ h2]
    linarith
  · rw [worstExposure_boost hα₀ hα₁ hα₀.le, div_self h2.ne', max_self, ENNReal.ofReal_one]
  · rw [worstExposure_boost hα₀ hα₁ (by norm_num)]
    congr 2
    field_simp
    norm_num

end Domains.Biology.Biophysics.NonadherentBolusDosingWorstExposure
