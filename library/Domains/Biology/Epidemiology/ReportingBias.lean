/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ThinnedPoissonRenewal
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Reporting bias in renewal estimates of the reproduction number

For nonnegative observations, positive reporting fractions and positive total exposures, constant
reporting leaves the estimate unchanged. With one-day serial intervals, the bias from a single
change in reporting depends on the observations at both ends of the time window.

## References

* [L. F. White and M. Pagano, *Reporting errors in infectious disease outbreaks, with an
  application to Pandemic Influenza A/H1N1* (Methods, equation (3), Propositions 1 and 2, and
  Appendix) (not read; unverified)][white2010reporting]
-/

namespace WantedExt.Biology.ThinnedPoissonRenewalWanted

open Finset
open scoped NNReal

-- With unit mass at lag one, every other summand in the exposure vanishes.
private lemma reportedExposure_one_day {k : ℕ} {p : ℕ → ℝ≥0}
    (hp : ∑ j ∈ Icc 1 k, p j = 1) (hp₁ : p 1 = 1) (M q : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    reportedExposure k p M q t = M (t - 1) / q (t - 1) := by
  have hk : 1 ≤ k := by
    by_contra! h
    simp [Icc_eq_empty_of_lt h] at hp
  have hmem : 1 ∈ Icc 1 k := mem_Icc.mpr ⟨le_rfl, hk⟩
  have htail : ∑ j ∈ (Icc 1 k).erase 1, p j = 0 := by
    simpa [hp₁, hp] using add_sum_erase (Icc 1 k) p hmem
  unfold reportedExposure
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, le_min hk ht⟩), hp₁]
  · simp
  · intro j hj hj₁
    have hjk := (mem_Icc.mp hj).2.trans (min_le_left k t)
    have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => (zero_le : 0 ≤ p i))).mp htail j
      (mem_erase.mpr ⟨hj₁, mem_Icc.mpr ⟨(mem_Icc.mp hj).1, hjk⟩⟩)
    simp [hz]

-- On a block with a common reporting fraction, division commutes with aggregation.
private lemma sum_div_on (s : Finset ℕ) (M q : ℕ → ℝ) {a : ℝ} (h : ∀ t ∈ s, q t = a) :
    (∑ t ∈ s, M t / q t) = (∑ t ∈ s, M t) / a := by
  rw [sum_div]
  exact sum_congr rfl fun t ht => by rw [h t ht]

-- The change day belongs to the first block.
private lemma split_corrected (M q : ℕ → ℝ) {a tc b T : ℕ} {q₁ q₂ : ℝ}
    (ha : a ≤ tc) (hb : tc ≤ b) (hT : b ≤ T)
    (h : ∀ t ≤ T, q t = if t ≤ tc then q₁ else q₂) :
    (∑ t ∈ Icc a b, M t / q t) =
      (∑ t ∈ Icc a tc, M t) / q₁ + (∑ t ∈ Ioc tc b, M t) / q₂ := by
  calc
    _ = (∑ t ∈ Icc a tc, M t / q t) + ∑ t ∈ Ioc tc b, M t / q t := by
      rw [Icc_eq_cons_Ioc (ha.trans hb), sum_cons, Icc_eq_cons_Ioc ha, sum_cons,
        add_assoc, sum_Ioc_consecutive _ ha hb]
    _ = _ := by
      congr 1
      · apply sum_div_on
        intro t ht
        have htc := (mem_Icc.mp ht).2
        simpa only [htc, ↓reduceIte] using h t (htc.trans (hb.trans hT))
      · apply sum_div_on
        intro t ht
        obtain ⟨hlt, hle⟩ := mem_Ioc.mp ht
        simpa only [hlt.not_ge, ↓reduceIte] using h t (hle.trans hT)

-- After the split, the only terms surviving cross multiplication are the endpoint terms.
private lemma bias_of_blocks {A B C D m₀ mT q₁ q₂ : ℝ} (hfirst : C = m₀ + A)
    (hlast : B = mT + D) (hC : 0 ≤ C) (hD : 0 ≤ D) (hn : 0 < C + D)
    (h₁ : 0 < q₁) (h₂ : 0 < q₂) :
    let r := q₂ / q₁
    let E := mT * A + m₀ * B
    let Rhat := (A + B) / (C + D)
    let Rtilde := (A / q₁ + B / q₂) / (C / q₁ + D / q₂)
    Rtilde - Rhat = (1 - r) * E / ((C + D) * (r * C + D)) ∧
      (0 < E → (q₁ < q₂ → Rtilde < Rhat) ∧ (q₂ < q₁ → Rhat < Rtilde)) ∧
      (E = 0 → Rtilde = Rhat) := by
  intro r E Rhat Rtilde
  have hr : 0 < r := div_pos h₂ h₁
  have hw : 0 < r * C + D := by
    rcases hC.eq_or_lt with h | h
    · simpa [← h] using hn
    · exact add_pos_of_pos_of_nonneg (mul_pos hr h) hD
  have rescale (x y : ℝ) : x / q₁ + y / q₂ = (r * x + y) / q₂ := by
    dsimp [r]
    field_simp
  have hcross : B * C - A * D = E := by
    dsimp [E]
    rw [hfirst, hlast]
    ring
  have hdiff : Rtilde - Rhat = (1 - r) * E / ((C + D) * (r * C + D)) := by
    dsimp only [Rtilde, Rhat]
    rw [rescale, rescale, div_div_div_cancel_right₀ h₂.ne', div_sub_div _ _ hw.ne' hn.ne',
      mul_comm (r * C + D) (C + D), ← hcross]
    congr 1
    ring
  refine ⟨hdiff, fun hE => ⟨?_, ?_⟩, ?_⟩
  · intro h
    apply sub_neg.mp
    rw [hdiff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ((one_lt_div h₁).mpr h)) hE)
      (mul_pos hn hw)
  · intro h
    apply sub_pos.mp
    rw [hdiff]
    exact div_pos (mul_pos (sub_pos.mpr ((div_lt_one h₁).mpr h)) hE) (mul_pos hn hw)
  · intro hE
    exact sub_eq_zero.mp (by simpa [hE] using hdiff)

/-- **Effect of a change in reporting on the reproduction number estimate.**
Let `M` be nonnegative observations and `q` positive reporting fractions on days `0` through
`T`. For a serial interval distribution on `1, …, k`, assume both total exposures are positive.
Constant reporting gives the same ratio of cases to exposure with or without correction.

If all serial intervals are one day, the naive denominator counts cases on days `0, …, T-1`.
Suppose reporting changes from `q₁` to `q₂` just after day `tc`, where `1 ≤ tc < T`.
Split the observed numerator into `A, B` and denominator into `C, D` at the end of day `tc`.
With `r = q₂ / q₁` and `E = M T * A + M 0 * B`, the corrected estimate minus the naive one is
`(1 - r) * E / ((C + D) * (r * C + D))`. For `E > 0`, better reporting makes the naive
estimate larger than the corrected one and worse reporting makes it smaller. For `E = 0`
they agree. The denominator including day `T-1` and the strictness condition follow the
ATLAS page's corrections to Proposition 2.

Source: [L. F. White and M. Pagano, *Reporting errors in infectious disease outbreaks, with an
application to Pandemic Influenza A/H1N1* (Methods, equation (3), Propositions 1 and 2, and
Appendix) (not read; unverified)][white2010reporting]. -/
public theorem naiveReproductionNumberBias (T k : ℕ) (p : ℕ → ℝ≥0) (M q : ℕ → ℝ)
    (hp : ∑ j ∈ Finset.Icc 1 k, p j = 1)
    (hM : ∀ t ≤ T, 0 ≤ M t) (hq : ∀ t ≤ T, 0 < q t)
    (hNaive : 0 < ∑ t ∈ Finset.Icc 1 T, reportedExposure k p M (fun _ => 1) t)
    (hCorrected : 0 < ∑ t ∈ Finset.Icc 1 T, reportedExposure k p M q t) :
    let Rhat := (∑ t ∈ Finset.Icc 1 T, M t) /
      (∑ t ∈ Finset.Icc 1 T, reportedExposure k p M (fun _ => 1) t)
    let Rtilde := (∑ t ∈ Finset.Icc 1 T, M t / q t) /
      (∑ t ∈ Finset.Icc 1 T, reportedExposure k p M q t)
    ((∀ t ≤ T, q t = q 0) → Rhat = Rtilde) ∧
    (p 1 = 1 →
      Rhat = (∑ t ∈ Finset.Icc 1 T, M t) / (∑ t ∈ Finset.Icc 1 T, M (t - 1)) ∧
      ∀ (tc : ℕ) (q₁ q₂ : ℝ), 1 ≤ tc → tc < T →
        (∀ t ≤ T, q t = if t ≤ tc then q₁ else q₂) →
        let A := ∑ t ∈ Finset.Icc 1 tc, M t
        let B := ∑ t ∈ Finset.Ioc tc T, M t
        let C := ∑ t ∈ Finset.Icc 0 tc, M t
        let D := ∑ t ∈ Finset.Ioo tc T, M t
        let r := q₂ / q₁
        let E := M T * A + M 0 * B
        Rtilde - Rhat = (1 - r) * E / ((C + D) * (r * C + D)) ∧
        (0 < E → (q₁ < q₂ → Rtilde < Rhat) ∧ (q₂ < q₁ → Rhat < Rtilde)) ∧
        (E = 0 → Rtilde = Rhat)) := by
  intro Rhat Rtilde
  constructor
  · intro h
    have hden : (∑ t ∈ Icc 1 T, reportedExposure k p M q t) =
        (∑ t ∈ Icc 1 T, reportedExposure k p M (fun _ => 1) t) / q 0 := by
      simp only [reportedExposure, sum_div, div_one]
      refine sum_congr rfl fun t ht => sum_congr rfl fun j _ => ?_
      rw [h (t - j) ((Nat.sub_le t j).trans (mem_Icc.mp ht).2), mul_div_assoc]
    apply (div_eq_div_iff hNaive.ne' hCorrected.ne').mpr
    rw [hden, sum_div_on _ M q (fun t ht => h t (mem_Icc.mp ht).2)]
    ring
  · intro hp₁
    have lag (s : ℕ → ℝ) : (∑ t ∈ Icc 1 T, reportedExposure k p M s t) =
        ∑ t ∈ Icc 1 T, M (t - 1) / s (t - 1) :=
      sum_congr rfl fun _ ht => reportedExposure_one_day hp hp₁ M s (mem_Icc.mp ht).1
    have lag₁ := lag (fun _ => 1)
    simp only [div_one] at lag₁
    refine ⟨congrArg (fun x => (∑ t ∈ Icc 1 T, M t) / x) lag₁, ?_⟩
    intro tc q₁ q₂ htc₁ htc hstep
    have den (s : ℕ → ℝ) {u v : ℝ} (hs : ∀ t ≤ T, s t = if t ≤ tc then u else v) :
        (∑ t ∈ Icc 1 T, reportedExposure k p M s t) =
          (∑ t ∈ Icc 0 tc, M t) / u + (∑ t ∈ Ioo tc T, M t) / v := by
      have shift := sum_Ico_add_right_sub_eq (f := fun t => M t / s t) 0 T 1
      rw [Ico_add_one_right_eq_Icc, zero_add] at shift
      rw [lag, shift, ← Icc_sub_one_right_eq_Ico_of_not_isMin (not_isMin_of_lt htc),
        split_corrected M s (Nat.zero_le tc) (Nat.le_sub_one_of_lt htc) (Nat.sub_le T 1) hs,
        Ioc_sub_one_right_eq_Ioo]
    have one (t : ℕ) (_ : t ≤ T) : (1 : ℝ) = if t ≤ tc then 1 else 1 := by simp
    have den₁ := den (fun _ => 1) one
    have num₁ := split_corrected M (fun _ => 1) htc₁ htc.le le_rfl one
    simp only [div_one] at den₁ num₁
    rw [den₁] at hNaive
    simp only [Rhat, Rtilde, den₁, num₁, den q hstep, split_corrected M q htc₁ htc.le le_rfl hstep]
    apply bias_of_blocks
    · rw [Icc_eq_cons_Ioc (Nat.zero_le tc), sum_cons, ← Icc_add_one_left_eq_Ioc, zero_add]
    · rw [Ioc_eq_cons_Ioo htc, sum_cons]
    · exact sum_nonneg fun t ht => hM t ((mem_Icc.mp ht).2.trans htc.le)
    · exact sum_nonneg fun t ht => hM t (mem_Ioo.mp ht).2.le
    · exact hNaive
    · simpa [hstep 0 (Nat.zero_le T)] using hq 0 (Nat.zero_le T)
    · simpa [hstep T le_rfl, htc.not_ge] using hq T le_rfl

end WantedExt.Biology.ThinnedPoissonRenewalWanted
