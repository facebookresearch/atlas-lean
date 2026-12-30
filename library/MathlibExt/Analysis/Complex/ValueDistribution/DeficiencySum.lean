/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.ExtremalRadii
public import MathlibExt.Analysis.Complex.ValueDistribution.LimitStarMap
public import Mathlib.Analysis.Complex.Cardinality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Functions of finite order with deficiency sum two

A non-constant meromorphic function of finite order `ρ` whose deficiencies have sum two satisfies
`2 * ρ = n` for an integer `n ≥ 2`, and every deficiency is an integer multiple of `2 / n`.
-/

public section

open MeasureTheory Metric Real Set Filter Topology MeromorphicOn

namespace ValueDistribution

section inversion

variable {f : ℂ → ℂ}

-- The function `1 / (f - c)` is not constant if `f` is not constant.
theorem order_inv_sub_ne_top (hord : ∀ b z, meromorphicOrderAt (fun z ↦ f z - b) z ≠ ⊤)
    (c b z : ℂ) :
    meromorphicOrderAt (fun z ↦ (f z - c)⁻¹ - b) z ≠ ⊤ := by
  intro h
  refine hord (c + b⁻¹) z ?_
  rw [meromorphicOrderAt_eq_top_iff] at h ⊢
  filter_upwards [h] with w hw
  rw [← sub_eq_zero.1 hw, inv_inv]
  ring

-- The characteristic functions of `f` and `1 / (f - c)` differ by a bounded function.
theorem exists_abs_characteristic_inv_sub_le (hf : Meromorphic f) (c : ℂ) : ∃ C, 0 ≤ C ∧ ∀ r,
    |characteristic (fun z ↦ (f z - c)⁻¹) ⊤ r - characteristic f ⊤ r| ≤ C := by
  have hfc : Meromorphic fun z ↦ f z - c := hf.sub (Meromorphic.const c)
  set C₁ := log⁺ ‖c‖ + Real.log 2 with hC₁
  set C₂ := max |Real.log ‖f 0 - c‖| |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ f z - c) 0‖|
    with hC₂
  have hC₁0 : 0 ≤ C₁ := add_nonneg Real.posLog_nonneg (Real.log_nonneg (by norm_num))
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨C₁ + C₂, by positivity, fun r ↦ ?_⟩
  have h1 := abs_le.1 (abs_characteristic_sub_characteristic_shift_le (a₀ := c) (r := r) hf)
  have h2 := abs_le.1 (characteristic_sub_characteristic_inv_le (R := r) hfc)
  have h3 : (fun z ↦ f z - c)⁻¹ = fun z ↦ (f z - c)⁻¹ := rfl
  rw [h3] at h2
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The value of `f` corresponding to the value `b` of `1 / (f - c)`. -/
noncomputable def invValue (c b : ℂ) : WithTop ℂ := by
  classical exact if b = 0 then ⊤ else ((c + b⁻¹ : ℂ) : WithTop ℂ)

theorem invValue_zero (c : ℂ) : invValue c 0 = ⊤ := by simp [invValue]

theorem invValue_of_ne_zero (c : ℂ) {b : ℂ} (hb : b ≠ 0) :
    invValue c b = ((c + b⁻¹ : ℂ) : WithTop ℂ) := by simp [invValue, hb]

theorem invValue_injective (c : ℂ) : Function.Injective (invValue c) := by
  intro b b' h
  rcases eq_or_ne b 0 with rfl | hb <;> rcases eq_or_ne b' 0 with rfl | hb'
  · rfl
  · rw [invValue_zero, invValue_of_ne_zero c hb'] at h
    exact absurd h.symm (WithTop.coe_ne_top)
  · rw [invValue_zero, invValue_of_ne_zero c hb] at h
    exact absurd h (WithTop.coe_ne_top)
  · rw [invValue_of_ne_zero c hb, invValue_of_ne_zero c hb', WithTop.coe_inj, add_right_inj,
      inv_inj] at h
    exact h

theorem exists_invValue_eq {c : ℂ} {a : WithTop ℂ} (ha : a ≠ (c : WithTop ℂ)) :
    ∃ b, invValue c b = a := by
  induction a with
  | top => exact ⟨0, invValue_zero c⟩
  | coe a =>
    have h1 : a - c ≠ 0 := by
      rw [sub_ne_zero]
      rintro rfl
      exact ha rfl
    refine ⟨(a - c)⁻¹, ?_⟩
    rw [invValue_of_ne_zero c (inv_ne_zero h1), inv_inv]
    congr 1
    ring

-- Closeness of `t` to `b⁻¹` implies closeness of `t⁻¹` to `b`.
theorem posLog_inv_norm_sub_inv_le {b : ℂ} (hb : b ≠ 0) (t : ℂ) :
    log⁺ ‖t - b⁻¹‖⁻¹ ≤ log⁺ ‖t⁻¹ - b‖⁻¹ + (log⁺ (2 * ‖b‖) + log⁺ (2 * ‖b‖ ^ 2)) := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have h0 : 0 ≤ log⁺ ‖t⁻¹ - b‖⁻¹ := Real.posLog_nonneg
  have h1 : 0 ≤ log⁺ (2 * ‖b‖) := Real.posLog_nonneg
  have h2 : 0 ≤ log⁺ (2 * ‖b‖ ^ 2) := Real.posLog_nonneg
  rcases le_or_gt ‖t‖ (‖b‖⁻¹ / 2) with ht | ht
  · have h3 : ‖b‖⁻¹ / 2 ≤ ‖t - b⁻¹‖ := by
      have h4 := norm_sub_norm_le b⁻¹ t
      rw [norm_sub_rev, norm_inv] at h4
      linarith
    have h4 : ‖t - b⁻¹‖⁻¹ ≤ 2 * ‖b‖ := by
      calc ‖t - b⁻¹‖⁻¹ ≤ (‖b‖⁻¹ / 2)⁻¹ := inv_anti₀ (by positivity) h3
        _ = 2 * ‖b‖ := by rw [inv_div, div_inv_eq_mul]
    have h5 := Real.posLog_le_posLog (neg_one_lt_zero.le.trans (by positivity)) h4
    linarith
  · have ht0 : 0 < ‖t‖ := lt_trans (by positivity) ht
    have ht' : t ≠ 0 := norm_pos_iff.1 ht0
    have h3 : ‖t⁻¹ - b‖ = ‖b‖ * ‖t - b⁻¹‖ / ‖t‖ := by
      rw [← norm_mul, ← norm_div, ← norm_neg]
      congr 1
      field_simp
      ring
    have h4 : ‖t - b⁻¹‖⁻¹ ≤ 2 * ‖b‖ ^ 2 * ‖t⁻¹ - b‖⁻¹ := by
      rw [h3, inv_div, mul_div_assoc', mul_comm ‖b‖ ‖t - b⁻¹‖]
      rcases (norm_nonneg (t - b⁻¹)).eq_or_lt with h5 | h5
      · rw [← h5]
        simp
      · rw [le_div_iff₀ (by positivity), ← mul_assoc, inv_mul_cancel₀ h5.ne', one_mul]
        have h6 : ‖b‖⁻¹ / 2 * (2 * ‖b‖ ^ 2) ≤ ‖t‖ * (2 * ‖b‖ ^ 2) := by gcongr
        have h7 : ‖b‖⁻¹ / 2 * (2 * ‖b‖ ^ 2) = ‖b‖ := by field_simp
        linarith
    have h5 := Real.posLog_le_posLog (neg_one_lt_zero.le.trans (by positivity)) h4
    have h6 := Real.posLog_mul (x := 2 * ‖b‖ ^ 2) (y := ‖t⁻¹ - b‖⁻¹)
    linarith

-- The proximity function of `f` to the value corresponding to `b` is bounded by that of
-- `1 / (f - c)` to `b`, up to a constant.
theorem exists_proximity_invValue_le (hf : Meromorphic f) (c b : ℂ) : ∃ C, 0 ≤ C ∧ ∀ r,
    proximity f (invValue c b) r ≤ proximity (fun z ↦ (f z - c)⁻¹) (b : WithTop ℂ) r + C := by
  have hfc : Meromorphic fun z ↦ f z - c := hf.sub (Meromorphic.const c)
  have hF : Meromorphic fun z ↦ (f z - c)⁻¹ := hfc.inv
  have hFb : Meromorphic fun z ↦ (f z - c)⁻¹ - b := hF.sub (Meromorphic.const b)
  have i1 (r : ℝ) : CircleIntegrable (fun z ↦ log⁺ ‖(f z - c)⁻¹ - b‖⁻¹) 0 r := by
    have h1 := hFb.inv.meromorphicOn.circleIntegrable_posLog_norm (c := 0) (R := r)
    simpa only [Pi.inv_apply, norm_inv] using h1
  have key {φ : ℂ → ℝ} (hφ : ∀ r, CircleIntegrable φ 0 r) {C : ℝ}
      (hle : ∀ z, φ z ≤ log⁺ ‖(f z - c)⁻¹ - b‖⁻¹ + C) (r : ℝ) :
      circleAverage φ 0 r ≤ proximity (fun z ↦ (f z - c)⁻¹) (b : WithTop ℂ) r + C := by
    have h1 := circleAverage_mono (hφ r) ((i1 r).add (circleIntegrable_const C 0 r))
      fun z _ ↦ hle z
    rw [circleAverage_add (i1 r) (circleIntegrable_const C 0 r), circleAverage_const] at h1
    rw [proximity_coe]
    exact h1
  rcases eq_or_ne b 0 with rfl | hb
  · refine ⟨log⁺ ‖c‖ + Real.log 2,
      add_nonneg Real.posLog_nonneg (Real.log_nonneg (by norm_num)), fun r ↦ ?_⟩
    rw [invValue_zero, proximity_top]
    refine key (fun r ↦ hf.meromorphicOn.circleIntegrable_posLog_norm) (fun z ↦ ?_) r
    have h1 := Real.posLog_norm_add_le (f z - c) c
    rw [sub_add_cancel] at h1
    rw [sub_zero, norm_inv, inv_inv]
    linarith
  · refine ⟨log⁺ (2 * ‖b‖) + log⁺ (2 * ‖b‖ ^ 2),
      add_nonneg Real.posLog_nonneg Real.posLog_nonneg, fun r ↦ ?_⟩
    rw [invValue_of_ne_zero c hb, proximity_coe]
    refine key (fun r ↦ ?_) (fun z ↦ ?_) r
    · have h1 : Meromorphic fun z ↦ f z - (c + b⁻¹) := hf.sub (Meromorphic.const _)
      have h2 := h1.inv.meromorphicOn.circleIntegrable_posLog_norm (c := 0) (R := r)
      simpa only [Pi.inv_apply, norm_inv] using h2
    · have h1 := posLog_inv_norm_sub_inv_le hb (f z - c)
      rwa [sub_sub] at h1

end inversion

/-- **Functions with deficiency sum two.** Let `f` be a non-constant meromorphic function with
characteristic function `T` such that the upper limit of `log T (exp s) / s` as `s → ∞` is `ρ ≥ 0`.
For `a` in the Riemann sphere let `d a ∈ [0, 1]`, not zero for at most countably many `a`, be such
that `(d a - ε) * T` is at most the proximity function of `f` to `a` for every `ε > 0` and large
radii, and let the finite sums of the `d a` come arbitrarily close to `2` or exceed it. Then `2 * ρ`
is an integer `n ≥ 2`, and `n * d a` is an even integer for every `a`. -/
theorem exists_nat_two_mul_eq_of_deficiency {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : ∀ b z, meromorphicOrderAt (fun z ↦ f z - b) z ≠ ⊤) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hup : ∀ η > 0, ∀ᶠ s in atTop, Real.log (characteristic f ⊤ (exp s)) ≤ (ρ + η) * s)
    (hlow : ∀ η > 0, ∃ᶠ s in atTop, (ρ - η) * s ≤ Real.log (characteristic f ⊤ (exp s)))
    {d : WithTop ℂ → ℝ} (hd0 : ∀ a, 0 ≤ d a) (hd1 : ∀ a, d a ≤ 1)
    (hd : ∀ a, ∀ ε > 0, ∀ᶠ R in atTop, (d a - ε) * characteristic f ⊤ R ≤ proximity f a R)
    (hcount : {a | d a ≠ 0}.Countable)
    (hsum : ∀ ε > 0, ∃ A : Finset (WithTop ℂ), 2 - ε ≤ ∑ a ∈ A, d a) :
    ∃ n : ℕ, 2 ≤ n ∧ 2 * ρ = n ∧ ∀ a, ∃ k : ℕ, n * d a = 2 * k := by
  classical
  -- a finite value of deficiency zero
  obtain ⟨c, hc⟩ : ∃ c : ℂ, d (c : WithTop ℂ) = 0 := by
    by_contra! h
    refine not_countable_complex ?_
    have h1 : ((fun c : ℂ ↦ (c : WithTop ℂ)) ⁻¹' {a | d a ≠ 0}).Countable :=
      hcount.preimage WithTop.coe_injective
    rwa [eq_univ_of_forall (s := (fun c : ℂ ↦ (c : WithTop ℂ)) ⁻¹' {a | d a ≠ 0}) h] at h1
  set F : ℂ → ℂ := fun z ↦ (f z - c)⁻¹ with hF
  have hFm : Meromorphic F := (hf.sub (Meromorphic.const c)).inv
  have hFo : ∀ b z, meromorphicOrderAt (fun z ↦ F z - b) z ≠ ⊤ := order_inv_sub_ne_top hord c
  obtain ⟨C, hC0, hC⟩ := exists_abs_characteristic_inv_sub_le hf c
  have hT := tendsto_characteristic_atTop hf hord
  have hTF := tendsto_characteristic_atTop hFm hFo
  -- the growth of the characteristic of `F`
  have hexp := Real.tendsto_exp_atTop
  have hcomp : ∀ᶠ s in atTop, 0 < characteristic f ⊤ (exp s) ∧ 0 < characteristic F ⊤ (exp s) ∧
      characteristic F ⊤ (exp s) ≤ 2 * characteristic f ⊤ (exp s) ∧
      characteristic f ⊤ (exp s) ≤ 2 * characteristic F ⊤ (exp s) := by
    filter_upwards [(hT.comp hexp).eventually_ge_atTop (C + 1),
      (hTF.comp hexp).eventually_ge_atTop (C + 1)] with s h1 h2
    have h3 := abs_le.1 (hC (exp s))
    simp only [Function.comp_apply] at h1 h2
    refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> linarith [h3.1, h3.2]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hupF : ∀ η > 0, ∀ᶠ s in atTop, Real.log (characteristic F ⊤ (exp s)) ≤ (ρ + η) * s := by
    intro η hη
    filter_upwards [hup (η / 2) (half_pos hη), hcomp,
      eventually_ge_atTop (Real.log 2 / (η / 2))] with s h1 h2 h3
    rw [div_le_iff₀ (half_pos hη)] at h3
    have h4 := Real.log_le_log h2.2.1 h2.2.2.1
    rw [Real.log_mul two_ne_zero h2.1.ne'] at h4
    linarith
  have hlowF : ∀ η > 0, ∃ᶠ s in atTop,
      (ρ - η) * s ≤ Real.log (characteristic F ⊤ (exp s)) := by
    intro η hη
    refine ((hlow (η / 2) (half_pos hη)).and_eventually (hcomp.and
      (eventually_ge_atTop (Real.log 2 / (η / 2))))).mono fun s hs ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hs
    rw [div_le_iff₀ (half_pos hη)] at h3
    have h4 := Real.log_le_log h2.1 h2.2.2.2
    rw [Real.log_mul two_ne_zero h2.2.1.ne'] at h4
    linarith
  -- the deficiencies of `F`
  set D : ℂ → ℝ := fun b ↦ d (invValue c b) with hD
  have hdF : ∀ b, ∀ ε > 0, ∀ᶠ R in atTop,
      (D b - ε) * characteristic F ⊤ R ≤ proximity F (b : WithTop ℂ) R := by
    intro b ε hε
    obtain ⟨C', hC'0, hC'⟩ := exists_proximity_invValue_le hf c b
    filter_upwards [hd (invValue c b) (ε / 2) (half_pos hε),
      hTF.eventually_ge_atTop ((C' + (1 + ε / 2) * C) / (ε / 2))] with R h1 h2
    rw [div_le_iff₀ (half_pos hε)] at h2
    have h3 := hC' R
    have h4 := hC R
    have h5 : |D b - ε / 2| ≤ 1 + ε / 2 := by
      rw [abs_le]
      constructor <;> linarith [hd0 (invValue c b), hd1 (invValue c b)]
    have h6 : (D b - ε / 2) * (characteristic F ⊤ R - characteristic f ⊤ R) ≤
        (1 + ε / 2) * C := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul h5 h4 (abs_nonneg _) (by positivity)
    have h7 : (D b - ε) * characteristic F ⊤ R = (D b - ε / 2) * characteristic f ⊤ R +
        (D b - ε / 2) * (characteristic F ⊤ R - characteristic f ⊤ R) -
          characteristic F ⊤ R * (ε / 2) := by ring
    rw [h7]
    linarith
  set B : Set ℂ := {b | D b ≠ 0} with hB
  have hBc : B.Countable := hcount.preimage (invValue_injective c)
  have hsumF : ∀ ε > 0, ∃ A : Finset ℂ, (A : Set ℂ) ⊆ B ∧ 2 - ε ≤ ∑ b ∈ A, D b := by
    intro ε hε
    obtain ⟨A, hA⟩ := hsum ε hε
    set A' := A.filter fun a ↦ d a ≠ 0 with hA'
    have h1 : ∑ a ∈ A', d a = ∑ a ∈ A, d a := Finset.sum_filter_ne_zero A
    have h2 : ∀ a ∈ A', ∃ b, invValue c b = a := by
      intro a ha
      refine exists_invValue_eq fun h3 ↦ (Finset.mem_filter.1 ha).2 ?_
      rw [h3, hc]
    refine ⟨A'.preimage (invValue c) (invValue_injective c).injOn, fun b hb ↦ ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_preimage] at hb
      exact (Finset.mem_filter.1 hb).2
    · rw [← h1] at hA
      refine hA.trans (le_of_eq ?_)
      refine (Finset.sum_preimage (invValue c) A' (invValue_injective c).injOn d
        fun a ha h3 ↦ ?_).symm
      obtain ⟨b, hb⟩ := h2 a ha
      exact absurd ⟨b, hb⟩ h3
  have hdefF : ∀ ε > 0, ∃ A : Finset ℂ, ∀ᶠ R in atTop,
      (2 - ε) * characteristic F ⊤ R ≤ ∑ b ∈ A, proximity F (b : WithTop ℂ) R := by
    intro ε hε
    obtain ⟨A, -, hA⟩ := hsumF (ε / 2) (half_pos hε)
    refine ⟨A, ?_⟩
    have h1 : ∀ᶠ R in atTop, ∀ b ∈ A, (D b - ε / (2 * (A.card + 1))) * characteristic F ⊤ R ≤
        proximity F (b : WithTop ℂ) R :=
      (eventually_all_finset A).2 fun b _ ↦ hdF b _ (by positivity)
    filter_upwards [h1, hTF.eventually_ge_atTop 0] with R h2 h3
    refine le_trans ?_ (Finset.sum_le_sum h2)
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ h3
    have h4 : (A.card : ℝ) * (ε / (2 * (A.card + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  obtain ⟨r, hr⟩ := exists_isExtremalSequence hFm hFo hupF hlowF hdefF
  obtain ⟨n, hn2, hnρ, hk⟩ := hr.exists_nat_two_mul_eq hρ hBc (fun b _ ↦ hd0 _) (fun b _ ↦ hd1 _)
    (fun b _ ↦ hdF b) hsumF
  refine ⟨n, hn2, hnρ, fun a ↦ ?_⟩
  by_cases ha : d a = 0
  · exact ⟨0, by simp [ha]⟩
  · obtain ⟨b, hb⟩ := exists_invValue_eq (c := c) (a := a) fun h1 ↦ ha (by rw [h1, hc])
    obtain ⟨k, hk⟩ := hk b (by simpa [hB, hD, hb] using ha)
    exact ⟨k, by simpa only [hD, hb] using hk⟩

end ValueDistribution
