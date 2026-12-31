/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import MathlibExt.Analysis.SpecialFunctions.VanDerCorputDerivativeTests

/-!
# Van der Corput oscillatory integral lemma

If a smooth real phase `φ` on a bounded interval has `k`-th derivative (`k ≥ 1`) bounded
below in magnitude by `1` (with `φ′` monotone when `k = 1`), the oscillatory integral of
`e^{iλφ}` decays at rate `λ^{-1/k}`, uniformly in the interval, with a constant depending only
on `k`; with an amplitude, integration by parts gives the corresponding weighted bound.

## Main result

* `WantedExt.Analysis.VanDerCorputOscillatoryIntegralWanted.van_der_corput_oscillatory_integral`:
  the bound with constant `5 * 2 ^ (k - 1) - 2`, without and with an amplitude.

## Proof

The proof is by induction on `k`, for phases whose `k`-th derivative is at least `r > 0` in
magnitude. The case `k = 1` is the first-derivative test. If the `(k + 1)`-st derivative is at
least `r` in magnitude, the `k`-th derivative moves at speed at least `r`, so it is smaller than
`δ` in magnitude only within `δ / r` of one point. The integral over that part is at most
`2 * δ / r`, and the induction hypothesis bounds the integral over each of the two remaining
intervals. The choice `δ = r ^ (k / (k + 1))` balances the two contributions and turns a constant
`c` for `k` into the constant `2 * c + 2` for `k + 1`.
-/

public section

namespace WantedExt.Analysis.VanDerCorputOscillatoryIntegralWanted

open MeasureTheory

open Set in
private lemma le_or_le_neg_of_le_abs {a b r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hlow : ∀ x ∈ Icc a b, r ≤ |g x|) :
    (∀ x ∈ Icc a b, r ≤ g x) ∨ (∀ x ∈ Icc a b, g x ≤ -r) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hgx⟩, y, hy, hgy⟩ := hcon
  have hx0 : g x ≤ 0 := by
    rcases le_abs.1 (hlow x hx) with h | h <;> linarith
  have hy0 : 0 ≤ g y := by
    rcases le_abs.1 (hlow y hy) with h | h <;> linarith
  obtain ⟨z, hz, hgz⟩ := isPreconnected_Icc.intermediate_value hx hy hg ⟨hx0, hy0⟩
  have := hlow z hz
  rw [hgz, abs_zero] at this
  linarith

open Set in
private lemma mul_sub_le_sub_of_hasDerivWithinAt {a b r : ℝ} {g g' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (hlow : ∀ x ∈ Icc a b, r ≤ g' x) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → r * (y - x) ≤ g y - g x := by
  have hd : ∀ x ∈ interior (Icc a b), HasDerivAt g (g' x) x := fun x hx =>
    (hg x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.1 hx)
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hg x hx).continuousWithinAt)
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [(hd x hx).deriv]
  exact hlow x (interior_subset hx)

-- If `g` moves at speed at least `r`, it is smaller than `δ` in magnitude only near one point.
open Set in
private lemma norm_integral_le_of_growth {a b r δ B : ℝ} (hab : a ≤ b) (hr : 0 < r) (hδ : 0 < δ)
    (hB0 : 0 ≤ B) {g : ℝ → ℝ} {F : ℝ → ℂ} (hg : ContinuousOn g (Icc a b))
    (hF : ContinuousOn F (Icc a b)) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (hgrow : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → r * (y - x) ≤ g y - g x)
    (hB : ∀ c d, a ≤ c → c ≤ d → d ≤ b → (∀ x ∈ Icc c d, δ ≤ |g x|) →
      ‖∫ x in c..d, F x‖ ≤ B) :
    ‖∫ x in a..b, F x‖ ≤ 2 * B + 2 * (δ / r) := by
  obtain ⟨m, hm, hma, hmb⟩ : ∃ m ∈ Icc a b, (a < m → g m ≤ 0) ∧ (m < b → 0 ≤ g m) := by
    rcases le_total 0 (g a) with ha | ha
    · exact ⟨a, left_mem_Icc.2 hab, fun h => absurd h (lt_irrefl _), fun _ => ha⟩
    rcases le_total (g b) 0 with hb | hb
    · exact ⟨b, right_mem_Icc.2 hab, fun _ => hb, fun h => absurd h (lt_irrefl _)⟩
    obtain ⟨m, hm, hgm⟩ := intermediate_value_Icc hab hg ⟨ha, hb⟩
    exact ⟨m, hm, fun _ => hgm.le, fun _ => hgm.ge⟩
  have hε : 0 < δ / r := div_pos hδ hr
  have hrε : r * (δ / r) = δ := mul_div_cancel₀ δ hr.ne'
  set c := max a (m - δ / r) with hc
  set d := min b (m + δ / r) with hd
  have hac : a ≤ c := le_max_left _ _
  have hcm : c ≤ m := max_le hm.1 (by linarith)
  have hmd : m ≤ d := le_min hm.2 (by linarith)
  have hdb : d ≤ b := min_le_left _ _
  have hleft : ‖∫ x in a..c, F x‖ ≤ B := by
    rcases le_or_gt (m - δ / r) a with h | h
    · rw [hc, max_eq_left h, intervalIntegral.integral_same, norm_zero]
      exact hB0
    refine hB a c le_rfl hac (hcm.trans hm.2) fun x hx => ?_
    have hxc : x ≤ m - δ / r := by
      rw [← max_eq_right h.le]
      exact hx.2
    have h1 := hgrow x ⟨hx.1, (hx.2.trans hcm).trans hm.2⟩ m hm (hx.2.trans hcm)
    have h2 := hma (by linarith)
    have h3 : r * (δ / r) ≤ r * (m - x) := mul_le_mul_of_nonneg_left (by linarith) hr.le
    exact le_abs.2 (Or.inr (by linarith))
  have hright : ‖∫ x in d..b, F x‖ ≤ B := by
    rcases le_or_gt b (m + δ / r) with h | h
    · rw [hd, min_eq_left h, intervalIntegral.integral_same, norm_zero]
      exact hB0
    refine hB d b (hm.1.trans hmd) hdb le_rfl fun x hx => ?_
    have hxd : m + δ / r ≤ x := by
      rw [← min_eq_right h.le]
      exact hx.1
    have h1 := hgrow m hm x ⟨(hm.1.trans hmd).trans hx.1, hx.2⟩ (hmd.trans hx.1)
    have h2 := hmb (by linarith)
    have h3 : r * (δ / r) ≤ r * (x - m) := mul_le_mul_of_nonneg_left (by linarith) hr.le
    exact le_abs.2 (Or.inl (by linarith))
  have hmid : ‖∫ x in c..d, F x‖ ≤ 2 * (δ / r) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => hF1 x).trans ?_
    rw [one_mul, abs_of_nonneg (sub_nonneg.2 (hcm.trans hmd))]
    have h1 : m - δ / r ≤ c := le_max_right _ _
    have h2 : d ≤ m + δ / r := min_le_right _ _
    linarith
  have hint : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable F volume u v :=
    fun u v hu huv hv =>
      (hF.mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a d le_rfl
      (hm.1.trans hmd) hdb) (hint d b (hm.1.trans hmd) hdb le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hint a c le_rfl hac
      (hcm.trans hm.2)) (hint c d hac (hcm.trans hmd) hdb)]
  calc _ ≤ ‖∫ x in a..c, F x‖ + ‖∫ x in c..d, F x‖ + ‖∫ x in d..b, F x‖ := norm_add₃_le
    _ ≤ 2 * B + 2 * (δ / r) := by linarith

-- The first-derivative test for a phase that is only differentiable within the interval.
open Set in
private lemma norm_integral_exp_le_of_hasDerivWithinAt {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {φ φ' : ℝ → ℝ} (hφ : ∀ x ∈ Icc a b, HasDerivWithinAt φ (φ' x) (Icc a b) x)
    (hφ' : ContinuousOn φ' (Icc a b))
    (hmono : MonotoneOn φ' (Icc a b) ∨ AntitoneOn φ' (Icc a b))
    (hlow : ∀ x ∈ Icc a b, r ≤ |φ' x|) :
    ‖∫ x in a..b, Complex.exp (↑(φ x) * Complex.I)‖ ≤ 2 / r := by
  set q : ℝ → ℝ := fun x => φ' (projIcc a b hab x) with hq
  have hqc : Continuous q :=
    hφ'.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x =>
      (projIcc a b hab x).2
  have hqe : ∀ x ∈ Icc a b, q x = φ' x := fun x hx => by simp only [hq, projIcc_of_mem hab hx]
  set Φ : ℝ → ℝ := fun x => φ a + ∫ t in a..x, q t with hΦ
  have hΦd : ∀ x, HasDerivAt Φ (q x) x := fun x =>
    ((hqc.integral_hasStrictDerivAt a x).hasDerivAt).const_add _
  have hΦe : ∀ x ∈ Icc a b, Φ x = φ x := by
    intro x hx
    have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
    have h1 : ∫ t in a..x, q t = φ x - φ a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (fun y hy => ((hφ y (hs hy)).continuousWithinAt).mono hs) (fun y hy => ?_)
        (hqc.intervalIntegrable _ _)
      have hy' : y ∈ Icc a b := hs (Ioo_subset_Icc_self hy)
      rw [hqe y hy']
      exact (hφ y hy').hasDerivAt (Icc_mem_nhds hy.1 (hy.2.trans_le hx.2))
    simp only [hΦ, h1]
    ring
  have hcongr : ∫ x in a..b, Complex.exp (↑(φ x) * Complex.I) =
      ∫ x in a..b, Complex.exp (↑(Φ x) * Complex.I) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [hΦe x hx]
  rw [hcongr]
  refine MathlibExt.Analysis.VanDerCorputDerivativeTests.norm_integral_exp_le_of_deriv_monotone
    hab hr (fun x _ => hΦd x) hqc.continuousOn ?_ fun x hx => ?_
  · refine hmono.imp (fun h x hx y hy hxy => ?_) fun h x hx y hy hxy => ?_
    · rw [hqe x hx, hqe y hy]
      exact h hx hy hxy
    · rw [hqe x hx, hqe y hy]
      exact h hx hy hxy
  · rw [hqe x hx]
    exact hlow x hx

-- The induction on the order `n + 1` of the derivative, for a chain `f 0, f 1, …` of derivatives.
open Set in
private lemma norm_integral_exp_le_of_chain (n : ℕ) : ∀ {a b r : ℝ}, a ≤ b → 0 < r →
    ∀ f : ℕ → ℝ → ℝ,
    (∀ j ≤ n, ∀ x ∈ Icc a b, HasDerivWithinAt (f j) (f (j + 1) x) (Icc a b) x) →
    ContinuousOn (f (n + 1)) (Icc a b) →
    (∀ x ∈ Icc a b, r ≤ |f (n + 1) x|) →
    (n = 0 → MonotoneOn (f 1) (Icc a b) ∨ AntitoneOn (f 1) (Icc a b)) →
    ‖∫ x in a..b, Complex.exp (↑(f 0 x) * Complex.I)‖ ≤
      (5 * (2 : ℝ) ^ n - 2) * r ^ (-1 / ((n : ℝ) + 1)) := by
  induction n with
  | zero =>
    intro a b r hab hr f hf hc hlow hmono
    refine (norm_integral_exp_le_of_hasDerivWithinAt hab hr (hf 0 le_rfl) hc (hmono rfl)
      hlow).trans ?_
    have h1 : r ^ (-1 / (((0 : ℕ) : ℝ) + 1)) = r⁻¹ := by
      rw [Nat.cast_zero, zero_add, div_one, Real.rpow_neg_one]
    rw [h1, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.2 hr.le)
  | succ n ih =>
    intro a b r hab hr f hf hc hlow _
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    set δ : ℝ := r ^ (((n : ℝ) + 1) / ((n : ℝ) + 1 + 1)) with hδdef
    have hδ : 0 < δ := Real.rpow_pos_of_pos hr _
    have hδpow : δ ^ (-1 / ((n : ℝ) + 1)) = r ^ (-1 / ((n : ℝ) + 1 + 1)) := by
      rw [hδdef, ← Real.rpow_mul hr.le]
      congr 1
      field_simp
    have hδr : δ / r = r ^ (-1 / ((n : ℝ) + 1 + 1)) := by
      rw [hδdef, ← Real.rpow_sub_one hr.ne']
      congr 1
      field_simp
      ring
    set B : ℝ := (5 * (2 : ℝ) ^ n - 2) * r ^ (-1 / ((n : ℝ) + 1 + 1)) with hBdef
    have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hB0 : 0 ≤ B := mul_nonneg (by linarith) (Real.rpow_nonneg hr.le _)
    have hgd := hf (n + 1) le_rfl
    have hg : ContinuousOn (f (n + 1)) (Icc a b) := fun x hx => (hgd x hx).continuousWithinAt
    have hF : ContinuousOn (fun x => Complex.exp (↑(f 0 x) * Complex.I)) (Icc a b) := by
      have h0 : ContinuousOn (f 0) (Icc a b) := fun x hx =>
        (hf 0 (Nat.zero_le _) x hx).continuousWithinAt
      exact ((Complex.continuous_ofReal.comp_continuousOn h0).mul continuousOn_const).cexp
    have hF1 : ∀ x, ‖Complex.exp (↑(f 0 x) * Complex.I)‖ ≤ 1 := fun x =>
      (Complex.norm_exp_ofReal_mul_I _).le
    -- the induction hypothesis on a subinterval where `f (n + 1)` is large
    have hB : (MonotoneOn (f (n + 1)) (Icc a b) ∨ AntitoneOn (f (n + 1)) (Icc a b)) →
        ∀ c d, a ≤ c → c ≤ d → d ≤ b → (∀ x ∈ Icc c d, δ ≤ |f (n + 1) x|) →
        ‖∫ x in c..d, Complex.exp (↑(f 0 x) * Complex.I)‖ ≤ B := by
      intro hm c d hac hcd hdb hl
      have hs : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
      rw [hBdef, ← hδpow]
      refine ih hcd hδ f (fun j hj x hx => (hf j (hj.trans n.le_succ) x (hs hx)).mono hs)
        (hg.mono hs) hl fun hn => ?_
      subst hn
      exact hm.imp (fun h => h.mono hs) fun h => h.mono hs
    have hsum : 2 * B + 2 * (δ / r) =
        (5 * (2 : ℝ) ^ (n + 1) - 2) * r ^ (-1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
      rw [hδr, hBdef]
      push_cast
      ring
    rw [← hsum]
    rcases le_or_le_neg_of_le_abs hr hc hlow with hpos | hneg
    · have hgrow := mul_sub_le_sub_of_hasDerivWithinAt hgd hpos
      refine norm_integral_le_of_growth hab hr hδ hB0 hg hF hF1 hgrow (hB (Or.inl ?_))
      intro x hx y hy hxy
      have h1 := hgrow x hx y hy hxy
      have h2 : 0 ≤ r * (y - x) := mul_nonneg hr.le (sub_nonneg.2 hxy)
      linarith
    · have hgrow := mul_sub_le_sub_of_hasDerivWithinAt (r := r) (g := fun x => -f (n + 1) x)
        (g' := fun x => -f (n + 1 + 1) x) (fun x hx => (hgd x hx).fun_neg)
        fun x hx => by linarith [hneg x hx]
      refine norm_integral_le_of_growth hab hr hδ hB0 hg.neg hF hF1 hgrow
        fun c d hac hcd hdb hl => hB (Or.inr ?_) c d hac hcd hdb fun x hx => ?_
      · intro x hx y hy hxy
        have h1 := hgrow x hx y hy hxy
        have h2 : 0 ≤ r * (y - x) := mul_nonneg hr.le (sub_nonneg.2 hxy)
        linarith
      · simpa only [Pi.neg_apply, abs_neg] using hl x hx

-- Integration by parts against the primitive of `F`.
open Set in
private lemma norm_integral_mul_le_of_norm_primitive_le {a b M : ℝ} (hab : a ≤ b)
    {F ψ ψ' : ℝ → ℂ} (hF : ContinuousOn F (Icc a b))
    (hψ : ∀ x ∈ Icc a b, HasDerivWithinAt ψ (ψ' x) (Icc a b) x)
    (hψ' : ContinuousOn ψ' (Icc a b)) (hM : ∀ x ∈ Icc a b, ‖∫ t in a..x, F t‖ ≤ M) :
    ‖∫ x in a..b, F x * ψ x‖ ≤ M * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by
  set G : ℝ → ℂ := fun x => F (projIcc a b hab x) with hG
  have hGc : Continuous G :=
    hF.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x =>
      (projIcc a b hab x).2
  have hGe : ∀ x ∈ Icc a b, G x = F x := fun x hx => by simp only [hG, projIcc_of_mem hab hx]
  set P : ℝ → ℂ := fun x => ∫ t in a..x, G t with hP
  have hPd : ∀ x, HasDerivAt P (G x) x := fun x =>
    (hGc.integral_hasStrictDerivAt a x).hasDerivAt
  have hPM : ∀ x ∈ Icc a b, ‖P x‖ ≤ M := by
    intro x hx
    have h1 : P x = ∫ t in a..x, F t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hx.1] at ht
      exact hGe t ⟨ht.1, ht.2.trans hx.2⟩
    rw [h1]
    exact hM x hx
  have hψ'i : IntervalIntegrable ψ' volume a b := hψ'.intervalIntegrable_of_Icc hab
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := ψ) (v := P) (u' := ψ') (v' := G) (a := a) (b := b)
    (by
      rw [uIcc_of_le hab]
      exact fun x hx => (hψ x hx).continuousWithinAt)
    (fun x _ => (hPd x).continuousAt.continuousWithinAt)
    (by
      rw [min_eq_left hab, max_eq_right hab]
      exact fun x hx => (hψ x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (fun x _ => hPd x) hψ'i (hGc.intervalIntegrable _ _)
  have hPa : P a = 0 := intervalIntegral.integral_same
  have hrw : ∫ x in a..b, F x * ψ x = ψ b * P b - ∫ x in a..b, ψ' x * P x := by
    rw [hPa, mul_zero, sub_zero] at hibp
    rw [← hibp]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [hGe x hx, mul_comm]
  have hle : ‖∫ x in a..b, ψ' x * P x‖ ≤ ∫ x in a..b, ‖ψ' x‖ * M := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun x hx => ?_) (hψ'i.norm.mul_const M)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hPM x (Ioc_subset_Icc_self hx)) (norm_nonneg _)
  rw [intervalIntegral.integral_mul_const] at hle
  have hb : ‖ψ b * P b‖ ≤ ‖ψ b‖ * M := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hPM b (right_mem_Icc.2 hab)) (norm_nonneg _)
  rw [hrw]
  calc _ ≤ ‖ψ b * P b‖ + ‖∫ x in a..b, ψ' x * P x‖ := norm_sub_le _ _
    _ ≤ M * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by linarith

-- The hypotheses are named in the statement for readability; the proof uses each of them.
set_option linter.unusedVariables false in
/-- **Van der Corput oscillatory integral lemma.** Let `k ≥ 1` and let
`φ ∈ C^k([a, b]; ℝ)` with `|φ^{(k)}(x)| ≥ 1` on `[a, b]`, where `φ'` is
monotone (in either direction) when `k = 1`. Then there is a constant
`c > 0` depending only on `k`, namely `c = 5 * 2 ^ (k - 1) - 2`, such
that for every `lam > 0`,
`‖∫ x in a..b, exp (i * lam * φ x)‖ ≤ c * lam ^ (-1 / k)`, and moreover for
every amplitude `ψ ∈ C^1([a, b]; ℂ)` and every `lam > 0`,
`‖∫ x in a..b, exp (i * lam * φ x) * ψ x‖ ≤ c * lam ^ (-1 / k) * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖)`.

All derivatives are interval derivatives on `Set.Icc a b`: `φ^{(k)}` is
`iteratedDerivWithin`, while `φ'` and `ψ'` are `derivWithin`. The constant is
chosen before `a`, `b`, `φ` and `lam`, so it is independent of them. No
integrability hypothesis is needed: the integrands are continuous on `[a, b]`
since `φ` and `ψ` are continuously differentiable there.

Sources: E. M. Stein, _Harmonic Analysis: Real-Variable Methods,
Orthogonality, and Oscillatory Integrals_, Princeton University Press (1993),
Ch. VIII, §1.2, Proposition 2 and Corollary, pp. 332–334
(https://doi.org/10.1515/9781400883929). -/
theorem van_der_corput_oscillatory_integral
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ c = 5 * (2 : ℝ) ^ (k - 1) - 2 ∧
      ∀ (a b : ℝ) (hab : a < b) (φ : ℝ → ℝ)
      (hφ : ContDiffOn ℝ k φ (Set.Icc a b))
      (hφk : ∀ x ∈ Set.Icc a b, 1 ≤ |iteratedDerivWithin k φ (Set.Icc a b) x|)
      (hmono : k = 1 → MonotoneOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b) ∨
        AntitoneOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b)),
      (∀ lam : ℝ, 0 < lam →
        ‖∫ x in a..b, Complex.exp (↑(lam * φ x) * Complex.I)‖ ≤
          c * lam ^ (-1 / (k : ℝ))) ∧
      (∀ (ψ : ℝ → ℂ), ContDiffOn ℝ 1 ψ (Set.Icc a b) → ∀ lam : ℝ, 0 < lam →
        ‖∫ x in a..b, Complex.exp (↑(lam * φ x) * Complex.I) * ψ x‖ ≤
          c * lam ^ (-1 / (k : ℝ)) *
            (‖ψ b‖ + ∫ x in a..b, ‖derivWithin ψ (Set.Icc a b) x‖)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  refine ⟨5 * (2 : ℝ) ^ (n + 1 - 1) - 2, ?_, rfl, ?_⟩
  · rw [Nat.add_sub_cancel]
    linarith
  intro a b hab φ hφ hφk hmono
  rw [Nat.add_sub_cancel]
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hφc : ContinuousOn φ (Set.Icc a b) := hφ.continuousOn
  -- the bound without amplitude on every initial subinterval
  have key : ∀ lam : ℝ, 0 < lam → ∀ x ∈ Set.Icc a b,
      ‖∫ t in a..x, Complex.exp (↑(lam * φ t) * Complex.I)‖ ≤
        (5 * (2 : ℝ) ^ n - 2) * lam ^ (-1 / ((n + 1 : ℕ) : ℝ)) := by
    intro lam hlam x hx
    have hs : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hx.2
    have h := norm_integral_exp_le_of_chain n hx.1 hlam
      (fun j y => lam * iteratedDerivWithin j φ (Set.Icc a b) y)
      (fun j hj y hy => by
        have hd := (hφ.differentiableOn_iteratedDerivWithin (m := j)
          (by exact_mod_cast Nat.lt_succ_of_le hj) hu y (hs hy)).hasDerivWithinAt
        rw [← iteratedDerivWithin_succ] at hd
        exact (hd.const_mul lam).mono hs)
      (((hφ.continuousOn_iteratedDerivWithin le_rfl hu).const_smul lam).mono hs)
      (fun y hy => by
        rw [abs_mul, abs_of_pos hlam]
        exact le_mul_of_one_le_right hlam.le (hφk y (hs hy)))
      (fun hn => by
        simp only [iteratedDerivWithin_one]
        exact (hmono (by omega)).imp
          (fun h y hy z hz hyz => mul_le_mul_of_nonneg_left (h (hs hy) (hs hz) hyz) hlam.le)
          fun h y hy z hz hyz => mul_le_mul_of_nonneg_left (h (hs hy) (hs hz) hyz) hlam.le)
    simpa only [iteratedDerivWithin_zero, Nat.cast_add, Nat.cast_one] using h
  refine ⟨fun lam hlam => key lam hlam b (Set.right_mem_Icc.2 hab.le), fun ψ hψ lam hlam => ?_⟩
  refine norm_integral_mul_le_of_norm_primitive_le hab.le ?_
    (fun x hx => (hψ.differentiableOn one_ne_zero x hx).hasDerivWithinAt)
    (hψ.continuousOn_derivWithin hu le_rfl) (key lam hlam)
  exact ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hφc)).mul
    continuousOn_const).cexp

end WantedExt.Analysis.VanDerCorputOscillatoryIntegralWanted
