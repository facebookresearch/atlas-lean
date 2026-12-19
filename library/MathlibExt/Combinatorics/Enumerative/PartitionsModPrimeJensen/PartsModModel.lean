/-
Copyright (c) 2026 Sky (GitHub: ChironTheCentaur). All rights reserved.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
Authors: Sky (GitHub: ChironTheCentaur)

Ported from `PartitionsJensen/PartsModModel.lean`
(ChironTheCentaur/rh-lab-partitions-jensen, commit 57beb8dbff7b84e125931fe2e53080f325f4f108).
-/

module

public import MathlibExt.Combinatorics.Enumerative.ColoredPartitionsJensen.BesselMain
public import MathlibExt.Combinatorics.Enumerative.ColoredPartitionsJensen.MajorArc
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# the main-term model for partitions into parts `≡ a (mod p)`

The argument here does not use an η transformation; instead the circle-method main term is a finite
sum
`M(x) = ∑_{j ≤ J} q_j x^{s₀ − j − 1} bT(s₀ − j, A x)` (`s₀ = 1/2 − a/p`, `A = π²/(6p)`), with `s₀ −
j`
in general neither an integer nor a half-integer. This file shows that `log M ∈ S_{1/2}` and is
concave
like `2√(A x)`, for ANY real `s₀`, `A > 0`, `q₀ > 0` and real `q_j`. No asymptotics of `bT` are
needed:

* `hasDerivAt_bT`: `∂_w bT s w = bT (s+1) w`;
* base: for `a ≥ 0` and sufficiently large positive `z` (so `1 − bM a 1 z ≠ 0` and `bT > 0`),
  `bT(a+3/2, z²/4) / bT(a+5/2, z²/4) = (z/2) / (1 − bM a 1 z)` (from `besselInt_eq_bT` and
  `d/dz besselInt = besselInt · (1 − bM a 1)`), with `bM a 1 ∈ S_{−1}`;
* `bT_rec` gives `R_s(z) = s + (z²/4) / R_{s+1}(z)` for sufficiently large positive `z` (where
  the denominators are nonzero), and `R_s(z) = (z/2)(1 + E_s(z))` for `z ≠ 0` with `E_s ∈ S_{−1}`
  for every real `s`, by downward induction.
-/

@[expose] public section

open Filter Topology Asymptotics Set MeasureTheory
open scoped Nat

namespace MetaMathlibExt.PartitionsModPrimeJensen

open MetaMathlibExt.ColoredPartitionsJensen

/-! ### `∂_w bT s w = bT (s+1) w` -/

/-- The termwise derivative of `bTt s · k`. -/
noncomputable def bTd (s : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  (k : ℝ) * y ^ (k - 1) / k ! * (Real.Gamma (s + k))⁻¹

theorem hasDerivAt_bTt (s : ℝ) (k : ℕ) (y : ℝ) : HasDerivAt (fun y => bTt s y k) (bTd s k y) y := by
  have := ((hasDerivAt_pow k y).div_const (k ! : ℝ)).mul_const (Real.Gamma (s + k))⁻¹
  simpa [bTt, bTd] using this

theorem bTd_succ (s : ℝ) (k : ℕ) (y : ℝ) : bTd s (k + 1) y = bTt (s + 1) y k := by
  simp only [bTd, bTt, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, show s + ((k : ℝ) + 1) = s + 1 + k by ring]
  have : (k ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp

theorem norm_bTd_le (s : ℝ) (k : ℕ) {R y : ℝ} (hy : |y| ≤ R) :
    ‖bTd s k y‖ ≤ (k : ℝ) * R ^ (k - 1) / k ! * |(Real.Gamma (s + k))⁻¹| := by
  simp only [bTd, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  gcongr

theorem summable_bTd_majorant (s R : ℝ) (hR : 0 ≤ R) :
    Summable fun k : ℕ => (k : ℝ) * R ^ (k - 1) / k ! * |(Real.Gamma (s + k))⁻¹| := by
  have hsh : Summable fun k : ℕ => |bTt (s + 1) R k| := (summable_bTt (s + 1) R).abs
  rw [← summable_nat_add_iff 1]
  refine hsh.congr fun k => ?_
  rw [← bTd_succ, bTd, abs_mul, abs_div, abs_mul, abs_pow, abs_of_nonneg hR, Nat.abs_cast,
    Nat.abs_cast]

/-! ### `∂_w bT s w = bT (s+1) w` -/

theorem hasDerivAt_bT (s w : ℝ) : HasDerivAt (fun w => bT s w) (bT (s + 1) w) w := by
  have hR : 0 < |w| + 1 := by positivity
  have hwR : w ∈ Metric.ball (0 : ℝ) (|w| + 1) := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
  have hmain := hasDerivAt_tsum_of_isPreconnected (g := fun k y => bTt s y k) (g' := bTd s)
    (summable_bTd_majorant s (|w| + 1) hR.le)
    Metric.isOpen_ball (convex_ball (0 : ℝ) (|w| + 1)).isPreconnected
    (fun k y _ => hasDerivAt_bTt s k y)
    (fun k y hy => norm_bTd_le s k (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy; exact hy.le))
    (Metric.mem_ball_self hR) (summable_bTt s 0) hwR
  have hsh : Summable fun k : ℕ => bTd s (k + 1) w :=
    (summable_bTt (s + 1) w).congr fun k => (bTd_succ s k w).symm
  have h0 : bTd s 0 w = 0 := by simp [bTd]
  have hid : ∑' k, bTd s k w = ∑' k, bTt (s + 1) w k := by
    rw [tsum_eq_zero_add' (f := fun k => bTd s k w) hsh]
    simp only [h0, zero_add]
    exact tsum_congr (bTd_succ s · w)
  unfold bT
  rw [← hid]
  exact hmain

/-! ### Small helpers on `InS` -/

end MetaMathlibExt.PartitionsModPrimeJensen

namespace MetaMathlibExt.ColoredPartitionsJensen

private theorem inS_const (c : ℝ) {β : ℝ} (hβ : 0 ≤ β) (d : ℕ) : InS β d (fun _ => c) :=
  (((inS_rpow_self 0 d).const_mul c).mono hβ).congr (a := 0) fun x _ => by
    simp only [Real.rpow_zero, mul_one]

private theorem inS_zero (β : ℝ) (d : ℕ) : InS β d (fun _ => (0 : ℝ)) :=
  ((inS_rpow_self β d).const_mul 0).congr (a := 0) fun x _ => by simp only [zero_mul]

theorem inS_log {ε : ℝ} (hε : 0 < ε) (d : ℕ) : InS ε d Real.log := by
  have hderiv : InS (ε - 1) d (deriv Real.log) :=
    (inS_rpow (by linarith : (-1 : ℝ) ≤ ε - 1) d).congr (a := 0) fun x _ => by
      simp only [Real.rpow_neg_one, Real.deriv_log]
  have h := InS.of_deriv (β := ε) (d := d) (f := Real.log) (a := 1) (C₀ := ε⁻¹)
    (fun x hx => (Real.hasDerivAt_log
      (lt_trans zero_lt_one hx).ne').differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.le
      rw [abs_of_nonneg hlog_nn]
      have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 ε)
      rw [Real.log_rpow hx0] at h1
      have h2 : ε * Real.log x ≤ x ^ ε := by linarith
      rw [inv_mul_eq_div, le_div_iff₀' hε]
      exact h2)
    hderiv
  exact h.of_le (Nat.le_succ d)

private theorem InS.congr_eventually {β : ℝ} {d : ℕ} {f g : ℝ → ℝ} (h : InS β d f)
    (hfg : ∀ᶠ x in atTop, f x = g x) : InS β d g := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 hfg
  exact h.congr (a := b) fun x hx => hb x (le_of_lt hx)

theorem InS.eventually_abs_le {η : ℝ} (hη : 0 < η) {d : ℕ} {h : ℝ → ℝ} (hh : InS (-η) d h)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in atTop, |h x| ≤ ε := by
  obtain ⟨x₀, C, -, -, -, -, hb⟩ := hh.exists_ge 0
  have ht := (tendsto_rpow_neg_atTop hη).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hε), eventually_gt_atTop x₀] with x hx hx0
  have := hb 0 (Nat.zero_le _) x hx0
  simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at this
  exact this.trans hx

theorem InS.inv_one_add {η : ℝ} (hη : 0 < η) {d : ℕ} {h : ℝ → ℝ} (hh : InS (-η) d h) :
    InS 0 d (fun x => (1 + h x)⁻¹) := by
  have h1 : InS 0 d (fun x => 1 + h x) := (inS_const 1 le_rfl d).add (hh.mono (by linarith))
  refine InS.inv h1 (c := 1 / 2) (by norm_num) ?_
  filter_upwards [hh.eventually_abs_le hη (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
  linarith [neg_abs_le (h x)]

theorem InS.log_one_add {η : ℝ} (hη : 0 < η) {d : ℕ} {h : ℝ → ℝ} (hh : InS (-η) d h) :
    InS (-η) d (fun x => Real.log (1 + h x)) := by
  have habs_log : ∀ u : ℝ, |u| ≤ 1 / 2 → |Real.log (1 + u)| ≤ 2 * |u| := fun u hu => by
    have h1 : 1 / 2 ≤ 1 + u := by linarith [neg_abs_le u]
    have hpos : 0 < 1 + u := by linarith
    rw [abs_le]
    constructor
    · have hle := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
      rw [Real.log_inv] at hle
      have heq : -((1 + u)⁻¹ - 1) = u / (1 + u) := by field_simp; ring
      have hlow : -2 * |u| ≤ u / (1 + u) := by
        rw [le_div_iff₀ hpos]
        nlinarith [le_abs_self u, neg_abs_le u, abs_nonneg u]
      linarith
    · have hle := Real.log_le_sub_one_of_pos hpos
      linarith [le_abs_self u, abs_nonneg u]
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.1
    (hh.eventually_abs_le hη (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨x₀, C, hx₀_ge, hx₀_pos, hC, hs, hb⟩ := hh.exists_ge x₁
  cases d with
  | zero =>
    refine InS.intro (C := 2 * C) hx₀_pos ?_ fun k hk x hx => ?_
    · have hcont : ContinuousOn (fun x => 1 + h x) (Ioi x₀) :=
        continuousOn_const.add hs.continuousOn
      exact contDiffOn_zero.2 (hcont.log fun x hx => by
        have := hx₁ x (hx₀_ge.trans hx.le); linarith [neg_abs_le (h x)])
    · obtain rfl : k = 0 := by omega
      simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero]
      have hx' := hx₁ x (hx₀_ge.trans hx.le)
      have hb0 := hb 0 le_rfl x hx
      simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at hb0
      exact (habs_log (h x) hx').trans (by nlinarith)
  | succ d =>
    have hs1 : ContDiffOn ℝ 1 h (Ioi x₀) :=
      hs.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le d))
    have hdiff_h : DifferentiableOn ℝ h (Ioi x₀) := hs1.differentiableOn one_ne_zero
    have hder : ∀ x ∈ Ioi x₀,
        HasDerivAt (fun x => Real.log (1 + h x)) (deriv h x * (1 + h x)⁻¹) x := by
      intro x hx
      have hdh : HasDerivAt h (deriv h x) x :=
        (hdiff_h.differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
      have hpos : 1 + h x ≠ 0 := by
        have := hx₁ x (hx₀_ge.trans hx.le); linarith [neg_abs_le (h x)]
      simpa [div_eq_mul_inv] using ((hasDerivAt_const x (1 : ℝ)).add hdh).log hpos
    have hf' : InS (-η - 1) d (deriv fun x => Real.log (1 + h x)) := by
      have hm := (hh.deriv_mem).mul ((hh.of_le (Nat.le_succ d)).inv_one_add hη)
      refine (hm.of_eq (by ring)).congr (a := x₀) fun x hx => (hder x hx).deriv.symm
    refine InS.of_deriv (a := x₀) (C₀ := 2 * C)
      (fun x hx => (hder x hx).differentiableAt.differentiableWithinAt) (fun x hx => ?_) hf'
    have hx' := hx₁ x (hx₀_ge.trans hx.le)
    have hb0 := hb 0 (Nat.zero_le _) x hx
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at hb0
    exact (habs_log (h x) hx').trans (by nlinarith)

theorem InS.sum_range {β : ℝ} {d : ℕ} {f : ℕ → ℝ → ℝ} (hf : ∀ j, InS β d (f j)) (J : ℕ) :
    InS β d (fun x => ∑ j ∈ Finset.range J, f j x) := by
  induction J with
  | zero => simpa using inS_zero β d
  | succ J ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (hf J)

end MetaMathlibExt.ColoredPartitionsJensen

namespace MetaMathlibExt.PartitionsModPrimeJensen

open MetaMathlibExt.ColoredPartitionsJensen

/-! ### The base ratio, from `besselInt` -/

/-- For `a ≥ 0`, `d/dz besselInt a z = besselInt a z · (1 − bM a 1 z)`. -/
theorem hasDerivAt_besselInt {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    HasDerivAt (besselInt a) (besselInt a z * (1 - bM a 1 z)) z := by
  have hfun : besselInt a = fun z => Real.exp z * bN a 0 z := funext (besselInt_eq ha)
  have h := (Real.hasDerivAt_exp z).mul (hasDerivAt_bN ha 0 z)
  rw [hfun]
  convert h using 1
  have := (bN_zero_pos ha z).ne'
  simp only [bM, zero_add]
  field_simp
  ring

/-- For `a ≥ 0`, `(z/2) · bT(a+5/2, z²/4) = bT(a+3/2, z²/4) · (1 − bM a 1 z)`. -/
theorem bT_base_identity {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    z / 2 * bT (a + 3 / 2 + 1) (z ^ 2 / 4) = bT (a + 3 / 2) (z ^ 2 / 4) * (1 - bM a 1 z) := by
  set K := bMom a 0 * Real.Gamma (a + 3 / 2) with hK
  have hK0 : 0 < K := mul_pos (bMom_zero_pos ha) (Real.Gamma_pos_of_pos (by linarith))
  have hfun : besselInt a = fun z => K * bT (a + 3 / 2) (z ^ 2 / 4) := funext (besselInt_eq_bT ha)
  have h1 := hasDerivAt_besselInt ha z
  have hc : HasDerivAt (fun z : ℝ => z ^ 2 / 4) (2 * z / 4) z := by
    have := (hasDerivAt_pow 2 z).div_const 4
    simpa using this
  have h3 : HasDerivAt (fun z => bT (a + 3 / 2) (z ^ 2 / 4))
      (bT (a + 3 / 2 + 1) (z ^ 2 / 4) * (2 * z / 4)) z :=
    HasDerivAt.comp (h₂ := fun w => bT (a + 3 / 2) w) (h := fun z : ℝ => z ^ 2 / 4) z
      (hasDerivAt_bT (a + 3 / 2) (z ^ 2 / 4)) hc
  have h2 : HasDerivAt (fun z => K * bT (a + 3 / 2) (z ^ 2 / 4))
      (K * (bT (a + 3 / 2 + 1) (z ^ 2 / 4) * (2 * z / 4))) z := h3.const_mul K
  rw [hfun] at h1
  have := h1.unique h2
  apply mul_left_cancel₀ hK0.ne'
  linear_combination -this

/-! ### The ratio `R_s = bT s / bT (s+1)`, every real `s` -/

/-- `R_s(z) = bT(s, z²/4) / bT(s+1, z²/4)`. -/
noncomputable def rT (s z : ℝ) : ℝ := bT s (z ^ 2 / 4) / bT (s + 1) (z ^ 2 / 4)

/-- `E_s(z) = 2 R_s(z)/z − 1`, so `R_s(z) = (z/2)(1 + E_s(z))` for all `z ≠ 0` (see `rT_eq`). -/
noncomputable def eT (s z : ℝ) : ℝ := 2 * rT s z / z - 1

theorem rT_eq {s z : ℝ} (hz : z ≠ 0) : rT s z = z / 2 * (1 + eT s z) := by
  simp only [eT]; field_simp; ring

/-- The induction statement: both `bT s` and `bT (s+1)` positive far out, and `E_s ∈ S_{−1}`. -/
def RatioGood (s : ℝ) : Prop :=
  (∀ᶠ z in atTop, 0 < bT s (z ^ 2 / 4) ∧ 0 < bT (s + 1) (z ^ 2 / 4)) ∧ ∀ d, InS (-1) d (eT s)

theorem ratioGood_base {a : ℝ} (ha : 0 ≤ a) : RatioGood (a + 3 / 2) := by
  have hM : ∀ d, InS (-1) d (bM a 1) := fun d => (inS_bM ha d 1).of_eq (by norm_num)
  have hsmall : ∀ᶠ z in atTop, |bM a 1 z| ≤ 1 / 2 :=
    (hM 0).eventually_abs_le one_pos (by norm_num)
  have hK0 : 0 < bMom a 0 * Real.Gamma (a + 3 / 2) :=
    mul_pos (bMom_zero_pos ha) (Real.Gamma_pos_of_pos (by linarith))
  have hT0 : ∀ z, 0 < bT (a + 3 / 2) (z ^ 2 / 4) := fun z => by
    have := besselInt_pos ha z
    rw [besselInt_eq_bT ha] at this
    exact (mul_pos_iff_of_pos_left hK0).1 this
  have hT1 : ∀ᶠ z in atTop, 0 < bT (a + 3 / 2 + 1) (z ^ 2 / 4) := by
    filter_upwards [hsmall, eventually_gt_atTop 0] with z hz hz0
    have hid := bT_base_identity ha z
    have h1 : 0 < bT (a + 3 / 2) (z ^ 2 / 4) * (1 - bM a 1 z) :=
      mul_pos (hT0 z) (by linarith [le_abs_self (bM a 1 z)])
    rw [← hid] at h1
    exact (mul_pos_iff_of_pos_left (by linarith)).1 h1
  refine ⟨?_, fun d => ?_⟩
  · filter_upwards [hT1] with z hz using ⟨hT0 z, hz⟩
  · have hinv := ((hM d).const_mul (-1)).inv_one_add one_pos
    refine ((hM d).mul hinv).of_eq (by norm_num) |>.congr_eventually ?_
    filter_upwards [hT1, hsmall, eventually_gt_atTop 0] with z hz1 hzs hz0
    have hid := bT_base_identity ha z
    have hne : 1 - bM a 1 z ≠ 0 := by linarith [le_abs_self (bM a 1 z)]
    have hne' : 1 + -1 * bM a 1 z ≠ 0 := by linarith [le_abs_self (bM a 1 z)]
    have hT1ne := hz1.ne'
    have h0 : bT (a + 3 / 2) (z ^ 2 / 4)
      = z / 2 * bT (a + 3 / 2 + 1) (z ^ 2 / 4) / (1 - bM a 1 z) := by
      rw [hid]; field_simp
    simp only [eT, rT]
    rw [h0, show 1 + -1 * bM a 1 z = 1 - bM a 1 z by ring]
    clear hid h0 hT1
    generalize bT (a + 3 / 2 + 1) (z ^ 2 / 4) = T at hT1ne ⊢
    generalize bM a 1 z = m at hne ⊢
    field_simp
    ring

theorem ratioGood_step {s : ℝ} (h : RatioGood (s + 1)) : RatioGood s := by
  obtain ⟨hpos, hE⟩ := h
  have hsmall : ∀ᶠ z in atTop, |eT (s + 1) z| ≤ 1 / 2 :=
    (hE 0).eventually_abs_le one_pos (by norm_num)
  have hrec : ∀ z, bT s (z ^ 2 / 4)
    = s * bT (s + 1) (z ^ 2 / 4) + z ^ 2 / 4 * bT (s + 1 + 1) (z ^ 2 / 4) :=
    fun z => by rw [show s + 1 + 1 = s + 2 by ring]; exact bT_rec s _
  -- `1 + E_{s+1} = 2 T₁ / (z T₂)`
  have hone : ∀ z, z ≠ 0 → bT (s + 1 + 1) (z ^ 2 / 4) ≠ 0 →
      1 + eT (s + 1) z = 2 * bT (s + 1) (z ^ 2 / 4) / (z * bT (s + 1 + 1) (z ^ 2 / 4)) := by
    intro z hz hT; simp only [eT, rT]; field_simp; ring
  refine ⟨?_, fun d => ?_⟩
  · filter_upwards [hpos, hsmall, eventually_gt_atTop (3 * |s|)] with z ⟨h1, h2⟩ hzs hz
    refine ⟨?_, h1⟩
    have hz0 : 0 < z := lt_of_le_of_lt (by positivity) hz
    have ho := hone z hz0.ne' h2.ne'
    have hle : 2 * bT (s + 1) (z ^ 2 / 4) / (z * bT (s + 1 + 1) (z ^ 2 / 4)) ≤ 3 / 2 := by
      rw [← ho]; linarith [le_abs_self (eT (s + 1) z)]
    rw [div_le_iff₀ (mul_pos hz0 h2)] at hle
    rw [hrec z]
    nlinarith [neg_abs_le s, le_abs_self s, mul_pos hz0 h1]
  · have hinv := (hE d).inv_one_add one_pos
    have hA : InS (-1) d (fun z => 2 * s * z ^ (-1 : ℝ)) := (inS_rpow_self (-1) d).const_mul (2 * s)
    have hB : InS (-1) d (fun z => -1 * (eT (s + 1) z * (1 + eT (s + 1) z)⁻¹)) :=
      (((hE d).mul hinv).const_mul (-1)).of_eq (by norm_num)
    refine (hA.add hB).congr_eventually ?_
    filter_upwards [hpos, eventually_gt_atTop 0] with z ⟨h1, h2⟩ hz0
    have ho := hone z hz0.ne' h2.ne'
    rw [ho, Real.rpow_neg_one]
    simp only [eT, rT]
    rw [hrec z]
    field_simp
    ring

theorem ratioGood_of_nat (k : ℕ) : ∀ s : ℝ, 3 / 2 ≤ s + k → RatioGood s := by
  induction k with
  | zero =>
    intro s hs
    have := ratioGood_base (a := s - 3 / 2) (by simp at hs; linarith)
    rwa [show s - 3 / 2 + 3 / 2 = s by ring] at this
  | succ k ih =>
    intro s hs
    exact ratioGood_step (ih (s + 1) (by push_cast at hs; linarith))

/-- **Every real `s`:** both `bT(s, z²/4)` and `bT(s+1, z²/4)` are positive for sufficiently large
`z`, and `E_s ∈ S_{−1}` (hence `R_s(z) = (z/2)(1 + E_s(z))` for all `z ≠ 0`). -/
theorem ratioGood (s : ℝ) : RatioGood s :=
  ratioGood_of_nat ⌈3 / 2 - s⌉₊ s (by linarith [Nat.le_ceil (3 / 2 - s)])

/-! ### In the variable `x ≥ 0` with `A ≥ 0` (and `A > 0` below), `z = 2√A √x` (`z²/4 = A x`) -/

private theorem sq_kappa_sqrt {A x : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) :
    (2 * Real.sqrt A * Real.sqrt x) ^ 2 / 4 = A * x := by
  rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hx]; ring

private theorem tendsto_kappa_sqrt {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x => 2 * Real.sqrt A * Real.sqrt x) atTop atTop :=
  Real.tendsto_sqrt_atTop.const_mul_atTop (by positivity)

theorem eventually_bT_pos {A : ℝ} (hA : 0 < A) (s : ℝ) :
    ∀ᶠ x in atTop, 0 < bT s (A * x) ∧ 0 < bT (s + 1) (A * x) := by
  filter_upwards [(tendsto_kappa_sqrt hA).eventually (ratioGood s).1, eventually_ge_atTop 0]
    with x hx hx0
  rwa [sq_kappa_sqrt hA.le hx0] at hx

theorem inS_eT_comp {A : ℝ} (hA : 0 < A) (s : ℝ) (d : ℕ) :
    InS (-(1 / 2)) d (fun x => eT s (2 * Real.sqrt A * Real.sqrt x)) :=
  (((ratioGood s).2 d).comp_sqrt (κ := 2 * Real.sqrt A) (by positivity)).of_eq (by norm_num)

/-- `bT(s, A x) = √A √x (1 + E_s(2√A √x)) · bT(s+1, A x)` for `A > 0` and `x > 0`, when
`bT(s+1, A x) ≠ 0`.

Source: derived here. -/
theorem bT_eq_ratio {A x : ℝ} (hA : 0 < A) (hx : 0 < x) (s : ℝ) (hT : bT (s + 1) (A * x) ≠ 0) :
    bT s (A * x) = Real.sqrt A * Real.sqrt x * (1 + eT s (2 * Real.sqrt A * Real.sqrt x)) *
      bT (s + 1) (A * x) := by
  have hz : 2 * Real.sqrt A * Real.sqrt x ≠ 0 := by positivity
  have h := rT_eq (s := s) hz
  simp only [rT, sq_kappa_sqrt hA.le hx.le] at h
  rw [div_eq_iff hT] at h
  rw [h]; ring

/-- There exist `a ≥ 0`, `c, c' : ℝ`, and `R` in `S_{−1/2}` to all orders `d` such that eventually
as `x → ∞`, `log bT(s, A x) = besselModel a (2√A) x + c log x + c' + R x`. -/
def LogModel (A s : ℝ) : Prop :=
  ∃ a c c' : ℝ, ∃ R : ℝ → ℝ, 0 ≤ a ∧ (∀ d, InS (-(1 / 2)) d R) ∧
    ∀ᶠ x in atTop, Real.log (bT s (A * x)) =
      besselModel a (2 * Real.sqrt A) x + c * Real.log x + c' + R x

theorem logModel_base {A a : ℝ} (hA : 0 < A) (ha : 0 ≤ a) : LogModel A (a + 3 / 2) := by
  set K := bMom a 0 * Real.Gamma (a + 3 / 2) with hK
  have hK0 : 0 < K := mul_pos (bMom_zero_pos ha) (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨a, 0, -Real.log K, fun _ => 0, ha, fun d => inS_zero _ d, ?_⟩
  filter_upwards [eventually_ge_atTop 0] with x hx
  have h := besselInt_eq_bT ha (2 * Real.sqrt A * Real.sqrt x)
  rw [sq_kappa_sqrt hA.le hx] at h
  have hT : 0 < bT (a + 3 / 2) (A * x) := by
    have := besselInt_pos ha (2 * Real.sqrt A * Real.sqrt x)
    rw [h] at this
    exact (mul_pos_iff_of_pos_left hK0).1 this
  simp only [besselModel]
  rw [h, Real.log_mul hK0.ne' hT.ne']
  ring

theorem logModel_step {A s : ℝ} (hA : 0 < A) (h : LogModel A (s + 1)) : LogModel A s := by
  obtain ⟨a, c, c', R, ha, hR, hev⟩ := h
  refine ⟨a, c + 1 / 2, c' + Real.log (Real.sqrt A),
    fun x => R x + Real.log (1 + eT s (2 * Real.sqrt A * Real.sqrt x)), ha,
    fun d => (hR d).add ((inS_eT_comp hA s d).log_one_add (by norm_num)), ?_⟩
  have hsmall : ∀ᶠ x in atTop, |eT s (2 * Real.sqrt A * Real.sqrt x)| ≤ 1 / 2 :=
    (inS_eT_comp hA s 0).eventually_abs_le (by norm_num) (by norm_num)
  filter_upwards [hev, eventually_bT_pos hA s, hsmall, eventually_gt_atTop 0] with x hx hpos hs hx0
  have h1 : 0 < 1 + eT s (2 * Real.sqrt A * Real.sqrt x) := by
    linarith [neg_abs_le (eT s (2 * Real.sqrt A * Real.sqrt x))]
  rw [bT_eq_ratio hA hx0 s hpos.2.ne', Real.log_mul (by positivity) hpos.2.ne',
    Real.log_mul (by positivity) h1.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_sqrt hx0.le, hx]
  ring

theorem logModel_of_nat {A : ℝ} (hA : 0 < A) (k : ℕ) : ∀ s : ℝ, 3 / 2 ≤ s + k → LogModel A s := by
  induction k with
  | zero =>
    intro s hs
    have := logModel_base hA (a := s - 3 / 2) (by simp at hs; linarith)
    rwa [show s - 3 / 2 + 3 / 2 = s by ring] at this
  | succ k ih =>
    intro s hs
    exact logModel_step hA (ih (s + 1) (by push_cast at hs; linarith))

/-- **Every real `s` (for `A > 0`):** there exist `a ≥ 0`, `c, c' : ℝ`, and `R ∈ S_{−1/2}` (to all
orders) such that eventually as `x → ∞`,
`log bT(s, A x) = besselModel a (2√A) x + c log x + c' + R x`. -/
theorem logModel {A : ℝ} (hA : 0 < A) (s : ℝ) : LogModel A s :=
  logModel_of_nat hA ⌈3 / 2 - s⌉₊ s (by linarith [Nat.le_ceil (3 / 2 - s)])

/-! ### The multi-term main term -/

/-- The parts-mod-`p` main term `M(x) = ∑_{j ≤ J} q_j x^{s₀ − j − 1} bT(s₀ − j, A x)`. -/
noncomputable def partsMain (A s₀ : ℝ) (q : ℕ → ℝ) (J : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), q j * x ^ (s₀ - j - 1) * bT (s₀ - j) (A * x)

/-- The relative size of term `j`: `Q_j(x) = x^{−j} bT(s₀ − j, A x) / bT(s₀, A x)`. -/
noncomputable def qRatio (A s₀ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  x ^ (-(j : ℝ)) * (bT (s₀ - j) (A * x) / bT s₀ (A * x))

theorem eventually_bT_shift_pos {A : ℝ} (hA : 0 < A) (s₀ : ℝ) (j : ℕ) :
    ∀ᶠ x in atTop, 0 < bT (s₀ - j) (A * x) := by
  filter_upwards [eventually_bT_pos hA (s₀ - j)] with x hx using hx.1

/-- For `A > 0`, any real `s₀`, and all `j, d : ℕ`, `qRatio A s₀ j ∈ S_{−j/2}` to order `d`. -/
theorem inS_qRatio {A : ℝ} (hA : 0
  < A) (s₀ : ℝ) : ∀ (j d : ℕ), InS (-((j : ℝ) / 2)) d (qRatio A s₀ j)
  | 0, d => by
    refine (inS_const 1 (by simp) d).congr_eventually ?_
    filter_upwards [eventually_bT_shift_pos hA s₀ 0] with x hx
    simp only [Nat.cast_zero, sub_zero] at hx
    simp only [qRatio, Nat.cast_zero, neg_zero, Real.rpow_zero, sub_zero, one_mul]
    rw [div_self hx.ne']
  | j + 1, d => by
    have hQ := inS_qRatio hA s₀ j d
    have hP : InS (-(1 / 2)) d (fun x => Real.sqrt A * x ^ (-(1 / 2) : ℝ)) :=
      (inS_rpow_self (-(1 / 2)) d).const_mul _
    have hO : InS 0 d (fun x => 1 + eT (s₀ - ((j + 1 : ℕ) : ℝ)) (2 * Real.sqrt A * Real.sqrt x)) :=
      (inS_const 1 le_rfl d).add ((inS_eT_comp hA _ d).mono (by norm_num))
    refine ((hQ.mul (hP.mul hO)).of_eq (by push_cast; ring)).congr_eventually ?_
    filter_upwards [eventually_bT_shift_pos hA s₀ j, eventually_gt_atTop 0] with x hT hx
    have hshift : s₀ - ((j + 1 : ℕ) : ℝ) + 1 = s₀ - j := by push_cast; ring
    have h := bT_eq_ratio hA hx (s₀ - ((j + 1 : ℕ) : ℝ)) (by rw [hshift]; exact hT.ne')
    rw [hshift] at h
    simp only [qRatio]
    rw [h, show -(((j + 1 : ℕ) : ℝ)) = -(j : ℝ) + -1 by push_cast; ring, Real.rpow_add hx,
      Real.sqrt_eq_rpow x, Real.rpow_neg_one]
    have hx' : x ^ (1 / 2 : ℝ) = x * x ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_one_add' hx.le (by norm_num)]; norm_num
    rw [hx']
    field_simp

/-- For `x > 0`, `q₀ ≠ 0`, and `bT(s₀, A x) ≠ 0`,
`partsMain A s₀ q J x = q₀ x^{s₀−1} bT(s₀, A x) (1 + S)`, where
`S = ∑_{j<J} (q_{j+1}/q₀) Q_{j+1}`. -/
theorem partsMain_eq {A x s₀ : ℝ} (hx : 0 < x) (q : ℕ → ℝ) (hq : q 0 ≠ 0) (J : ℕ)
    (hT : bT s₀ (A * x) ≠ 0) :
    partsMain A s₀ q J x = q 0 * x ^ (s₀ - 1) * bT s₀ (A * x) *
      (1 + ∑ j ∈ Finset.range J, q (j + 1) / q 0 * qRatio A s₀ (j + 1) x) := by
  rw [partsMain, Finset.sum_range_succ', mul_add, mul_one, Finset.mul_sum, add_comm]
  simp only [Nat.cast_zero, sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [qRatio, show s₀ - ((j + 1 : ℕ) : ℝ) - 1 = (s₀ - 1) + (-((j + 1 : ℕ) : ℝ)) by ring,
    Real.rpow_add hx]
  field_simp

/-- For `A > 0`, `q 0 > 0`, any real `s₀`, and any `J : ℕ`, there exist `a ≥ 0`, `c, c' : ℝ`, and
`G ∈ S_{−1/2}` (to all orders) such that eventually as `x → ∞`, `partsMain A s₀ q J x > 0` and
`log (partsMain A s₀ q J x) = besselModel a (2√A) x + c log x + c' + G x`. -/
theorem log_partsMain {A : ℝ} (hA : 0 < A) (s₀ : ℝ) (q : ℕ → ℝ) (hq : 0 < q 0) (J : ℕ) :
    ∃ a c c' : ℝ, ∃ G : ℝ → ℝ, 0 ≤ a ∧ (∀ d, InS (-(1 / 2)) d G) ∧
      (∀ᶠ x in atTop, 0 < partsMain A s₀ q J x) ∧
      ∀ᶠ x in atTop, Real.log (partsMain A s₀ q J x) =
        besselModel a (2 * Real.sqrt A) x + c * Real.log x + c' + G x := by
  obtain ⟨a, c, c', R, ha, hR, hev⟩ := logModel hA s₀
  set S : ℝ → ℝ := fun x => ∑ j ∈ Finset.range J, q (j + 1) / q 0 * qRatio A s₀ (j + 1) x with hS
  have hSin : ∀ d, InS (-(1 / 2)) d S := fun d =>
    InS.sum_range (fun j => ((inS_qRatio hA s₀ (j + 1) d).const_mul _).mono (by
      push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])) J
  have hsmall : ∀ᶠ x in atTop, |S x| ≤ 1 / 2 :=
    (hSin 0).eventually_abs_le (by norm_num) (by norm_num)
  have hpos : ∀ᶠ x in atTop, 0 < partsMain A s₀ q J x ∧
      Real.log (partsMain A s₀ q J x) = Real.log (q 0) + (s₀ - 1) * Real.log x +
        Real.log (bT s₀ (A * x)) + Real.log (1 + S x) := by
    filter_upwards [eventually_bT_shift_pos hA s₀ 0, hsmall, eventually_gt_atTop 0] with x hT hs hx
    simp only [Nat.cast_zero, sub_zero] at hT
    have h1 : 0 < 1 + S x := by linarith [neg_abs_le (S x)]
    rw [partsMain_eq hx q hq.ne' J hT.ne']
    have hxp : 0 < x ^ (s₀ - 1) := Real.rpow_pos_of_pos hx _
    refine ⟨by positivity, ?_⟩
    rw [Real.log_mul (by positivity) h1.ne', Real.log_mul (by positivity) hT.ne',
      Real.log_mul hq.ne' hxp.ne', Real.log_rpow hx]
  refine ⟨a, c + (s₀ - 1), c' + Real.log (q 0), fun x => R x + Real.log (1 + S x), ha,
    fun d => (hR d).add ((hSin d).log_one_add (by norm_num)), ?_, ?_⟩
  · filter_upwards [hpos] with x hx using hx.1
  · filter_upwards [hpos, hev] with x hx hx'
    rw [hx.2, hx']
    ring

/-- Quantitative eventual curvature bound: if `f` is `C^2` on `(x₀, ∞)` with
`f''(x) ≤ -c x^(-3/2)` eventually (`c > 0`) and `g ∈ S_γ` (`γ < 1/2`, order `2`), then
`(f + g)''(x) ≤ -(c / 2) x^(-3/2)` eventually. -/
theorem concave_add_inS {f g : ℝ → ℝ} {c γ x₀ : ℝ} (hc : 0 < c) (hγ : γ < 1 / 2)
    (hf : ContDiffOn ℝ 2 f (Ioi x₀))
    (hf2 : ∀ᶠ x in atTop, iteratedDeriv 2 f x ≤ -c * x ^ ((1 / 2 : ℝ) - 2)) (hg : InS γ 2 g) :
    ∀ᶠ x in atTop, iteratedDeriv 2 (fun x => f x + g x) x ≤ -(c / 2) * x ^ ((1 / 2 : ℝ) - 2) := by
  obtain ⟨x₁, C, hx₁, h0, -, hgs, hgb⟩ := hg.exists_ge x₀
  have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 - γ by linarith)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [hf2, ht.eventually (ge_mem_nhds (show (0 : ℝ) < c / 2 by linarith)),
    eventually_gt_atTop x₁] with x hfx hsmall hx
  have hxpos : 0 < x := h0.trans hx
  have hfx' : ContDiffAt ℝ 2 f x := hf.contDiffAt (Ioi_mem_nhds (lt_of_le_of_lt hx₁ hx))
  have hgx' : ContDiffAt ℝ 2 g x := by
    have := hgs.contDiffAt (Ioi_mem_nhds hx); exact_mod_cast this
  rw [iteratedDeriv_fun_add hfx' hgx']
  have hb := hgb 2 le_rfl x hx
  have hP : 0 < x ^ ((1 / 2 : ℝ) - 2) := Real.rpow_pos_of_pos hxpos _
  have hsplit : x ^ (γ - ((2 : ℕ) : ℝ)) = x ^ (-(1 / 2 - γ)) * x ^ ((1 / 2 : ℝ) - 2) := by
    rw [← Real.rpow_add hxpos]; congr 1; push_cast; ring
  rw [hsplit] at hb
  have := abs_le.1 hb
  nlinarith [mul_le_mul_of_nonneg_right hsmall hP.le]

/-- **main-term model.** For any real `s₀`, `A > 0`, real `q_j` with `q₀ > 0` and any `J`:
`M = partsMain A s₀ q J` is eventually positive, `log M ∈ S_{1/2}` to every order, and
`(log M)'' ≤ −c x^{−3/2}` far out. -/
theorem partsMain_model {A : ℝ} (hA : 0 < A) (s₀ : ℝ) (q : ℕ → ℝ) (hq : 0 < q 0) (J : ℕ) :
    (∀ᶠ x in atTop, 0 < partsMain A s₀ q J x) ∧
    (∀ d, InS (1 / 2) d (fun x => Real.log (partsMain A s₀ q J x))) ∧
    ∃ c > 0, ∀ᶠ x in atTop,
      iteratedDeriv 2 (fun x => Real.log (partsMain A s₀ q J x)) x ≤ -c * x ^ ((1 / 2 : ℝ) - 2) :=
        by
  obtain ⟨a, c, c', G, ha, hG, hpos, hev⟩ := log_partsMain hA s₀ q hq J
  have hκ : 0 < 2 * Real.sqrt A := by positivity
  set H : ℝ → ℝ := fun x => c * Real.log x + c' + G x with hH
  have hHin : ∀ d, InS (1 / 4) d H := fun d =>
    (((inS_log (by norm_num) d).const_mul c).add (inS_const c' (by norm_num) d)).add
      ((hG d).mono (by norm_num))
  have heq : ∀ᶠ x in atTop, Real.log (partsMain A s₀ q J x)
    = besselModel a (2 * Real.sqrt A) x + H x := by
    filter_upwards [hev] with x hx; rw [hx]; simp only [hH]; ring
  refine ⟨hpos,
    fun d => (((inS_besselModel ha hκ d).add ((hHin d).mono (by norm_num)))).congr_eventually
    (by filter_upwards [heq] with x hx; exact hx.symm), ?_⟩
  obtain ⟨x₀, C, -, hs, -⟩ := inS_besselModel ha hκ 2
  have hcc := concave_add_inS (f := besselModel a (2 * Real.sqrt A)) (g := H)
    (c := 2 * Real.sqrt A / 8) (γ := 1 / 4) (x₀ := x₀) (by positivity) (by norm_num)
    (by exact_mod_cast hs) (besselModel_concave ha hκ) (hHin 2)
  obtain ⟨b, hb⟩ := eventually_atTop.1 heq
  refine ⟨2 * Real.sqrt A / 8 / 2, by positivity, ?_⟩
  filter_upwards [hcc, eventually_gt_atTop b] with x hx hxb
  have hEq : EqOn (fun x => Real.log (partsMain A s₀ q J x))
      (fun x => besselModel a (2 * Real.sqrt A) x + H x) (Ioi b) := fun y hy => hb y (le_of_lt hy)
  rw [hEq.iteratedDeriv_of_isOpen isOpen_Ioi 2 hxb]
  exact hx

end MetaMathlibExt.PartitionsModPrimeJensen
