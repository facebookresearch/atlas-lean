/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.BergmanPlateaux.Scales
import MathlibExt.Analysis.Complex.BergmanPlateaux.Amplifier
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Lifting successive plateaux

The next profile multiplies the difference between the new target and the whole old
boundary function. This resets the height on a fixed fraction of the circle without
adding any low frequencies. Lift the increments, not the full boundary functions.
-/

open Real Metric Filter Topology Finset

noncomputable section

namespace MathlibExt.Analysis.BergmanPlateaux

private structure Profiles (u : ℂ → ℝ) (Q : ℕ → ℂ → ℝ) : Prop where
  band : ∀ n, Band (Q n) 1 (2 ^ (8 * n + 4)) (2 * (2 : ℝ) ^ (8 * n + 4) + 1)
  values : ∀ n, ∀ z : ℂ, ‖z‖ = 1 → -(1 / 2) ≤ Q n z ∧ Q n z ≤ 1 ∧
    (0 < u z → 16 ^ n * (1 - Q n z) ≤ 1)

private def heights (Q : ℕ → ℂ → ℝ) : ℕ → ℂ → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun z => heights Q n z +
      (16 ^ (n + 1) - heights Q n z) * Q (n + 1) (z ^ (2 * low (n + 1)))

private def inc (Q : ℕ → ℂ → ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  (16 ^ (n + 1) - heights Q n z) * Q (n + 1) (z ^ (2 * low (n + 1)))

private def fee (n : ℕ) : ℝ :=
  (16 ^ (n + 1) + cost n) * (2 * 2 ^ (8 * (n + 1) + 4) + 1)

variable {u : ℂ → ℝ} {A : ℕ → ℂ → ℂ}

private theorem update {x y b : ℝ} (hb : 0 < b) (hx : |x| ≤ b / 16)
    (hy : -(1 / 2) ≤ y) (hy' : y ≤ 1) :
    |x + (b - x) * y| ≤ b ∧ (b * (1 - y) ≤ 1 → b - 2 ≤ x + (b - x) * y) := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  have h : 0 ≤ b - x := by linarith
  constructor
  · exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left hy h],
      by linarith [mul_le_mul_of_nonneg_left hy' h]⟩
  · intro ht
    apply (mul_le_mul_iff_right₀ hb).mp
    linarith [mul_le_mul_of_nonneg_left ht h]

private theorem boundary {Q : ℕ → ℂ → ℝ} (h : Profiles u Q) (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    |heights Q n z| ≤ 16 ^ n ∧
      (0 < u (z ^ (2 * low (n + 1))) → 16 ^ (n + 1) - 2 ≤ heights Q (n + 1) z) := by
  have aux (i : ℕ) (hh : |heights Q i z| ≤ 16 ^ i) :
      |heights Q (i + 1) z| ≤ 16 ^ (i + 1) ∧
      (0 < u (z ^ (2 * low (i + 1))) → 16 ^ (i + 1) - 2 ≤ heights Q (i + 1) z) := by
    obtain ⟨ha, hb, hc⟩ := h.values (i + 1) (z ^ (2 * low (i + 1))) (by simp [hz])
    have hx : |heights Q i z| ≤ 16 ^ (i + 1) / 16 := by rw [pow_succ]; linarith
    obtain ⟨h₁, h₂⟩ := update (by positivity) hx ha hb
    exact ⟨h₁, fun hu => h₂ (hc hu)⟩
  have h₀ : |heights Q n z| ≤ 16 ^ n := by
    induction n with
    | zero => simp [heights]
    | succ n ih => exact (aux n ih).1
  exact ⟨h₀, (aux n h₀).2⟩

private theorem expansion {Q : ℕ → ℂ → ℝ} (h : Profiles u Q) (n : ℕ) :
    Band (heights Q n) 0 (width n) (cost n) ∧
    Band (inc Q n) (low (n + 1)) (width (n + 1)) (fee n) := by
  have aux (i : ℕ) (hh : Band (heights Q i) 0 (width i) (cost i)) :
      Band (inc Q i) (low (i + 1)) (width (i + 1)) (fee i) := by
    have hd := (Band.const ((16 : ℝ) ^ (i + 1))).add hh.neg
    rw [max_eq_right (Nat.zero_le _), abs_of_pos (by positivity)] at hd
    have hb := hd.mul ((h.band (i + 1)).dilate (2 * low (i + 1)))
    rw [mul_one] at hb
    exact hb.mono (by have := separated i; omega) (width_step i) le_rfl
  have hh : Band (heights Q n) 0 (width n) (cost n) := by
    induction n with
    | zero =>
      exact (Band.const 0).mono le_rfl (Nat.zero_le _) (by rw [abs_zero]; unfold cost; positivity)
    | succ n ih =>
      have hd := (aux n ih).mono (Nat.zero_le _) le_rfl le_rfl
      exact (ih.add hd).mono le_rfl (max_le (le_trans (Nat.le_add_right _ _) (width_step n))
        le_rfl) (cost_step n)
  exact ⟨hh, aux n hh⟩

private def partialSum (A : ℕ → ℂ → ℂ) (m : ℕ) (z : ℂ) := ∑ n ∈ range m, A n z

private structure Lifts (Q : ℕ → ℂ → ℝ) (A : ℕ → ℂ → ℂ) : Prop where
  diff : ∀ n, Differentiable ℂ (A n)
  value : ∀ n, ∀ z, ‖z‖ = 1 → (A n z).re = inc Q n z
  size : ∀ n, ∀ z, ‖z‖ ≤ 1 → ‖A n z‖ ≤ fee n * ‖z‖ ^ low (n + 1)
  shift : ∀ n, ∀ z, ‖z‖ = 1 → ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    ‖A n (r * z) - A n z‖ ≤ fee n * width (n + 1) * (1 - r)

variable {Q : ℕ → ℂ → ℝ}

private theorem Lifts.sphere (h : Lifts Q A) (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    (partialSum A m z).re = heights Q m z := by
  induction m with
  | zero => simp [partialSum, heights]
  | succ m ih =>
    rw [show partialSum A (m + 1) z = partialSum A m z + A m z from sum_range_succ _ _,
      Complex.add_re, h.value m z hz, ih]
    rfl

private theorem Lifts.radial (h : Lifts Q A) (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ‖partialSum A m (r * z) - partialSum A m z‖ ≤ cost m * width m * (1 - r) := by
  have ht := sub_nonneg.mpr hr'
  induction m with
  | zero =>
    simp only [partialSum, range_zero, sum_empty, sub_zero, norm_zero]
    unfold cost
    positivity
  | succ m ih =>
    have hw : width m ≤ width (m + 1) := le_trans (Nat.le_add_right _ _) (width_step m)
    have hcost : 0 ≤ cost m := by unfold cost; positivity
    have hc : cost m + fee m ≤ cost (m + 1) := cost_step m
    have hs (x : ℂ) : partialSum A (m + 1) x = partialSum A m x + A m x := sum_range_succ _ _
    rw [hs, hs, add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add ih (h.shift m z hz r hr hr')).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ ht
    have hw' : (width m : ℝ) ≤ width (m + 1) := by exact_mod_cast hw
    linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) (width (m + 1))),
      mul_le_mul_of_nonneg_left hw' hcost]

private theorem real_max {g : ℂ → ℂ} {b : ℝ} (hg : Differentiable ℂ g)
    (hb : ∀ z, ‖z‖ = 1 → (g z).re ≤ b) {z : ℂ} (hz : ‖z‖ < 1) : (g z).re ≤ b := by
  have he : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖Complex.exp (g w)‖ ≤ exp b := by
    rw [frontier_ball 0 one_ne_zero]
    intro w hw
    rw [Complex.norm_exp]
    exact exp_le_exp.mpr (hb w (mem_sphere_zero_iff_norm.mp hw))
  have ht := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    hg.cexp.differentiableOn.diffContOnCl he (subset_closure (mem_ball_zero_iff.mpr hz))
  rwa [Complex.norm_exp, exp_le_exp] at ht

private theorem Lifts.inside (h : Lifts Q A) (hp : Profiles u Q) (m : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) : |(partialSum A m z).re| ≤ 16 ^ m := by
  have hd : Differentiable ℂ (partialSum A m) := Differentiable.fun_sum fun i _ => h.diff i
  have hb (w : ℂ) (hw : ‖w‖ = 1) : |(partialSum A m w).re| ≤ (16 : ℝ) ^ m := by
    rw [h.sphere m w hw]
    exact (boundary hp m w hw).1
  refine abs_le.mpr ⟨?_, real_max hd (fun w hw => (abs_le.mp (hb w hw)).2) hz⟩
  have ht := real_max (g := fun w => -partialSum A m w) (b := 16 ^ m) hd.neg
    (fun w hw => by rw [Complex.neg_re]; linarith [(abs_le.mp (hb w hw)).1]) hz
  rw [Complex.neg_re] at ht
  linarith

private theorem Lifts.small (h : Lifts Q A) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ shell (n + 1)) :
    ‖A n z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have h₁ := (radius_bounds (n + 1)).2
  have hf : fee n ≤ cost (n + 1) := le_trans
    (le_add_of_nonneg_left (show 0 ≤ cost n by unfold cost; positivity)) (cost_step n)
  refine (h.size n z (hz.trans (h₁.1.trans h₁.2).le)).trans ?_
  exact (mul_le_mul hf (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
    (by unfold cost; positivity)).trans (decay (Nat.succ_pos n))

private theorem Lifts.tail (h : Lifts Q A) (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ shell (m + 1)) :
    ‖(∑' n, A n z) - partialSum A m z‖ ≤ 1 := by
  have hb (i : ℕ) : ‖A (i + m) z‖ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := by
    refine (h.small _ (hz.trans (shell_strict.monotone (by omega)))).trans ?_
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hc := summable_geometric_two.mul_left (1 / 2 : ℝ)
  have ht : Summable (fun i => A (i + m) z) := Summable.of_norm_bounded hc hb
  have hs : Summable (fun i => A i z) := (summable_nat_add_iff m).mp ht
  rw [← hs.sum_add_tsum_nat_add m, partialSum, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm ht.norm).trans ((ht.norm.tsum_le_tsum hb hc).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_two]; norm_num))

private theorem Lifts.holomorphic (h : Lifts Q A) :
    DifferentiableOn ℂ (fun z => ∑' n, A n z) (ball 0 1) := by
  have ht : TendstoLocallyUniformlyOn (partialSum A) (fun z => ∑' i, A i z) atTop
      (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK hc
    apply tendstoUniformlyOn_tsum_nat_eventually (f := A) summable_geometric_two
    rcases K.eq_empty_or_nonempty with h₀ | hn
    · simp [h₀]
    obtain ⟨z, hz, hm⟩ := hc.exists_isMaxOn hn continuous_norm.continuousOn
    filter_upwards [shell_limit.eventually_const_lt (mem_ball_zero_iff.mp (hK hz))] with n hs
    intro x hx
    have hx' : ‖x‖ ≤ shell (n + 1) := (show ‖x‖ ≤ ‖z‖ from hm hx).trans
      (hs.trans (shell_strict (Nat.lt_succ_self n))).le
    exact (h.small n hx').trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_succ n))
  exact ht.differentiableOn (Eventually.of_forall fun n =>
    (show Differentiable ℂ (partialSum A n) from
      Differentiable.fun_sum fun i _ => h.diff i).differentiableOn) isOpen_ball

private theorem Lifts.peak (h : Lifts Q A) (hp : Profiles u Q) (n : ℕ)
    (z : ℂ) (hz : ‖z‖ = 1) (hu : 0 < u (z ^ (2 * low (n + 1)))) :
    16 ^ (n + 1) - 4 ≤ (∑' i, A i (radius (n + 1) * z)).re := by
  obtain ⟨hs, hr, hr'⟩ := radius_bounds (n + 1)
  have h₀ := hs.trans hr.le
  have hd := (Complex.abs_re_le_norm _).trans ((h.radial (n + 1) z hz _ h₀ hr'.le).trans
    (variation (Nat.succ_pos n)))
  rw [Complex.sub_re, h.sphere _ _ hz] at hd
  have hx : ‖(radius (n + 1) : ℂ) * z‖ ≤ shell (n + 1 + 1) := by
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀]
    exact (radius_lt_shell _).le
  have ht := (Complex.abs_re_le_norm _).trans (h.tail (n + 1) hx)
  rw [Complex.sub_re] at ht
  linarith [(abs_le.mp ht).1, (abs_le.mp hd).1, (boundary hp n z hz).2 hu]

/-- There are a continuous weight `u`, positive at one and between zero and one half on
the unit circle, and a holomorphic function `H` on the unit disc vanishing at zero. On
the disc of radius `shell (m+1)` its real part has modulus at most `16^m + 1`. At radius
`radius (n+1)` its real part is at least `16^(n+1)-4` in every unit direction whose
`2 * low (n+1)` power has positive weight. -/
public theorem analytic_plateaux :
    ∃ (u : ℂ → ℝ) (H : ℂ → ℂ), Continuous u ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ u z ∧ u z ≤ 1 / 2) ∧ 0 < u 1 ∧
      DifferentiableOn ℂ H (ball (0 : ℂ) 1) ∧ H 0 = (0 : ℂ) ∧
      (∀ m : ℕ, ∀ z : ℂ, ‖z‖ ≤ shell (m + 1) → |(H z).re| ≤ (16 : ℝ) ^ m + 1) ∧
      ∀ n : ℕ, ∀ z : ℂ, ‖z‖ = 1 → 0 < u (z ^ (2 * low (n + 1))) →
        16 ^ (n + 1) - 4 ≤ (H (radius (n + 1) * z)).re := by
  obtain ⟨u, hc, hw, h₁, h⟩ := plateaux
  choose Q hQ hQ' using h
  have hp : Profiles u Q := ⟨hQ, hQ'⟩
  choose A ha hb hd he using fun n => (expansion hp n).2.lift
  have hl : Lifts Q A := ⟨ha, hb, hd, he⟩
  refine ⟨u, fun z => ∑' i, A i z, hc, hw, h₁, hl.holomorphic, ?_, ?_, hl.peak hp⟩
  · have hh (i : ℕ) : A i 0 = 0 := by
      have hi := hd i 0 (by simp)
      simpa [zero_pow (low_pos (i + 1)).ne'] using hi
    simp [hh]
  · intro m z hz
    have hz' := hz.trans_lt ((radius_bounds _).2.1.trans (radius_bounds _).2.2)
    have h₁ := (Complex.abs_re_le_norm _).trans (hl.tail m hz)
    rw [Complex.sub_re] at h₁
    have h₂ := hl.inside hp m hz'
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
      (abs_le.mp h₂).1, (abs_le.mp h₂).2]

end MathlibExt.Analysis.BergmanPlateaux
