/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AMR22Problem2070.PowerModel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Comparison of the welded coordinate with the power in each half-plane -/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.BankLaine

open _root_.Complex Set Topology ConformalWelding
open Filter hiding join

/-- A holomorphic pair for `seam` whose error relative to the shifted power model in the
physical plane is everywhere bounded by some fixed `C ≥ 0` times `sqrt (‖p‖ + 3)`. -/
def Sewn (W : Pair) : Prop := HolomorphicPair seam W ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ,
    ‖physical seam W p - physical seam model p‖ ≤ C * Real.sqrt (‖p‖ + 3)

/-- Shift away from the seam before taking the power in either half-plane. -/
def shift (z : ℂ) : ℂ := if 0 < z.im then z + I else z - I

/-- The shift increases the norm to at least one and adds at most one to it. -/
theorem shift_bounds (z : ℂ) : 1 ≤ ‖shift z‖ ∧ ‖z‖ ≤ ‖shift z‖ ∧ ‖shift z‖ ≤ ‖z‖ + 1 := by
  unfold shift
  split
  next h =>
    refine ⟨le_trans ?_ (abs_im_le_norm _), ?_, (norm_add_le z I).trans_eq (by rw [norm_I])⟩
    · rw [add_im, I_im]; exact le_trans (by linarith) (le_abs_self _)
    · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
      simp only [normSq_apply, add_re, I_re, add_im, I_im]
      linarith
  next h =>
    refine ⟨le_trans ?_ (abs_im_le_norm _), ?_, (norm_sub_le z I).trans_eq (by rw [norm_I])⟩
    · rw [sub_im, I_im]; exact le_trans (by linarith) (neg_le_abs _)
    · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
      simp only [normSq_apply, sub_re, I_re, sub_im, I_im]
      linarith

/-- The power model has no zero base. -/
theorem shift_ne (z : ℂ) : shift z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (shift_bounds z).1)

/-- Boundary order isomorphism, using the lower derivative bound and surjectivity. -/
def seamIso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective seam (strictMono_of_deriv_pos
  fun x => lt_of_lt_of_le (by norm_num) (seam_bounds.2.2.1 x)) seam_bounds.2.1

/-- The native half-plane coordinate of a point in the physical plane. -/
def nativePoint (p : ℝ × ℝ) := if 0 < p.2 then point id p else point seam p

/-- Composing the native pair with the piecewise change of coordinates gives the physical map. -/
theorem physical_eq (W : Pair) (p : ℝ × ℝ) : physical seam W p = join W (nativePoint p) := by
  by_cases h : 0 < p.2 <;> simp [physical, ConformalWelding.join, nativePoint, point, h]

/-- The native coordinate map is a bijection from the physical plane to the complex plane,
including the real axis. -/
theorem native_bijective : Function.Bijective nativePoint := by
  let inv (z : ℂ) := if 0 < z.im then (z.re, z.im) else (seamIso.symm z.re, z.im)
  have hf : Function.LeftInverse inv nativePoint := by
    intro p
    by_cases h : 0 < p.2
    · simp [inv, nativePoint, point, h]
    · simp [inv, nativePoint, point, h, show seamIso.symm (seam p.1) = p.1 from
        seamIso.symm_apply_apply _]
  have hg : Function.RightInverse inv nativePoint := by
    intro z
    by_cases h : 0 < z.im
    · simp [inv, nativePoint, point, h]
    · simp [inv, nativePoint, point, h, show seam (seamIso.symm z.re) = z.re from
        seamIso.apply_symm_apply _]
  exact ⟨hf.injective, hg.surjective⟩

private lemma native_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖p‖ ≤ ‖nativePoint p‖ + B := by
  obtain ⟨C, hC⟩ := seam_bounds.2.2.2.2
  refine ⟨|C|, abs_nonneg _, fun p => ?_⟩
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hl := abs_re_le_norm (nativePoint p)
  have hr := abs_im_le_norm (nativePoint p)
  refine max_le ?_ ?_
  · by_cases hp : 0 < p.2
    · rw [show p.1 = (nativePoint p).re by simp [nativePoint, point, hp]]
      exact hl.trans (le_add_of_nonneg_right (abs_nonneg _))
    · rw [show (nativePoint p).re = seam p.1 by simp [nativePoint, point, hp]] at hl
      let l : ℝ := if p.1 < 0 then 3 else 1
      have h₁ : 1 ≤ |l| := by unfold l; split <;> norm_num
      have h₂ : |seam p.1 - l * p.1| + |p.1| * |deriv seam p.1 - l| ≤ C := hC p.1
      have h₃ := abs_abs_sub_abs_le_abs_sub (seam p.1) (l * p.1)
      rw [abs_mul] at h₃
      have ht := (abs_le.mp h₃).1
      nlinarith [abs_nonneg p.1, le_abs_self C,
        mul_nonneg (abs_nonneg p.1) (abs_nonneg (deriv seam p.1 - l))]
  · have he : (nativePoint p).im = p.2 := by unfold nativePoint; split <;> rfl
    rw [he] at hr
    exact hr.trans (le_add_of_nonneg_right (abs_nonneg _))

variable {W : Pair}

/-- Native form of the error bound, using the norm of the shifted argument. -/
private theorem Sewn.error (hw : Sewn W) : ∃ K : ℝ, 1 ≤ K ∧ ∀ z,
    ‖join W z - shift z ^ β‖ ≤ K * ‖shift z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hb, hn⟩ := native_bound
  obtain ⟨-, C, hc, h⟩ := hw
  refine ⟨1 + C * Real.sqrt (B + 4), le_add_of_nonneg_right (by positivity), fun z => ?_⟩
  obtain ⟨p, hp⟩ := native_bijective.2 z
  have he := h p
  rw [physical_eq, physical_eq, hp] at he
  have hm : join model z = shift z ^ β := by
    unfold ConformalWelding.join shift model
    split <;> rfl
  rw [hm] at he
  have ht := hn p
  rw [hp] at ht
  have h₁ : ‖p‖ + 3 ≤ (B + 4) * ‖shift z‖ := by
    nlinarith [(shift_bounds z).1, (shift_bounds z).2.1]
  have h₂ := Real.sqrt_le_sqrt h₁
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ‖shift z‖] at h₂
  exact he.trans ((mul_le_mul_of_nonneg_left h₂ hc).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)))

/-- For a sewn pair, `‖join W z‖` is at most a fixed multiple of `‖shift z‖ ^ β.re`
throughout the native plane. The multiple may be taken at least one. -/
theorem Sewn.upper_bound (hw : Sewn W) : ∃ K : ℝ, 1 ≤ K ∧ ∀ z,
    ‖join W z‖ ≤ K * ‖shift z‖ ^ β.re := by
  obtain ⟨K, hk, he⟩ := hw.error
  have ha : 0 < argumentFactor := Real.exp_pos _
  refine ⟨K + argumentFactor, by linarith, fun z => ?_⟩
  rw [add_mul]
  exact (norm_le_norm_sub_add _ (shift z ^ β)).trans (add_le_add ((he z).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (shift_bounds z).1
      beta_bounds.1.le) (by linarith))) (power_bounds (shift_ne z)).2)

/-- For a sewn pair and any `ε > 0`, outside some disc the error from `(shift z) ^ β`
is at most `ε` times the norm of that power. -/
theorem Sewn.relative (hw : Sewn W) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ z, R ≤ ‖z‖ →
    ‖join W z - shift z ^ β‖ ≤ ε * ‖shift z ^ β‖ := by
  obtain ⟨K, hk, he⟩ := hw.error
  have ha : 0 < argumentFactor := Real.exp_pos _
  obtain ⟨R, hr⟩ := eventually_atTop.1 ((tendsto_rpow_atTop
    (sub_pos.mpr beta_bounds.1)).eventually_ge_atTop (K * argumentFactor / ε))
  refine ⟨R, fun z hz => (he z).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (power_bounds (shift_ne z)).1 hε.le))⟩
  have h := hr ‖shift z‖ (hz.trans (shift_bounds z).2.1)
  have hn := norm_pos_iff.mpr (shift_ne z)
  rw [Real.rpow_sub hn, div_le_div_iff₀ hε (by positivity)] at h
  rw [← mul_div_assoc, le_div_iff₀ ha]
  linarith

/-- For a sewn pair, `‖z‖ ^ β.re` is at most `2 * argumentFactor` times the native
image norm outside some disc. -/
theorem Sewn.lower_bound (hw : Sewn W) : ∃ R : ℝ, ∀ z, R ≤ ‖z‖ →
    ‖z‖ ^ β.re ≤ 2 * argumentFactor * ‖join W z‖ := by
  obtain ⟨R, hr⟩ := hw.relative (by norm_num : 0 < (1 / 2 : ℝ))
  refine ⟨R, fun z hz => ?_⟩
  have h := norm_le_norm_sub_add (shift z ^ β) (join W z)
  rw [norm_sub_rev] at h
  have h₁ : ‖shift z ^ β‖ ≤ 2 * ‖join W z‖ := by linarith [hr z hz]
  have ha : 0 < argumentFactor := Real.exp_pos _
  refine (Real.rpow_le_rpow (norm_nonneg _) (shift_bounds z).2.1
    (by linarith [beta_bounds.1] : 0 ≤ β.re)).trans ?_
  rw [show 2 * argumentFactor * ‖join W z‖ = 2 * ‖join W z‖ * argumentFactor by ring,
    ← div_le_iff₀ ha]
  exact (power_bounds (shift_ne z)).1.trans h₁

/-- The physical map of a sewn pair is proper. -/
theorem Sewn.proper (hw : Sewn W) : IsProperMap (physical seam W) := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨hw.1.continuous (parameter_exists seamIso seam_chart), ?_⟩
  rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  obtain ⟨B, -, hb⟩ := native_bound
  obtain ⟨R, hr⟩ := hw.lower_bound
  have ha : 0 < β.re := by linarith [beta_bounds.1]
  have hp : 0 < argumentFactor := Real.exp_pos _
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨T, ht⟩ := eventually_atTop.1 ((tendsto_rpow_atTop ha).eventually_ge_atTop
    (2 * argumentFactor * b))
  have h : Tendsto (fun p : ℝ × ℝ => ‖p‖) (Bornology.cobounded _) atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr tendsto_id
  filter_upwards [h.eventually_ge_atTop (max R T + B)] with p h₁
  have h₂ : max R T ≤ ‖nativePoint p‖ := by linarith [hb p]
  rw [physical_eq]
  exact le_of_mul_le_mul_left ((ht _ (max_le_iff.mp h₂).2).trans
    (hr _ (max_le_iff.mp h₂).1)) (by positivity : 0 < 2 * argumentFactor)

/-- For a sewn pair there is a fixed `B > 0` such that the native preimage of each closed
disc of radius `r ≥ 1` centered at zero lies in the closed disc of radius `B * r ^ ρ`. -/
theorem Sewn.inverse_bound (hw : Sewn W) : ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r →
    ∀ z, ‖join W z‖ ≤ r → ‖z‖ ≤ B * r ^ ρ := by
  obtain ⟨R, hr⟩ := hw.lower_bound
  have hρ : 0 < ρ := by linarith [orderBounds.1]
  have ha : 0 < argumentFactor := Real.exp_pos _
  refine ⟨|R| + (2 * argumentFactor) ^ ρ, by positivity, ?_⟩
  intro r hn z hz
  rw [add_mul]
  by_cases h : R ≤ ‖z‖
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [← Real.mul_rpow (by positivity) (by linarith)]
    have he := Real.rpow_le_rpow (show 0 ≤ ‖z‖ ^ β.re by positivity)
      ((hr _ h).trans (mul_le_mul_of_nonneg_left hz (by positivity))) hρ.le
    rwa [beta_re, Real.rpow_inv_rpow (norm_nonneg _) hρ.ne'] at he
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact ((le_of_not_ge h).trans (le_abs_self _)).trans
      (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hn hρ.le))

end MathlibExt.Analysis.BankLaine
