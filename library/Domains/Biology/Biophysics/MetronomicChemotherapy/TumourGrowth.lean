/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gompertz tumour growth under the Norton–Simon hypothesis

A tumour of volume `L(t)` grows by the Gompertz law with growth rate `ξ` and carrying capacity
`θ`, and a cytotoxic effect `ρ(t)` slows it in proportion to the untreated growth rate (the
Norton–Simon hypothesis):

  `L'(t) = ξ L(t) log (θ / L(t)) (1 - ρ(t))`,   `L(0) = L₀ ∈ (0, θ)`.

For `ρ ∈ L^∞(0, T)` the solutions are taken in `W^{1,∞}(0, T)`: functions Lipschitz on
`[0, T]` that satisfy the equation at almost every time. The function `tumourVolume`,

  `L(t) = θ exp (log (L₀ / θ) exp (-ξ ∫₀ᵗ (1 - ρ(s)) ds))`,

is such a solution (`exists_lipschitzOnWith_tumourVolume`, `tumourVolume_zero`,
`ae_hasDerivAt_tumourVolume`), and it is the only one
(`eq_tumourVolume_of_isSolution`). At the final time it depends on `ρ` only through the
cumulative effect `∫₀ᵀ ρ`, and it is strictly decreasing in it
(`tumourVolume_final_eq`, `strictAnti_finalVolume`); the final-size bound `L(T) ≤ L_*` is a lower
bound on `∫₀ᵀ ρ` (`tumourVolume_final_le_iff`).

## References

* L. A. Fernández, C. Pola, J. Sáinz-Pardo, "A mathematical justification for metronomic
  chemotherapy in oncology", Math. Model. Nat. Phenom. 17 (2022), 12; arXiv:2110.07250,
  Theorem 1, (8) and (10).
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Domains.Biology.Biophysics.MetronomicChemotherapy

/-- **Gompertz–Norton–Simon tumour volume.** For a growth rate `ξ`, a carrying capacity `θ`, an
initial volume `L₀` and an effect `ρ : ℝ → ℝ`, the value at time `t` of
`θ * exp (log (L₀ / θ) * exp (-(ξ * ∫ s in 0..t, (1 - ρ s))))`, that is
`θ exp (log (L₀ / θ) exp (-ξ ∫₀ᵗ (1 - ρ(s)) ds))`. The integral is the interval integral, which is
`0` when `1 - ρ` is not integrable on the interval, and `log` and `/` follow Lean's conventions
(`log 0 = 0`, `log x = log |x|`, `x / 0 = 0`).

Source: Fernández, Pola and Sáinz-Pardo, Math. Model. Nat. Phenom. 17 (2022), 12;
arXiv:2110.07250, Theorem 1, formula (4). -/
noncomputable def tumourVolume (ξ θ L₀ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ * exp (log (L₀ / θ) * exp (-(ξ * ∫ s in (0)..t, (1 - ρ s))))

variable {ξ θ L₀ T : ℝ} {ρ : ℝ → ℝ}

/-! ### Preliminaries on `L^∞` effects -/

private lemma ae_ne_point (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := by
  rw [ae_iff]
  simp

-- An essentially bounded effect gives an essentially bounded integrand `1 - ρ`.
private lemma exists_ae_abs_le (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ s, s ∈ Ioo 0 T → |1 - ρ s| ≤ M := by
  set μ := volume.restrict (Ioo 0 T)
  have hfin : eLpNorm ρ ⊤ μ ≠ ⊤ := hρ.eLpNorm_ne_top
  refine ⟨1 + (eLpNorm ρ ⊤ μ).toReal, by positivity, ?_⟩
  have h1 : ∀ᵐ y ∂μ, ‖ρ y‖ₑ ≤ eLpNorm ρ ⊤ μ :=
    (ae_le_eLpNormEssSup).mono fun y hy => hy.trans eLpNormEssSup_le_eLpNorm_top
  rw [ae_restrict_iff' measurableSet_Ioo] at h1
  filter_upwards [h1] with y hy hyI
  have h2 : ‖ρ y‖ ≤ (eLpNorm ρ ⊤ μ).toReal := by
    have := ENNReal.toReal_mono hfin (hy hyI)
    simpa using this
  rw [Real.norm_eq_abs] at h2
  have := abs_le.1 h2
  rw [abs_le]
  constructor <;> linarith

private lemma intervalIntegrable_of_memLp (hT : 0 ≤ T)
    (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) : IntervalIntegrable ρ volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
  exact hρ.integrable le_top

private lemma intervalIntegrable_one_sub (hT : 0 ≤ T)
    (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    IntervalIntegrable (fun s => 1 - ρ s) volume 0 T :=
  intervalIntegrable_const.sub (intervalIntegrable_of_memLp hT hρ)

-- The primitive of an essentially bounded integrable function is Lipschitz.
private lemma lipschitzOnWith_primitive (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ s, s ∈ Ioo 0 T → |f s| ≤ M) :
    LipschitzOnWith (Real.toNNReal M) (fun t => ∫ s in (0)..t, f s) (Icc 0 T) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have hsub : ∀ z ∈ Icc 0 T, uIcc 0 z ⊆ uIcc 0 T := fun z hz =>
    uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT]; exact hz)
  rw [Real.dist_eq, Real.dist_eq, intervalIntegral.integral_interval_sub_left
    (hf.mono_set (hsub x hx)) (hf.mono_set (hsub y hy))]
  have hbound : ∀ᵐ s, s ∈ Ι y x → ‖f s‖ ≤ M := by
    filter_upwards [hb, ae_ne_point T] with s hs hsT hsI
    rw [Real.norm_eq_abs]
    refine hs ⟨?_, ?_⟩
    · exact lt_of_le_of_lt (le_min hy.1 hx.1) hsI.1
    · exact lt_of_le_of_ne (hsI.2.trans (max_le hy.2 hx.2)) hsT
  have := intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound
  rw [Real.norm_eq_abs] at this
  rw [Real.coe_toNNReal M hM]
  simpa [abs_sub_comm] using this

/-! ### The explicit solution -/

-- The outer function of `tumourVolume`, in terms of the primitive `∫₀ᵗ (1 - ρ)`.
private lemma contDiff_outer (ξ θ c : ℝ) :
    ContDiff ℝ 1 (fun x : ℝ => θ * exp (c * exp (-(ξ * x)))) := by
  fun_prop

theorem tumourVolume_zero (hθ : 0 < θ) (hL₀ : 0 < L₀) : tumourVolume ξ θ L₀ ρ 0 = L₀ := by
  simp only [tumourVolume, intervalIntegral.integral_same, mul_zero, neg_zero, exp_zero, mul_one,
    exp_log (div_pos hL₀ hθ)]
  field_simp

theorem exists_lipschitzOnWith_tumourVolume (hT : 0 ≤ T)
    (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ∃ K, LipschitzOnWith K (tumourVolume ξ θ L₀ ρ) (Icc 0 T) := by
  obtain ⟨M, hM, hb⟩ := exists_ae_abs_le hρ
  have hG := lipschitzOnWith_primitive hT (intervalIntegrable_one_sub hT hρ) hM hb
  have hmaps : MapsTo (fun t => ∫ s in (0)..t, (1 - ρ s)) (Icc 0 T) (Icc (-(M * T)) (M * T)) := by
    intro t ht
    have h := hG.dist_le_mul t ht 0 ⟨le_rfl, hT⟩
    simp only [intervalIntegral.integral_same, Real.dist_eq, sub_zero,
      Real.coe_toNNReal M hM] at h
    rw [abs_of_nonneg ht.1] at h
    have hMt : M * t ≤ M * T := mul_le_mul_of_nonneg_left ht.2 hM
    exact abs_le.1 (h.trans hMt)
  obtain ⟨K, hK⟩ := (contDiff_outer ξ θ (log (L₀ / θ))).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact ⟨K * Real.toNNReal M, hK.comp hG hmaps⟩

private lemma log_div_tumourVolume (hθ : 0 < θ) (t : ℝ) :
    log (θ / tumourVolume ξ θ L₀ ρ t) =
      -(log (L₀ / θ) * exp (-(ξ * ∫ s in (0)..t, (1 - ρ s)))) := by
  rw [tumourVolume, div_mul_eq_div_div, div_self hθ.ne', one_div, ← exp_neg, log_exp]

theorem ae_hasDerivAt_tumourVolume (hθ : 0 < θ) (hT : 0 ≤ T)
    (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ∀ᵐ s, s ∈ Ioo 0 T → HasDerivAt (tumourVolume ξ θ L₀ ρ)
      (ξ * tumourVolume ξ θ L₀ ρ s * log (θ / tumourVolume ξ θ L₀ ρ s) * (1 - ρ s)) s := by
  filter_upwards [(intervalIntegrable_one_sub hT hρ).ae_hasDerivAt_integral] with s hs hsI
  have hsU : s ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hsI
  have hG := hs hsU 0 left_mem_uIcc
  have h := (((hG.const_mul ξ).neg.exp).const_mul (log (L₀ / θ))).exp.const_mul θ
  rw [log_div_tumourVolume hθ]
  refine h.congr_deriv ?_
  simp only [tumourVolume, Pi.neg_apply]
  ring

/-! ### Uniqueness among Lipschitz solutions -/

private lemma tumourVolume_mem_Ioo (hθ : 0 < θ) (hL₀ : 0 < L₀) (hL₀θ : L₀ < θ) (t : ℝ) :
    tumourVolume ξ θ L₀ ρ t ∈ Ioo 0 θ := by
  have hc : log (L₀ / θ) < 0 := log_neg (div_pos hL₀ hθ) ((div_lt_one hθ).2 hL₀θ)
  refine ⟨by unfold tumourVolume; positivity, ?_⟩
  have h : log (L₀ / θ) * exp (-(ξ * ∫ s in (0)..t, (1 - ρ s))) < 0 :=
    mul_neg_of_neg_of_pos hc (exp_pos _)
  calc tumourVolume ξ θ L₀ ρ t < θ * 1 := mul_lt_mul_of_pos_left (exp_lt_one_iff.2 h) hθ
    _ = θ := mul_one θ

-- Uniqueness: a Lipschitz solution on `[0, T]` of the Gompertz–Norton–Simon equation with
-- `L(0) = L₀` is `tumourVolume`. The proof follows it forward in time: wherever it agrees with
-- `tumourVolume`, it stays in `(0, θ)` for a while, and there `log (log θ - log L) + ξ ∫₀ᵗ (1 - ρ)`
-- is absolutely continuous with zero derivative almost everywhere.
theorem eq_tumourVolume_of_isSolution (hθ : 0 < θ) (hL₀ : 0 < L₀) (hL₀θ : L₀ < θ)
    (hT : 0 ≤ T) (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) {L : ℝ → ℝ} {K : ℝ≥0}
    (hL : LipschitzOnWith K L (Icc 0 T)) (hL0 : L 0 = L₀)
    (hode : ∀ᵐ s, s ∈ Ioo 0 T → HasDerivAt L (ξ * L s * log (θ / L s) * (1 - ρ s)) s) :
    ∀ s ∈ Icc 0 T, L s = tumourVolume ξ θ L₀ ρ s := by
  set c := log (L₀ / θ) with hc
  have hc0 : c < 0 := log_neg (div_pos hL₀ hθ) ((div_lt_one hθ).2 hL₀θ)
  set G : ℝ → ℝ := fun t => ∫ u in (0)..t, (1 - ρ u) with hGdef
  have hint := intervalIntegrable_one_sub hT hρ
  obtain ⟨M, hM, hb⟩ := exists_ae_abs_le hρ
  have hGL : LipschitzOnWith (Real.toNNReal M) G (Icc 0 T) :=
    lipschitzOnWith_primitive hT hint hM hb
  have hGd : ∀ᵐ s, s ∈ uIcc 0 T → HasDerivAt G (1 - ρ s) s := by
    filter_upwards [hint.ae_hasDerivAt_integral] with s hs hsI using hs hsI 0 left_mem_uIcc
  have hLs : ∀ s, tumourVolume ξ θ L₀ ρ s = θ * exp (c * exp (-(ξ * G s))) := fun s => rfl
  obtain ⟨K', hK'⟩ := exists_lipschitzOnWith_tumourVolume (ξ := ξ) (θ := θ) (L₀ := L₀) hT hρ
  set S := {x | L x = tumourVolume ξ θ L₀ ρ x} with hSdef
  have hS : IsClosed (S ∩ Icc 0 T) := by
    have := (hL.continuousOn.sub hK'.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : ℝ)))
    convert this using 1
    ext x
    simp [S, sub_eq_zero, and_comm]
  have hS0 : (0 : ℝ) ∈ S := by simp [S, hL0, tumourVolume_zero hθ hL₀]
  refine fun s hs => hS.Icc_subset_of_forall_mem_nhdsWithin hS0 ?_ hs
  rintro x ⟨hxS, hx0, hxT⟩
  -- the value at `x`, and a window `(a, b) ⊂ (0, θ)` around it
  obtain ⟨v, hv⟩ : ∃ v, v = tumourVolume ξ θ L₀ ρ x := ⟨_, rfl⟩
  obtain ⟨hv0, hvθ⟩ : v ∈ Ioo 0 θ := hv ▸ tumourVolume_mem_Ioo (ξ := ξ) (ρ := ρ) hθ hL₀ hL₀θ x
  obtain ⟨a, ha⟩ : ∃ a, a = v / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = (v + θ) / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hav : a < v := by rw [ha]; linarith
  have hvb : v < b := by rw [hb']; linarith
  have hbθ : b < θ := by rw [hb']; linarith
  have hLx : L x = v := hxS.trans hv.symm
  have hev : ∀ᶠ y in 𝓝[Icc 0 T] x, L y ∈ Ioo a b :=
    hL.continuousOn x ⟨hx0, hxT.le⟩ (Ioo_mem_nhds (hLx ▸ hav) (hLx ▸ hvb))
  obtain ⟨δ, hδ, hδL⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨x', hx'⟩ : ∃ x', x' = min (x + δ / 2) T := ⟨_, rfl⟩
  have hxx' : x < x' := by rw [hx']; exact lt_min (by linarith) hxT
  have hx'T : x' ≤ T := by rw [hx']; exact min_le_right _ _
  have hx'δ : x' ≤ x + δ / 2 := by rw [hx']; exact min_le_left _ _
  have hsub : Icc x x' ⊆ Icc 0 T := Icc_subset_Icc hx0 hx'T
  have hwin : ∀ y ∈ Icc x x', L y ∈ Ioo a b := fun y hy => by
    refine hδL ⟨?_, hsub hy⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hU : uIcc x x' = Icc x x' := uIcc_of_le hxx'.le
  -- the transformed function
  set φ : ℝ → ℝ := fun z => log (log θ - log z) with hφdef
  have hφpos : ∀ z ∈ Icc a b, 0 < log θ - log z := fun z hz => by
    have := log_lt_log (lt_of_lt_of_le ha0 hz.1) (lt_of_le_of_lt hz.2 hbθ)
    linarith
  have hφc : ContDiffOn ℝ 1 φ (Icc a b) := by
    refine ContDiffOn.log (contDiffOn_const.sub (contDiffOn_log.mono ?_)) ?_
    · intro z hz
      exact (lt_of_lt_of_le ha0 hz.1).ne'
    · exact fun z hz => (hφpos z hz).ne'
  obtain ⟨Kφ, hKφ⟩ := hφc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  set w : ℝ → ℝ := fun y => φ (L y) + ξ * G y with hwdef
  have hLU : LipschitzOnWith K L (uIcc x x') := hU ▸ hL.mono hsub
  have hGU : LipschitzOnWith (Real.toNNReal M) G (uIcc x x') := hU ▸ hGL.mono hsub
  have hmaps : MapsTo L (uIcc x x') (Icc a b) := fun y hy => by
    rw [hU] at hy
    exact Ioo_subset_Icc_self (hwin y hy)
  have hwAC : AbsolutelyContinuousOnInterval w x x' :=
    (hKφ.comp_absolutelyContinuousOnInterval hmaps hLU.absolutelyContinuousOnInterval).add
      (hGU.absolutelyContinuousOnInterval.const_mul ξ)
  have hw0 : ∀ᵐ y, y ∈ uIcc x x' → HasDerivAt w 0 y := by
    filter_upwards [hode, hGd, ae_ne_point x, ae_ne_point x'] with y hyL hyG hyx hyx' hy
    rw [hU] at hy
    have hyI : y ∈ Ioo 0 T :=
      ⟨lt_of_le_of_lt hx0 (lt_of_le_of_ne hy.1 (Ne.symm hyx)),
        lt_of_lt_of_le (lt_of_le_of_ne hy.2 hyx') hx'T⟩
    have hLy := hyL hyI
    have hGy := hyG (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hyI)
    have hyab := hwin y hy
    have hLpos : 0 < L y := lt_trans ha0 hyab.1
    have hpos : 0 < log θ - log (L y) := hφpos (L y) (Ioo_subset_Icc_self hyab)
    have hφd : HasDerivAt φ (-(L y)⁻¹ / (log θ - log (L y))) (L y) :=
      ((hasDerivAt_log hLpos.ne').const_sub (log θ)).log hpos.ne'
    have h := (hφd.comp y hLy).add (hGy.const_mul ξ)
    refine h.congr_deriv ?_
    rw [log_div hθ.ne' hLpos.ne']
    field_simp
    ring
  obtain ⟨C, hC⟩ := hwAC.const_of_ae_hasDerivAt_zero hw0
  -- the constant is `log (-c)`
  have hwx : w x = log (-c) := by
    have hcexp : log θ - log v = -c * exp (-(ξ * G x)) := by
      rw [hv, hLs, log_mul hθ.ne' (exp_pos _).ne', log_exp]
      ring
    simp only [w, φ, hLx, hcexp, G]
    rw [log_mul (neg_pos.2 hc0).ne' (exp_pos _).ne', log_exp]
    ring
  have hCx : C = log (-c) := by rw [← hwx, hC x (by rw [hU]; exact left_mem_Icc.2 hxx'.le)]
  have hIcc : Icc x x' ⊆ S := fun y hy => by
    have hwy : w y = log (-c) := by rw [hC y (by rw [hU]; exact hy), hCx]
    have hyab := hwin y hy
    have hLpos : 0 < L y := lt_trans ha0 hyab.1
    have hpos : 0 < log θ - log (L y) := hφpos (L y) (Ioo_subset_Icc_self hyab)
    have h1 : log (log θ - log (L y)) = log (-c) - ξ * G y := by
      simp only [w, φ] at hwy
      linarith
    have h2 : log θ - log (L y) = -c * exp (-(ξ * G y)) := by
      rw [← exp_log hpos, h1, exp_sub, exp_log (neg_pos.2 hc0), exp_neg]
      ring
    rw [hSdef, Set.mem_ofPred_eq, hLs, ← exp_log hLpos, ← exp_log hθ, ← exp_add]
    congr 1
    linarith
  exact mem_of_superset (Ioo_mem_nhdsGT hxx') (Ioo_subset_Icc_self.trans hIcc)

/-! ### The final volume as a function of the cumulative effect -/

-- At the final time the volume is `θ exp (log (L₀ / θ) exp (-ξ (T - ∫₀ᵀ ρ)))`.
theorem tumourVolume_final_eq (hρ : IntervalIntegrable ρ volume 0 T) :
    tumourVolume ξ θ L₀ ρ T =
      θ * exp (log (L₀ / θ) * exp (-(ξ * (T - ∫ s in (0)..T, ρ s)))) := by
  rw [tumourVolume, intervalIntegral.integral_sub intervalIntegrable_const hρ,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]

-- The final-size bound `L(T) ≤ L_*`, for `0 < L_* < θ`, holds exactly when the cumulative effect is
-- at least `T + T_R` with `T_R = (1 / ξ) log (log (L_* / θ) / log (L₀ / θ))`.
theorem tumourVolume_final_le_iff (hξ : 0 < ξ) (hθ : 0 < θ) (hL₀ : 0 < L₀) (hL₀θ : L₀ < θ)
    {Lstar : ℝ} (hL : 0 < Lstar) (hLθ : Lstar < θ) (hρ : IntervalIntegrable ρ volume 0 T) :
    tumourVolume ξ θ L₀ ρ T ≤ Lstar ↔
      T + log (log (Lstar / θ) / log (L₀ / θ)) / ξ ≤ ∫ s in (0)..T, ρ s := by
  rw [tumourVolume_final_eq hρ]
  set I := ∫ s in (0)..T, ρ s
  have hc : log (L₀ / θ) < 0 := log_neg (div_pos hL₀ hθ) ((div_lt_one hθ).2 hL₀θ)
  have hl : log (Lstar / θ) < 0 := log_neg (div_pos hL hθ) ((div_lt_one hθ).2 hLθ)
  have hr : 0 < log (Lstar / θ) / log (L₀ / θ) := div_pos_of_neg_of_neg hl hc
  calc θ * exp (log (L₀ / θ) * exp (-(ξ * (T - I)))) ≤ Lstar
      ↔ exp (log (L₀ / θ) * exp (-(ξ * (T - I)))) ≤ Lstar / θ := by
        rw [le_div_iff₀ hθ, mul_comm (exp _) θ]
    _ ↔ log (L₀ / θ) * exp (-(ξ * (T - I))) ≤ log (Lstar / θ) := by
        rw [← le_log_iff_exp_le (div_pos hL hθ)]
    _ ↔ log (Lstar / θ) / log (L₀ / θ) ≤ exp (-(ξ * (T - I))) := by
        rw [div_le_iff_of_neg hc, mul_comm]
    _ ↔ log (log (Lstar / θ) / log (L₀ / θ)) ≤ -(ξ * (T - I)) := by
        rw [log_le_iff_le_exp hr]
    _ ↔ T + log (log (Lstar / θ) / log (L₀ / θ)) / ξ ≤ I := by
        constructor <;> intro h
        · have : log (log (Lstar / θ) / log (L₀ / θ)) / ξ ≤ I - T := by
            rw [div_le_iff₀ hξ]; linarith
          linarith
        · have : log (log (Lstar / θ) / log (L₀ / θ)) / ξ ≤ I - T := by linarith
          rw [div_le_iff₀ hξ] at this
          linarith

-- The final volume `θ exp (log (L₀ / θ) exp (-ξ (T - I)))` is strictly decreasing in the
-- cumulative effect `I`, for `ξ > 0`, `θ > 0` and `0 < L₀ < θ`.
theorem strictAnti_finalVolume (hξ : 0 < ξ) (hθ : 0 < θ) (hL₀ : 0 < L₀) (hL₀θ : L₀ < θ) :
    StrictAnti fun I : ℝ => θ * exp (log (L₀ / θ) * exp (-(ξ * (T - I)))) := by
  have hc : log (L₀ / θ) < 0 := log_neg (div_pos hL₀ hθ) ((div_lt_one hθ).2 hL₀θ)
  intro I J hIJ
  have h1 : -(ξ * (T - I)) < -(ξ * (T - J)) := by nlinarith
  have h2 := exp_lt_exp.2 h1
  have h3 : log (L₀ / θ) * exp (-(ξ * (T - J))) < log (L₀ / θ) * exp (-(ξ * (T - I))) :=
    mul_lt_mul_of_neg_left h2 hc
  exact mul_lt_mul_of_pos_left (exp_lt_exp.2 h3) hθ

end Domains.Biology.Biophysics.MetronomicChemotherapy
