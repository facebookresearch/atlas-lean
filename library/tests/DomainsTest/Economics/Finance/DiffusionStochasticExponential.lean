/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.DiffusionStochasticExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Tests for `Domains.Economics.Finance.DiffusionStochasticExponential` -/

namespace DomainsTest.Economics.Finance.DiffusionStochasticExponential

open MeasureTheory Domains.Economics.Finance.DiffusionStochasticExponential

/-- Brownian motion, `μ = 0` and `σ = 1` on `J = ℝ`, satisfies the Engelbert–Schmidt conditions. -/
example : IsEngelbertSchmidt ⊥ ⊤ (fun _ => 0) (fun _ => 1) := by
  refine ⟨measurable_const, measurable_const, fun _ _ => one_ne_zero, ?_, ?_⟩ <;>
    exact fun a b _ _ => continuous_const.integrableOn_Icc

/-- For `μ = 0` and `σ = 1` the scale density is `1`. -/
theorem scaleDensity_bm (c x : ℝ) : scaleDensity (fun _ => 0) (fun _ => 1) c x = 1 := by
  simp [scaleDensity, MathlibExt.Probability.Diffusion.scaleDensityFrom]

/-- For `μ = 0` and `σ = 1` the scale function is `s(x) = x - c`. -/
theorem scale_bm (c x : ℝ) : scale (fun _ => 0) (fun _ => 1) c x = x - c := by
  simp [scale, scaleDensity_bm]

/-- For Brownian motion on `ℝ`, `s(∞) = ∞`, so the endpoint `∞` is bad. -/
example (c : ℝ) : scaleAtRight ⊥ ⊤ (fun _ => 0) (fun _ => 1) c = ⊤ ∧
    IsBadRight ⊥ ⊤ (fun _ => 0) (fun _ => 1) (fun _ => 1) c := by
  have h : scaleAtRight ⊥ ⊤ (fun _ => 0) (fun _ => 1) c = ⊤ := by
    refine EReal.eq_top_iff_forall_lt _ |>.2 fun y => ?_
    have hmem : y + c + 1 ∈ stateSpace ⊥ ⊤ := by simp [stateSpace]
    have hle : ((scale (fun _ => 0) (fun _ => 1) c (y + c + 1) : ℝ) : EReal) ≤
        scaleAtRight ⊥ ⊤ (fun _ => 0) (fun _ => 1) c :=
      le_iSup₂ (f := fun x (_ : x ∈ stateSpace ⊥ ⊤) =>
        ((scale (fun _ => 0) (fun _ => 1) c x : ℝ) : EReal)) (y + c + 1) hmem
    rw [scale_bm] at hle
    refine lt_of_lt_of_le ?_ hle
    exact_mod_cast (by linarith : y < y + c + 1 - c)
  exact ⟨h, fun hg => absurd hg.1 (by rw [h]; exact lt_irrefl _)⟩

/-- For Brownian motion on `ℝ`, `s(-∞) = -∞`, so the endpoint `-∞` is bad. -/
example (c : ℝ) : scaleAtLeft ⊥ ⊤ (fun _ => 0) (fun _ => 1) c = ⊥ ∧
    IsBadLeft ⊥ ⊤ (fun _ => 0) (fun _ => 1) (fun _ => 1) c := by
  have h : scaleAtLeft ⊥ ⊤ (fun _ => 0) (fun _ => 1) c = ⊥ := by
    refine EReal.eq_bot_iff_forall_lt _ |>.2 fun y => ?_
    have hmem : y + c - 1 ∈ stateSpace ⊥ ⊤ := by simp [stateSpace]
    have hle : scaleAtLeft ⊥ ⊤ (fun _ => 0) (fun _ => 1) c ≤
        ((scale (fun _ => 0) (fun _ => 1) c (y + c - 1) : ℝ) : EReal) :=
      iInf₂_le (f := fun x (_ : x ∈ stateSpace ⊥ ⊤) =>
        ((scale (fun _ => 0) (fun _ => 1) c x : ℝ) : EReal)) (y + c - 1) hmem
    rw [scale_bm] at hle
    refine lt_of_le_of_lt hle ?_
    exact_mod_cast (by linarith : y + c - 1 - c < y)
  exact ⟨h, fun hg => absurd hg.1 (by rw [h]; exact lt_irrefl _)⟩

/-- For `μ = 0` and `σ = 1` on `J = (0, 1)`, `s(1) = 1 - c`. -/
theorem scaleAtRight_unit (c : ℝ) :
    scaleAtRight 0 1 (fun _ => 0) (fun _ => 1) c = ((1 - c : ℝ) : EReal) := by
  apply le_antisymm
  · refine iSup₂_le fun x hx => ?_
    simp only [stateSpace, Set.mem_ofPred_eq] at hx
    have hx1 : x < 1 := by exact_mod_cast hx.2
    rw [scale_bm]
    exact_mod_cast (by linarith : x - c ≤ 1 - c)
  · have ht : Filter.Tendsto (fun x : ℝ => ((x - c : ℝ) : EReal)) (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (nhds ((1 - c : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp
        (((continuous_id.sub continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds)
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hmem : x ∈ stateSpace 0 1 :=
      ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩
    have hle := le_iSup₂ (f := fun x (_ : x ∈ stateSpace 0 1) =>
      ((scale (fun _ => 0) (fun _ => 1) c x : ℝ) : EReal)) x hmem
    rwa [scale_bm] at hle

/-- For `μ = 0`, `σ = 1` and `b = 1` on `J = (0, 1)`, the endpoint `1` is good: `s(1) = 1 - c`
is finite and `(s(1) - s) b² / (ρ σ²) = 1 - y` is integrable near `1`. -/
example (c : ℝ) : IsGoodRight 0 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) c := by
  refine ⟨by rw [scaleAtRight_unit]; exact EReal.coe_lt_top _, 1 / 2,
    ⟨by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2),
      by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)⟩, ?_⟩
  rw [scaleAtRight_unit]
  simp only [EReal.toReal_coe, scale_bm, scaleDensity_bm]
  refine (Continuous.integrableOn_Icc (a := 1 / 2) (b := 1) (by fun_prop)).mono_set ?_
  intro y hy
  exact ⟨hy.1.le, (by exact_mod_cast hy.2 : y < 1).le⟩

/-- With `b = 0` the auxiliary scale density and scale function are `ρ` and `s`. -/
example (μ σ : ℝ → ℝ) (c x : ℝ) : scaleDensityTilde μ σ (fun _ => 0) c x = scaleDensity μ σ c x ∧
    scaleTilde μ σ (fun _ => 0) c x = scale μ σ c x := by
  have h : ∀ y, scaleDensityTilde μ σ (fun _ => 0) c y = scaleDensity μ σ c y := fun y => by
    simp [scaleDensityTilde]
  exact ⟨h x, by simp only [scaleTilde, scale, h]⟩

/-- For `μ = 0`, `σ = 1` and `b = 1`, `ρ̃(x) = e^{-2(x - c)}`. -/
example (c x : ℝ) : scaleDensityTilde (fun _ => 0) (fun _ => 1) (fun _ => 1) c x =
    Real.exp (-(2 * (x - c))) := by
  simp [scaleDensityTilde, scaleDensity_bm, intervalIntegral.integral_const]
  ring_nf

/-- For `μ = 0` and `σ = 1` on `J = (0, 1)`, `s(0) = -c`. -/
theorem scaleAtLeft_unit (c : ℝ) :
    scaleAtLeft 0 1 (fun _ => 0) (fun _ => 1) c = ((0 - c : ℝ) : EReal) := by
  apply le_antisymm
  · have ht : Filter.Tendsto (fun x : ℝ => ((x - c : ℝ) : EReal)) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds ((0 - c : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp
        (((continuous_id.sub continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds)
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hmem : x ∈ stateSpace 0 1 :=
      ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩
    have hle := iInf₂_le (f := fun x (_ : x ∈ stateSpace 0 1) =>
      ((scale (fun _ => 0) (fun _ => 1) c x : ℝ) : EReal)) x hmem
    rwa [scale_bm] at hle
  · refine le_iInf₂ fun x hx => ?_
    simp only [stateSpace, Set.mem_ofPred_eq] at hx
    have hx0 : 0 < x := by exact_mod_cast hx.1
    rw [scale_bm]
    exact_mod_cast (by linarith : 0 - c ≤ x - c)

/-- For `μ = 0`, `σ = 1` and `b = 1` on `J = (0, 1)`, the endpoint `0` is good. -/
example (c : ℝ) : IsGoodLeft 0 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) c := by
  refine ⟨by rw [scaleAtLeft_unit]; exact EReal.bot_lt_coe _, 1 / 2,
    ⟨by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2),
      by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)⟩, ?_⟩
  rw [scaleAtLeft_unit]
  simp only [EReal.toReal_coe, scale_bm, scaleDensity_bm]
  refine (Continuous.integrableOn_Icc (a := 0) (b := 1 / 2) (by fun_prop)).mono_set ?_
  intro y hy
  exact ⟨(by exact_mod_cast hy.1 : (0 : ℝ) < y).le, hy.2.le⟩

/-- A path that stays at a point of `J` never exits: its exit time is `∞`. -/
example {Ω : Type*} (ω : Ω) :
    exitTime 0 1 (fun (_ : NNReal) (_ : Ω) => ((1 / 2 : ℝ) : EReal)) ω = ⊤ := by
  have h : ((1 / 2 : ℝ) : EReal) ∈ Set.Ioo (0 : EReal) 1 :=
    ⟨by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2),
      by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)⟩
  simp only [exitTime, hittingAfter_def]
  exact ite_eq_right fun ⟨_, _, hj⟩ => hj h

/-- A path that starts outside `J` exits at time `0`. -/
example {Ω : Type*} (ω : Ω) :
    exitTime 0 1 (fun (_ : NNReal) (_ : Ω) => (2 : EReal)) ω = 0 := by
  have h : (2 : EReal) ∉ Set.Ioo (0 : EReal) 1 := fun h => by
    have := h.2
    exact absurd (by exact_mod_cast this : (2 : ℝ) < 1) (by norm_num)
  have hs : {i : NNReal | 0 ≤ i ∧ (2 : EReal) ∈ (Set.Ioo (0 : EReal) 1)ᶜ} = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨zero_le, h⟩
  simp only [exitTime, hittingAfter_def]
  rw [ite_eq_left ⟨0, le_rfl, h⟩, hs]
  exact_mod_cast (csInf_univ : sInf (Set.univ : Set NNReal) = ⊥)

/-- With `b = 0` the integral of `b²(Y)` vanishes. -/
example {Ω : Type*} (Y : NNReal → Ω → EReal) (ω : Ω) (t : NNReal) :
    sqIntegral (fun _ => 0) Y ω t = 0 := by
  simp [sqIntegral]

end DomainsTest.Economics.Finance.DiffusionStochasticExponential
