/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.UniversalCloneSize
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Power-law tail of the limiting clone size law

For death rate `0 ≤ β < 1` and growth exponent `δ ≥ 0`, with `γ = δ / (1 - β)`,
the large-time limit `limitMass β δ k = lim_{t → ∞} (a_t / n_t) P(Y_t = k)`
(`tendsto_clonePmf`) satisfies
`k^{γ + 1} · limitMass β δ k → Γ(1 + γ) / (1 - β)^γ` as `k → ∞`.

The proof substitutes `w = (e^{λx} - 1) / (e^{λx} - β)` with `λ = 1 - β` in the
integral defining `limitMass`, giving a Beta-type integral over `(0, 1)`, then
scales `t = k (1 - w)` and applies dominated convergence; the limit is Euler's
integral for `Γ(1 + γ)`.

## References

* M. D. Nicholson, T. Antal, *Universal asymptotic clone size distribution for general population
  growth*, Bull. Math. Biol. 78 (2016) 2243–2276, <https://doi.org/10.1007/s11538-016-0221-x>;
  numbering from arXiv:1604.04936v2: Definition 1, Theorem 2, Corollaries 1 and 3, and
  Appendix D.
-/

@[expose] public section

open Real Filter Topology MeasureTheory Set
open Domains.Biology.CancerGenomics.UniversalCloneSize
open MathlibExt.Probability.LinearBirthDeath

namespace Domains.Biology.CancerGenomics.UniversalCloneSizeTendstoRpowMulLimitMass

/-- For `β < 1`, the ratio map `x ↦ (e^{λx} - 1) / (e^{λx} - β)` with `λ = 1 - β`
sends `(0, ∞)` bijectively onto `(0, 1)`. Its derivative times the `w`-integrand at
`subW β x` is `prob 1 β x (n + 1) * exp (-δ x)`, the integrand that defines
`limitMass β δ (n + 1)`. -/
private noncomputable def subW (β : ℝ) (x : ℝ) : ℝ :=
  (exp ((1 - β) * x) - 1) / (exp ((1 - β) * x) - β)

/-- Derivative of `subW`: `λ² e^{λx} / (e^{λx} - β)²`. -/
private noncomputable def subWDeriv (β : ℝ) (x : ℝ) : ℝ :=
  (1 - β) ^ 2 * exp ((1 - β) * x) / (exp ((1 - β) * x) - β) ^ 2

/-- The `w`-integrand for the clone size limit: `w^n (1 - w)^γ (1 - βw)^{-γ}`
with `γ = δ / (1 - β)`. -/
noncomputable def wInt (β δ : ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  w ^ n * ((1 - w) ^ (δ / (1 - β)) * (1 - β * w) ^ (-(δ / (1 - β))))

/-- The `t`-integrand after scaling `t = (n+1)(1 - w)`. -/
private noncomputable def tInt (β δ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (1 - t / ((n + 1 : ℕ) : ℝ)) ^ n *
    (t ^ (δ / (1 - β)) * (1 - β * (1 - t / ((n + 1 : ℕ) : ℝ))) ^ (-(δ / (1 - β))))

/-- Dominating function for the scaled integrals: `λ^{-γ} t^γ e^{-t/2}`. -/
private noncomputable def seqB (β δ : ℝ) (t : ℝ) : ℝ :=
  (1 - β) ^ (-(δ / (1 - β))) * (t ^ (δ / (1 - β)) * exp (-t / 2))

/-- Pointwise limit of the scaled integrands: `e^{-t} t^γ λ^{-γ}`. -/
private noncomputable def seqF (β δ : ℝ) (t : ℝ) : ℝ :=
  exp (-t) * (t ^ (δ / (1 - β)) * (1 - β) ^ (-(δ / (1 - β))))

private lemma exp_one_lt {β : ℝ} (hβ : β < 1) {x : ℝ} (hx : 0 < x) :
    1 < exp ((1 - β) * x) := by
  have h := add_one_le_exp ((1 - β) * x)
  have hpos : (0 : ℝ) < (1 - β) * x := mul_pos (by linarith) hx
  linarith

private lemma hasDerivAt_subW {β : ℝ} (hβ : β < 1) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (subW β) (subWDeriv β x) x := by
  have hE1 : (1 : ℝ) ≤ exp ((1 - β) * x) := by
    have h := add_one_le_exp ((1 - β) * x)
    have hpos : (0 : ℝ) ≤ (1 - β) * x := mul_nonneg (by linarith) hx
    linarith
  have hEβ : exp ((1 - β) * x) - β ≠ 0 := by
    have hlam : (0 : ℝ) < 1 - β := by linarith
    exact ne_of_gt (by linarith)
  have hE : HasDerivAt (fun x : ℝ => exp ((1 - β) * x))
      (exp ((1 - β) * x) * (1 - β)) x := by
    simpa using ((hasDerivAt_id' x).const_mul (1 - β)).exp
  unfold subW subWDeriv
  exact ((hE.sub_const 1).div (hE.sub_const β) hEβ).congr_deriv (by field_simp; ring)

private lemma injOn_subW {β : ℝ} (hβ : β < 1) :
    InjOn (subW β) (Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ h
  have hlam : (0 : ℝ) < 1 - β := by linarith
  have hE₁ : (1 : ℝ) < exp ((1 - β) * x₁) := exp_one_lt hβ hx₁
  have hE₂ : (1 : ℝ) < exp ((1 - β) * x₂) := exp_one_lt hβ hx₂
  have hβ₁ : exp ((1 - β) * x₁) - β ≠ 0 := ne_of_gt (by linarith)
  have hβ₂ : exp ((1 - β) * x₂) - β ≠ 0 := ne_of_gt (by linarith)
  unfold subW at h
  rw [div_eq_div_iff hβ₁ hβ₂] at h
  have hEE : exp ((1 - β) * x₁) * (1 - β) = exp ((1 - β) * x₂) * (1 - β) := by
    linear_combination h
  have hE : exp ((1 - β) * x₁) = exp ((1 - β) * x₂) := mul_right_cancel₀ hlam.ne' hEE
  have hx : (1 - β) * x₁ = (1 - β) * x₂ := by
    have hlog := congrArg log hE
    rwa [log_exp, log_exp] at hlog
  exact mul_left_cancel₀ hlam.ne' hx

private lemma image_subW {β : ℝ} (hβ : β < 1) :
    subW β '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  have hlam : (0 : ℝ) < 1 - β := by linarith
  have hlamn : (1 : ℝ) - β ≠ 0 := ne_of_gt hlam
  ext y
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hE1 : (1 : ℝ) < exp ((1 - β) * x) := exp_one_lt hβ hx
    have hEβ : (0 : ℝ) < exp ((1 - β) * x) - β := by linarith
    unfold subW
    constructor
    · exact div_pos (by linarith) hEβ
    · rw [div_lt_one hEβ]
      linarith
  · intro hy
    have hy1 : (0 : ℝ) < 1 - y := by linarith [hy.2]
    have h1y : (1 : ℝ) - y ≠ 0 := ne_of_gt hy1
    have h1 : (0 : ℝ) < 1 - β * y := by
      have hby : β * y ≤ y := by
        calc β * y ≤ 1 * y := mul_le_mul_of_nonneg_right hβ.le hy.1.le
          _ = y := one_mul y
      linarith [hy.2]
    have hu : (0 : ℝ) < (1 - β * y) / (1 - y) := div_pos h1 hy1
    have hu1 : (1 : ℝ) < (1 - β * y) / (1 - y) := by
      have heq : y * (1 - β) = y - β * y := by ring
      have h := mul_pos hy.1 hlam
      rw [heq] at h
      rw [lt_div_iff₀ hy1]
      linarith
    refine ⟨log ((1 - β * y) / (1 - y)) / (1 - β), div_pos (log_pos hu1) hlam, ?_⟩
    have hE : exp ((1 - β) * (log ((1 - β * y) / (1 - y)) / (1 - β))) =
        (1 - β * y) / (1 - y) := by
      have harg : (1 - β) * (log ((1 - β * y) / (1 - y)) / (1 - β)) =
          log ((1 - β * y) / (1 - y)) := by
        field_simp
      rw [harg, exp_log hu]
    have e1 : (1 - β * y) / (1 - y) - 1 = y * (1 - β) / (1 - y) := by
      field_simp
      ring
    have e2 : (1 - β * y) / (1 - y) - β = (1 - β) / (1 - y) := by
      field_simp
      ring
    unfold subW
    rw [hE, e1, e2]
    field_simp

private lemma rpow_combine {β δ x : ℝ} (hβ : β < 1)
    (hEβ : (0 : ℝ) < exp ((1 - β) * x) - β) :
    ((1 - β) / (exp ((1 - β) * x) - β)) ^ (δ / (1 - β)) *
      ((1 - β) * exp ((1 - β) * x) / (exp ((1 - β) * x) - β)) ^ (-(δ / (1 - β))) =
      exp (-δ * x) := by
  have hlam : (0 : ℝ) < 1 - β := by linarith
  have hE : (0 : ℝ) < exp ((1 - β) * x) := exp_pos _
  have hA : (0 : ℝ) ≤ (1 - β) / (exp ((1 - β) * x) - β) := div_nonneg hlam.le hEβ.le
  have hB : (0 : ℝ) ≤ (1 - β) * exp ((1 - β) * x) / (exp ((1 - β) * x) - β) :=
    div_nonneg (mul_nonneg hlam.le hE.le) hEβ.le
  have hlamn : (1 : ℝ) - β ≠ 0 := ne_of_gt hlam
  have hEβn : exp ((1 - β) * x) - β ≠ 0 := ne_of_gt hEβ
  have hEn : exp ((1 - β) * x) ≠ 0 := ne_of_gt hE
  have hBn : (1 - β) * exp ((1 - β) * x) / (exp ((1 - β) * x) - β) ≠ 0 :=
    ne_of_gt (div_pos (mul_pos hlam hE) hEβ)
  have hAB : (1 - β) / (exp ((1 - β) * x) - β) /
      ((1 - β) * exp ((1 - β) * x) / (exp ((1 - β) * x) - β)) =
      (exp ((1 - β) * x))⁻¹ := by
    field_simp
  rw [Real.rpow_neg hB, ← div_eq_mul_inv, ← Real.div_rpow hA hB, hAB,
    Real.inv_rpow hE.le, ← Real.rpow_neg hE.le, ← Real.exp_mul]
  congr 1
  have h2 : (1 - β) * (δ / (1 - β)) = δ := by
    rw [mul_comm (1 - β) (δ / (1 - β))]
    exact div_mul_cancel₀ δ hlamn
  calc ((1 - β) * x) * (-(δ / (1 - β))) = -x * ((1 - β) * (δ / (1 - β))) := by ring
    _ = -x * δ := by rw [h2]
    _ = -δ * x := by ring

/-- For `β < 1`, real `δ` and natural `n`, `limitMass β δ (n + 1)` is the integral of
`wInt β δ n` over `(0, 1)`, with nonintegrable functions assigned integral zero. -/
lemma limitMass_eq_wInt (β δ : ℝ) (hβ : β < 1) (n : ℕ) :
    limitMass β δ (n + 1) = ∫ w in Ioo (0 : ℝ) 1, wInt β δ n w := by
  have hlam : (0 : ℝ) < 1 - β := by linarith
  have hne : (1 : ℝ) ≠ β := ne_of_gt hβ
  have key := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f := subW β)
    (f' := subWDeriv β) measurableSet_Ioi
    (fun x hx => (hasDerivAt_subW hβ x (le_of_lt hx)).hasDerivWithinAt)
    (injOn_subW hβ) (wInt β δ n)
  rw [image_subW hβ] at key
  unfold limitMass
  rw [key]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := hx
  have hE1 : (1 : ℝ) < exp ((1 - β) * x) := exp_one_lt hβ hx0
  have hEβ : (0 : ℝ) < exp ((1 - β) * x) - β := by linarith
  have hEβn : exp ((1 - β) * x) - β ≠ 0 := ne_of_gt hEβ
  have hE : (0 : ℝ) < exp ((1 - β) * x) := exp_pos _
  have hder : |subWDeriv β x| =
      (1 - β) ^ 2 * exp ((1 - β) * x) / (exp ((1 - β) * x) - β) ^ 2 := by
    unfold subWDeriv
    exact abs_of_pos (div_pos (mul_pos (pow_pos hlam 2) hE) (pow_pos hEβ 2))
  have e1 : 1 - subW β x = (1 - β) / (exp ((1 - β) * x) - β) := by
    unfold subW
    field_simp
    ring
  have e2 : 1 - β * subW β x =
      (1 - β) * exp ((1 - β) * x) / (exp ((1 - β) * x) - β) := by
    unfold subW
    field_simp
    ring
  have g1 : 1 - (exp ((1 - β) * x) - 1) / (exp ((1 - β) * x) - β) =
      (1 - β) / (exp ((1 - β) * x) - β) := by
    field_simp
    ring
  have g2 : 1 - β * (exp ((1 - β) * x) - 1) / (exp ((1 - β) * x) - β) =
      (1 - β) * exp ((1 - β) * x) / (exp ((1 - β) * x) - β) := by
    field_simp
    ring
  have hprob : prob 1 β x (n + 1) =
      ((1 - β) * exp ((1 - β) * x) / (exp ((1 - β) * x) - β)) *
        ((1 - β) / (exp ((1 - β) * x) - β)) *
        (((exp ((1 - β) * x) - 1) / (exp ((1 - β) * x) - β)) ^ n) := by
    simp only [prob, extinctionProb, geomRatio, hne, ↓reduceIte, one_mul, g1, g2]
  rw [hder, hprob]
  simp only [smul_eq_mul]
  unfold wInt
  rw [e1, e2]
  unfold subW
  rw [rpow_combine hβ hEβ]
  generalize ((exp ((1 - β) * x) - 1) / (exp ((1 - β) * x) - β)) ^ n = P
  field_simp

private lemma rpow_mul_limitMass_eq (β δ : ℝ) (hβ : β < 1) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ (δ / (1 - β) + 1) * limitMass β δ (n + 1) =
      ∫ t in Ioo (0 : ℝ) ((n + 1 : ℕ) : ℝ), tInt β δ n t := by
  have hk0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hkn : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk0
  have hφ : ∀ w ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun w : ℝ => ((n + 1 : ℕ) : ℝ) * (1 - w)) (-((n + 1 : ℕ) : ℝ))
        (Ioo 0 1) w := by
    intro w _
    refine HasDerivAt.hasDerivWithinAt ?_
    have h := (((hasDerivAt_id' w).const_sub 1).const_mul ((n + 1 : ℕ) : ℝ))
    refine h.congr_deriv ?_
    ring
  have hInj : InjOn (fun w : ℝ => ((n + 1 : ℕ) : ℝ) * (1 - w)) (Ioo (0 : ℝ) 1) := by
    intro w₁ _ w₂ _ h
    simp only at h
    have h2 : 1 - w₁ = 1 - w₂ := mul_left_cancel₀ hkn h
    linarith
  have hImage : (fun w : ℝ => ((n + 1 : ℕ) : ℝ) * (1 - w)) '' Ioo (0 : ℝ) 1 =
      Ioo (0 : ℝ) ((n + 1 : ℕ) : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨w, hw, rfl⟩
      constructor
      · exact mul_pos hk0 (by linarith [hw.2])
      · have hlt : (1 : ℝ) - w < 1 := by linarith [hw.1]
        have h := mul_lt_mul_of_pos_left hlt hk0
        rwa [mul_one] at h
    · intro ht
      refine ⟨1 - t / ((n + 1 : ℕ) : ℝ), ⟨?_, ?_⟩, ?_⟩
      · rw [sub_pos, div_lt_one hk0]
        exact ht.2
      · rw [sub_lt_self_iff]
        exact div_pos ht.1 hk0
      · field_simp
        ring
  have key := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := fun w : ℝ => ((n + 1 : ℕ) : ℝ) * (1 - w))
    (f' := fun _ : ℝ => -((n + 1 : ℕ) : ℝ)) measurableSet_Ioo hφ hInj (tInt β δ n)
  rw [hImage] at key
  have habs : |-((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
    rw [abs_neg, abs_of_pos hk0]
  simp only [habs] at key
  have key' : (∫ t in Ioo (0 : ℝ) ((n + 1 : ℕ) : ℝ), tInt β δ n t) =
      ∫ w in Ioo (0 : ℝ) 1, ((n + 1 : ℕ) : ℝ) * tInt β δ n (((n + 1 : ℕ) : ℝ) * (1 - w)) := by
    rw [key]
    refine integral_congr_ae ?_
    filter_upwards with w
    exact smul_eq_mul _ _
  rw [limitMass_eq_wInt β δ hβ n]
  have hkk : ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (δ / (1 - β)) =
      ((n + 1 : ℕ) : ℝ) ^ (δ / (1 - β) + 1) := by
    calc ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (δ / (1 - β))
        = ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (δ / (1 - β)) := by
          rw [rpow_one (((n + 1 : ℕ) : ℝ))]
      _ = ((n + 1 : ℕ) : ℝ) ^ (1 + δ / (1 - β)) := by rw [rpow_add hk0]
      _ = ((n + 1 : ℕ) : ℝ) ^ (δ / (1 - β) + 1) := by congr 1; ring
  have hpt : ∀ w ∈ Ioo (0 : ℝ) 1,
      ((n + 1 : ℕ) : ℝ) ^ (δ / (1 - β) + 1) * wInt β δ n w =
        ((n + 1 : ℕ) : ℝ) * tInt β δ n (((n + 1 : ℕ) : ℝ) * (1 - w)) := by
    intro w hw
    have hw0 : (0 : ℝ) < w := hw.1
    have hw1 : w < 1 := hw.2
    have h1 : (1 : ℝ) - ((n + 1 : ℕ) : ℝ) * (1 - w) / ((n + 1 : ℕ) : ℝ) = w := by
      field_simp
      ring
    have h2 : (((n + 1 : ℕ) : ℝ) * (1 - w)) ^ (δ / (1 - β)) =
        ((n + 1 : ℕ) : ℝ) ^ (δ / (1 - β)) * (1 - w) ^ (δ / (1 - β)) :=
      mul_rpow hk0.le (by linarith : (0 : ℝ) ≤ 1 - w)
    have h3 : 1 - β * (1 - ((n + 1 : ℕ) : ℝ) * (1 - w) / ((n + 1 : ℕ) : ℝ)) =
        1 - β * w := by
      rw [h1]
    unfold tInt wInt
    rw [h3, h1, h2]
    have hrr : ((n + 1 : ℕ) : ℝ) *
        (w ^ n * ((((n + 1 : ℕ) : ℝ) ^ (δ / (1 - β)) * (1 - w) ^ (δ / (1 - β))) *
          (1 - β * w) ^ (-(δ / (1 - β))))) =
        (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (δ / (1 - β))) *
          (w ^ n * ((1 - w) ^ (δ / (1 - β)) * (1 - β * w) ^ (-(δ / (1 - β))))) := by
      ring
    rw [hrr, hkk]
  rw [key', ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  exact hpt w hw

private lemma tendsto_seqIntegral (β δ : ℝ) (hδ : 0 ≤ δ) (hβ0 : 0 ≤ β) (hβ : β < 1) :
    Tendsto (fun n : ℕ => ∫ t in Ioi (0 : ℝ),
        (Ioo 0 ((n + 1 : ℕ) : ℝ)).indicator (tInt β δ n) t)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), seqF β δ t)) := by
  have hlam : (0 : ℝ) < 1 - β := by linarith
  have hγ : (0 : ℝ) ≤ δ / (1 - β) := div_nonneg hδ hlam.le
  have hmeas : ∀ᶠ n : ℕ in atTop,
      AEStronglyMeasurable ((Ioo 0 ((n + 1 : ℕ) : ℝ)).indicator (tInt β δ n))
        (volume.restrict (Ioi 0)) := by
    refine Eventually.of_forall fun n => ?_
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioo
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hk0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hpos : ∀ t ∈ Ioi (0 : ℝ), (0 : ℝ) < 1 - β * (1 - t / ((n + 1 : ℕ) : ℝ)) := by
      intro t ht
      have hkn : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk0
      have hbt : (0 : ℝ) ≤ β * t / ((n + 1 : ℕ) : ℝ) :=
        div_nonneg (mul_nonneg hβ0 ht.le) hk0.le
      have heq : (1 : ℝ) - β * (1 - t / ((n + 1 : ℕ) : ℝ)) =
          (1 - β) + β * t / ((n + 1 : ℕ) : ℝ) := by
        field_simp
        ring
      rw [heq]
      linarith
    unfold tInt
    refine ContinuousOn.mul ?_ (ContinuousOn.mul ?_ ?_)
    · exact (continuousOn_const.sub (continuousOn_id.div_const _)).pow n
    · exact continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt ht))
    · refine ContinuousOn.rpow_const ?_ (fun t ht => Or.inl (ne_of_gt (hpos t ht)))
      exact continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.div_const _)))
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ‖(Ioo 0 ((n + 1 : ℕ) : ℝ)).indicator (tInt β δ n) t‖ ≤ seqB β δ t := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hk0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hkn : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk0
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    by_cases hmem : t ∈ Ioo 0 ((n + 1 : ℕ) : ℝ)
    · rw [Set.indicator_of_mem hmem]
      have ht0 : (0 : ℝ) < t := ht
      have htk : t < ((n + 1 : ℕ) : ℝ) := hmem.2
      have htk0 : (0 : ℝ) ≤ 1 - t / ((n + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg, div_le_one hk0]
        exact htk.le
      have hbase : (1 : ℝ) - t / ((n + 1 : ℕ) : ℝ) ≤ exp (-t / ((n + 1 : ℕ) : ℝ)) := by
        have h := add_one_le_exp (-t / ((n + 1 : ℕ) : ℝ))
        have heq : (-t / ((n + 1 : ℕ) : ℝ) : ℝ) + 1 = 1 - t / ((n + 1 : ℕ) : ℝ) := by
          ring
        rw [heq] at h
        exact h
      have hpow : (1 - t / ((n + 1 : ℕ) : ℝ)) ^ n ≤
          (exp (-t / ((n + 1 : ℕ) : ℝ))) ^ n :=
        pow_le_pow_left₀ htk0 hbase n
      have hexp : (exp (-t / ((n + 1 : ℕ) : ℝ))) ^ n =
          exp (-t * (n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
        rw [← exp_nat_mul]
        congr 1
        field_simp
      have hnk : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hk0]
        have hkk : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by simp
        rw [hkk]
        linarith
      have hfin : -t * (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ -t / 2 := by
        have hle : (1 / 2 : ℝ) * t ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) * t :=
          mul_le_mul_of_nonneg_right hnk ht0.le
        have heq1 : -t * (n : ℝ) / ((n + 1 : ℕ) : ℝ) =
            -((n : ℝ) / ((n + 1 : ℕ) : ℝ) * t) := by ring
        have heq2 : -t / 2 = -((1 / 2 : ℝ) * t) := by ring
        rw [heq1, heq2]
        linarith
      have e1 : (1 - t / ((n + 1 : ℕ) : ℝ)) ^ n ≤ exp (-t / 2) := by
        calc (1 - t / ((n + 1 : ℕ) : ℝ)) ^ n ≤ (exp (-t / ((n + 1 : ℕ) : ℝ))) ^ n := hpow
          _ = exp (-t * (n : ℝ) / ((n + 1 : ℕ) : ℝ)) := hexp
          _ ≤ exp (-t / 2) := exp_le_exp.mpr hfin
      have hle : (1 : ℝ) - β ≤ 1 - β * (1 - t / ((n + 1 : ℕ) : ℝ)) := by
        have hbt : (0 : ℝ) ≤ β * t / ((n + 1 : ℕ) : ℝ) :=
          div_nonneg (mul_nonneg hβ0 ht0.le) hk0.le
        have heq : (1 : ℝ) - β * (1 - t / ((n + 1 : ℕ) : ℝ)) =
            (1 - β) + β * t / ((n + 1 : ℕ) : ℝ) := by
          field_simp
          ring
        rw [heq]
        linarith
      have hneg : -(δ / (1 - β)) ≤ 0 := neg_nonpos.mpr hγ
      have e2 : (1 - β * (1 - t / ((n + 1 : ℕ) : ℝ))) ^ (-(δ / (1 - β))) ≤
          (1 - β) ^ (-(δ / (1 - β))) :=
        Real.rpow_le_rpow_of_nonpos hlam hle hneg
      have hFnn : (0 : ℝ) ≤ t ^ (δ / (1 - β)) := rpow_nonneg ht0.le _
      have h1nn : (0 : ℝ) ≤ (1 - t / ((n + 1 : ℕ) : ℝ)) ^ n := pow_nonneg htk0 n
      have h2nn : (0 : ℝ) ≤ (1 - β * (1 - t / ((n + 1 : ℕ) : ℝ))) ^ (-(δ / (1 - β))) :=
        rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 - β * (1 - t / ((n + 1 : ℕ) : ℝ))) _
      have henn : (0 : ℝ) ≤ exp (-t / 2) := (exp_pos _).le
      have hlnn : (0 : ℝ) ≤ (1 - β) ^ (-(δ / (1 - β))) := rpow_nonneg hlam.le _
      have hnn : (0 : ℝ) ≤ tInt β δ n t := by
        unfold tInt
        exact mul_nonneg h1nn (mul_nonneg hFnn h2nn)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      unfold tInt seqB
      calc (1 - t / ((n + 1 : ℕ) : ℝ)) ^ n *
            (t ^ (δ / (1 - β)) * (1 - β * (1 - t / ((n + 1 : ℕ) : ℝ))) ^ (-(δ / (1 - β))))
          = ((1 - t / ((n + 1 : ℕ) : ℝ)) ^ n *
              (1 - β * (1 - t / ((n + 1 : ℕ) : ℝ))) ^ (-(δ / (1 - β)))) *
              t ^ (δ / (1 - β)) := by ring
        _ ≤ (exp (-t / 2) * (1 - β) ^ (-(δ / (1 - β)))) * t ^ (δ / (1 - β)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul e1 e2 h2nn henn) hFnn
        _ = (1 - β) ^ (-(δ / (1 - β))) * (t ^ (δ / (1 - β)) * exp (-t / 2)) := by ring
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      unfold seqB
      exact mul_nonneg (rpow_nonneg hlam.le _)
        (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)
  have hBint : Integrable (seqB β δ) (volume.restrict (Ioi 0)) := by
    have hBeq : seqB β δ = fun t : ℝ =>
        (1 - β) ^ (-(δ / (1 - β))) * (t ^ (δ / (1 - β)) * exp (-(1 / 2) * t ^ (1 : ℝ))) := by
      unfold seqB
      funext t
      rw [rpow_one]
      have heq : (-t / 2 : ℝ) = -(1 / 2) * t := by ring
      rw [heq]
    rw [hBeq]
    change IntegrableOn _ (Ioi 0) volume
    exact (integrableOn_rpow_mul_exp_neg_mul_rpow
      (show (-1 : ℝ) < δ / (1 - β) from by linarith [hγ])
      (show (0 : ℝ) < 1 from one_pos) (show (0 : ℝ) < 1 / 2 from by norm_num)).const_mul _
  have hlim : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      Tendsto (fun n : ℕ => (Ioo 0 ((n + 1 : ℕ) : ℝ)).indicator (tInt β δ n) t)
        atTop (𝓝 (seqF β δ t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hev : ∀ᶠ n : ℕ in atTop, t ∈ Ioo 0 ((n + 1 : ℕ) : ℝ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt t
      filter_upwards [eventually_ge_atTop N] with n hn
      refine ⟨ht0, ?_⟩
      have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
      linarith
    have htk : Tendsto (fun n : ℕ => t / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using h
    have hden : Tendsto (fun n : ℕ => (1 : ℝ) - t / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub htk
    have hnum : Tendsto (fun n : ℕ => (1 - t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) atTop
        (𝓝 (exp (-t))) := by
      have h := (Real.tendsto_one_add_div_pow_exp (-t)).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, sub_eq_add_neg, neg_div] using h
    have hne : ∀ᶠ n : ℕ in atTop, (1 : ℝ) - t / ((n + 1 : ℕ) : ℝ) ≠ 0 :=
      hden.eventually_ne one_ne_zero
    have h1 : Tendsto (fun n : ℕ => (1 - t / ((n + 1 : ℕ) : ℝ)) ^ n) atTop
        (𝓝 (exp (-t))) := by
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      refine Filter.Tendsto.congr' ?_ hdiv
      filter_upwards [hne] with n hn
      change (1 - t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) / (1 - t / ((n + 1 : ℕ) : ℝ)) = _
      rw [pow_succ', mul_div_cancel_left₀ _ hn]
    have hinner : Tendsto (fun n : ℕ => 1 - β * (1 - t / ((n + 1 : ℕ) : ℝ))) atTop
        (𝓝 (1 - β)) := by
      simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hden))
    have h2 : Tendsto
        (fun n : ℕ => (1 - β * (1 - t / ((n + 1 : ℕ) : ℝ))) ^ (-(δ / (1 - β))))
        atTop (𝓝 ((1 - β) ^ (-(δ / (1 - β))))) :=
      hinner.rpow_const (Or.inl hlam.ne')
    unfold seqF
    refine Filter.Tendsto.congr' ?_ (h1.mul (tendsto_const_nhds.mul h2))
    exact hev.mono fun n hn => (Set.indicator_of_mem hn (tInt β δ n)).symm
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence (seqB β δ) hmeas
    hbound hBint hlim

/-- **Power-law tail of the limiting clone size law.** For death rate `0 ≤ β < 1` and growth
exponent `δ ≥ 0`, with `γ = δ / (1 - β)`, the large-time limit
`limitMass β δ k = lim_{t → ∞} (a_t / n_t) P(Y_t = k)` (`tendsto_clonePmf`) satisfies
`k^{γ + 1} · limitMass β δ k → Γ(1 + γ) / (1 - β)^γ` as `k → ∞`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Corollary 3. -/
public theorem tendsto_rpow_mul_limitMass {β δ : ℝ} (hδ : 0 ≤ δ) (hβ0 : 0 ≤ β)
    (hβ : β < 1) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ (δ / (1 - β) + 1) * limitMass β δ k) atTop
      (𝓝 (Gamma (1 + δ / (1 - β)) / (1 - β) ^ (δ / (1 - β)))) := by
  have hlam : (0 : ℝ) < 1 - β := by linarith
  have hDCT := tendsto_seqIntegral β δ hδ hβ0 hβ
  have hLHS : (fun n : ℕ => ∫ t in Ioi (0 : ℝ),
        (Ioo 0 ((n + 1 : ℕ) : ℝ)).indicator (tInt β δ n) t)
      = fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (δ / (1 - β) + 1) * limitMass β δ (n + 1) := by
    funext n
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo]
    have hinter : Ioi (0 : ℝ) ∩ Ioo 0 ((n + 1 : ℕ) : ℝ) = Ioo 0 ((n + 1 : ℕ) : ℝ) := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      tauto
    rw [hinter]
    exact (rpow_mul_limitMass_eq β δ hβ n).symm
  have hRHS : (∫ t in Ioi (0 : ℝ), seqF β δ t)
      = Gamma (1 + δ / (1 - β)) / (1 - β) ^ (δ / (1 - β)) := by
    have hγ1 : (0 : ℝ) < δ / (1 - β) + 1 := by
      have hγ : (0 : ℝ) ≤ δ / (1 - β) := div_nonneg hδ hlam.le
      linarith
    have hG := Real.Gamma_eq_integral (s := δ / (1 - β) + 1) hγ1
    have hcong : seqF β δ = fun t : ℝ =>
        (1 - β) ^ (-(δ / (1 - β))) * (exp (-t) * t ^ (δ / (1 - β) + 1 - 1)) := by
      unfold seqF
      funext t
      have hexp : δ / (1 - β) + 1 - 1 = δ / (1 - β) := by ring
      rw [hexp]
      ring
    rw [hcong]
    simp only []
    rw [integral_const_mul, ← hG, add_comm (1 : ℝ) _,
      div_eq_mul_inv (Gamma (δ / (1 - β) + 1)) ((1 - β) ^ (δ / (1 - β))),
      ← Real.rpow_neg hlam.le]
    ring
  rw [hLHS, hRHS] at hDCT
  rw [← tendsto_add_atTop_iff_nat 1]
  exact hDCT

end Domains.Biology.CancerGenomics.UniversalCloneSizeTendstoRpowMulLimitMass
