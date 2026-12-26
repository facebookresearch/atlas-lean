/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing periods by reflection

Differentiate the full-turn integral with respect to amplitude. Integrating the derivative
of the product of a cosine and an auxiliary function gives a weighted form of this derivative.
Reflection about the midpoint of the turn then gives a strict inequality by comparing the
auxiliary expression at opposite arguments.
-/

open Filter MeasureTheory Real Set
open scoped Topology

namespace MathlibExt.Dynamics.EquivariantPeriod

private lemma amplitude_derivative {G G' s : ℝ → ℝ} (hg : ∀ u, HasDerivAt G (G' u) u)
    (hc : Continuous G') (hs : Continuous s) (A : ℝ) :
    HasDerivAt (fun a => ∫ θ in (0 : ℝ)..2 * π, G (a * s θ))
      (∫ θ in (0 : ℝ)..2 * π, s θ * G' (A * s θ)) A := by
  let F := fun a θ => G (a * s θ)
  let F' := fun a θ => s θ * G' (a * s θ)
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hF (a : ℝ) : Continuous (F a) := hG.comp (continuous_const.mul hs)
  have hF' : Continuous (F' A) := hs.mul (hc.comp (continuous_const.mul hs))
  -- The derivative has a single bound on a compact rectangle about the amplitude.
  have hprod : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) :=
    (hs.comp continuous_snd).mul (hc.comp (continuous_fst.mul (hs.comp continuous_snd)))
  have hK : Icc (A - 1) (A + 1) ∈ 𝓝 A := Icc_mem_nhds (sub_lt_self _ one_pos) (lt_add_one _)
  have hcompact : IsCompact (Icc (A - 1) (A + 1) ×ˢ uIcc (0 : ℝ) (2 * π)) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hprod.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := 0) (b := 2 * π) (μ := volume) (F := F) (F' := F') (bound := fun _ => M)
    hK (Eventually.of_forall fun a => (hF a).aestronglyMeasurable)
    ((hF A).intervalIntegrable _ _) hF'.aestronglyMeasurable
    (Eventually.of_forall fun θ hθ x hx => hM (x, θ) ⟨hx, uIoc_subset_uIcc hθ⟩)
    (continuous_const.intervalIntegrable _ _) ?_).2
  refine Eventually.of_forall fun θ _ x _ => ?_
  refine ((hg (x * s θ)).comp x ((hasDerivAt_id' x).mul_const (s θ))).congr_deriv ?_
  dsimp only [F']
  ring

private lemma weighted_derivative {k : ℕ} (hk : 0 < k) {b A : ℝ} {G' P D : ℝ → ℝ}
    (hc : Continuous G') (hp : ∀ u, HasDerivAt P (b * u * G' u) u)
    (hd : ∀ u, D u = P u + u * (b * u * G' u)) (hD : Continuous D) :
    b * A ^ 2 * (∫ θ in (0 : ℝ)..2 * π, sin (k * θ) * G' (A * sin (k * θ))) =
      ∫ θ in (0 : ℝ)..2 * π, sin (k * θ) * D (A * sin (k * θ)) := by
  let s := fun θ : ℝ => sin (k * θ)
  let c := fun θ : ℝ => cos (k * θ)
  let F := fun θ => s θ * G' (A * s θ)
  let Q := fun θ => s θ * D (A * s θ)
  have hs : Continuous s := continuous_sin.comp (continuous_const.mul continuous_id)
  have hF : Continuous F := hs.mul (hc.comp (continuous_const.mul hs))
  have hQ : Continuous Q := hs.mul (hD.comp (continuous_const.mul hs))
  have haux (θ : ℝ) : HasDerivAt (fun t => c t * P (A * s t))
      (k * (b * A ^ 2 * F θ - Q θ)) θ := by
    have ht : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) θ := by
      simpa using (hasDerivAt_id' θ).const_mul (k : ℝ)
    have hcos : HasDerivAt c (-s θ * k) θ := ht.cos
    have hu : HasDerivAt (fun t => P (A * s t))
        (b * (A * s θ) * G' (A * s θ) * (A * (c θ * k))) θ :=
      (hp _).comp θ (ht.sin.const_mul A)
    refine (hcos.mul hu).congr_deriv ?_
    calc
      _ = k * (b * A ^ 2 * F θ * (s θ ^ 2 + c θ ^ 2) - Q θ) := by
        dsimp only [F, Q]
        rw [hd]
        ring
      _ = _ := by rw [show s θ ^ 2 + c θ ^ 2 = 1 from sin_sq_add_cos_sq _, mul_one]
  have hscaled : Continuous (fun θ => b * A ^ 2 * F θ) := continuous_const.mul hF
  have hcont : Continuous (fun θ => (k : ℝ) * (b * A ^ 2 * F θ - Q θ)) :=
    continuous_const.mul (hscaled.sub hQ)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun t _ => haux t) (hcont.intervalIntegrable _ _)
  have hz : sin ((k : ℝ) * (2 * π)) = 0 := by simpa using sin_nat_mul_two_pi_sub 0 k
  have hend : c (2 * π) * P (A * s (2 * π)) - c 0 * P (A * s 0) = 0 := by
    simp [s, c, hz, cos_nat_mul_two_pi]
  rw [hend, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hscaled.intervalIntegrable _ _) (hQ.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hi
  have hk' : (k : ℝ) ≠ 0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hk')

private lemma reflected_integral_neg {k : ℕ} (hk : 0 < k) {D : ℝ → ℝ}
    (hD : Continuous D) (hlt : ∀ u : ℝ, 0 < u → D u < D (-u)) {A : ℝ} (hA : 0 < A) :
    (∫ θ in (0 : ℝ)..2 * π, sin (k * θ) * D (A * sin (k * θ))) < 0 := by
  let s := fun θ : ℝ => sin (k * θ)
  let F := fun θ => s θ * D (A * s θ)
  have hs : Continuous s := continuous_sin.comp (continuous_const.mul continuous_id)
  have hF : Continuous F := hs.mul (hD.comp (continuous_const.mul hs))
  have heq (θ : ℝ) : -F (2 * π - θ) = s θ * D (-(A * s θ)) := by
    simp only [F, s, mul_sub, sin_nat_mul_two_pi_sub, mul_neg, neg_mul, neg_neg]
  have hlt' : (∫ θ in (0 : ℝ)..2 * π, F θ) <
      ∫ θ in (0 : ℝ)..2 * π, -F (2 * π - θ) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by positivity) hF.continuousOn
      (hF.comp (continuous_const.sub continuous_id)).neg.continuousOn ?_ ?_
    · intro θ _
      rw [heq]
      dsimp only [F]
      rcases lt_trichotomy 0 (s θ) with h | h | h
      · exact (mul_lt_mul_of_pos_left (hlt _ (mul_pos hA h)) h).le
      · simp [← h]
      · have h' := hlt _ (neg_pos.mpr (mul_neg_of_pos_of_neg hA h))
        rw [neg_neg] at h'
        exact (mul_lt_mul_of_neg_left h' h).le
    · have hk' : (0 : ℝ) < k := by positivity
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      refine ⟨π / 2 / k, ⟨by positivity, ?_⟩, ?_⟩
      · exact (div_le_iff₀ hk').mpr <| le_trans (by linarith [pi_pos])
          (le_mul_of_one_le_right (by positivity) hk1)
      · have hsin : s (π / 2 / k) = 1 := by
          dsimp only [s]
          rw [mul_comm, div_mul_cancel₀ _ hk'.ne', sin_pi_div_two]
        rw [heq]
        simpa only [F, hsin, one_mul, mul_one] using hlt A hA
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left, sub_self,
    sub_zero] at hlt'
  change (∫ θ in (0 : ℝ)..2 * π, F θ) < 0
  linarith only [hlt']

/-- The full-turn integral of an amplitude-dependent profile decreases strictly when the
derivative of the auxiliary function `u ↦ u * P u` is smaller on the positive side than at
the reflected argument. Derived here by integration of a periodic derivative and reflection. -/
public lemma periodIntegral_lt {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 0 < k)
    {G G' P D : ℝ → ℝ} (hg : ∀ u, HasDerivAt G (G' u) u) (hc : Continuous G')
    (hp : ∀ u, HasDerivAt P (b * u * G' u) u)
    (hd : ∀ u, D u = P u + u * (b * u * G' u))
    (hlt : ∀ u : ℝ, 0 < u → D u < D (-u)) {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    (∫ θ : ℝ in (0 : ℝ)..2 * π, G (B * sin ((k : ℝ) * θ))) <
      ∫ θ : ℝ in (0 : ℝ)..2 * π, G (A * sin ((k : ℝ) * θ)) := by
  let s := fun θ : ℝ => sin (k * θ)
  let T := fun a : ℝ => ∫ θ in (0 : ℝ)..2 * π, G (a * s θ)
  let L := fun a : ℝ => ∫ θ in (0 : ℝ)..2 * π, s θ * G' (a * s θ)
  have hs : Continuous s := continuous_sin.comp (continuous_const.mul continuous_id)
  have ht (a : ℝ) : HasDerivAt T (L a) a := amplitude_derivative hg hc hs a
  have hT : Continuous T := continuous_iff_continuousAt.mpr fun a => (ht a).continuousAt
  obtain ⟨a, ha, heq⟩ := exists_hasDerivAt_eq_slope T L hAB hT.continuousOn (fun x _ => ht x)
  have ha' := hA.trans ha.1
  have hP : Continuous P := continuous_iff_continuousAt.mpr fun u => (hp u).continuousAt
  have hD : Continuous D := by
    rw [show D = fun u => P u + u * (b * u * G' u) from funext hd]
    exact hP.add (continuous_id.mul ((continuous_const.mul continuous_id).mul hc))
  have hneg : b * a ^ 2 * L a < 0 :=
    (weighted_derivative (A := a) hk hc hp hd hD).trans_lt
      (reflected_integral_neg hk hD hlt ha')
  have hl : L a < 0 := lt_of_not_ge fun h => hneg.not_ge (mul_nonneg (by positivity) h)
  rw [heq, div_lt_iff₀ (sub_pos.mpr hAB), zero_mul, sub_neg] at hl
  exact hl

end MathlibExt.Dynamics.EquivariantPeriod
