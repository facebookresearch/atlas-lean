/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EquivariantPeriod.Flow
public import MathlibExt.Dynamics.EquivariantPeriod.Density
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The first return takes one full turn

A positive return advances the increasing phase by at least one full turn. At the first
such turn the inverse scale recovers the same level coordinate, hence the same radius.
The phase substitution then expresses the least period as an integral over a single turn.
-/

open Real Set
open MathlibExt.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016Wanted

namespace MathlibExt.Dynamics.EquivariantPeriod

private lemma first_turn {x : ℝ → ℂ} {θ : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hz : x 0 ≠ 0) (hr : x T = x 0)
    (hmin : ∀ t ∈ Ioo 0 T, x t ≠ x 0) (hc : Continuous θ) (hm : StrictMono θ)
    (he : ∀ t, x t = (‖x t‖ : ℂ) * Complex.exp (θ t * Complex.I))
    (hrad : ∀ t, θ t = θ 0 + 2 * π → ‖x t‖ = ‖x 0‖) :
    θ T = θ 0 + 2 * π := by
  have heq : Circle.exp (θ T) = Circle.exp (θ 0) := by
    have h := he T
    rw [hr] at h
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_exp]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
      (h.symm.trans (he 0))
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.mp heq
  have hjpos : (0 : ℝ) < j := by
    refine lt_of_not_ge fun h => (hm hT).not_ge ?_
    rw [hj]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h (by positivity))
  have hjone : (1 : ℝ) ≤ j := by
    have h : (0 : ℤ) < j := by exact_mod_cast hjpos
    exact_mod_cast (show (1 : ℤ) ≤ j by omega)
  have hlower : θ 0 + 2 * π ≤ θ T := by
    rw [hj]
    exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hjone)
  rcases hlower.eq_or_lt with h | h
  · exact h.symm
  obtain ⟨t, ht, htθ⟩ := intermediate_value_Ioo hT.le hc.continuousOn
    (show θ 0 + 2 * π ∈ Ioo (θ 0) (θ T) from ⟨lt_add_of_pos_right _ (by positivity), h⟩)
  have hsame : Complex.exp (θ t * Complex.I) = Complex.exp (θ 0 * Complex.I) := by
    rw [← Circle.coe_exp, ← Circle.coe_exp, htθ, Circle.periodic_exp (θ 0)]
  exact (hmin t ht (by rw [he t, hrad t htθ, hsame, ← he 0])).elim

private lemma time_of_turn {θ v g : ℝ → ℝ} {T : ℝ}
    (hd : ∀ t, HasDerivAt θ (v t) t) (hv : ∀ t, 0 < v t)
    (hg : ∀ t, g (θ t) * v t = 1) (hp : Function.Periodic g (2 * π))
    (hturn : θ T = θ 0 + 2 * π) :
    T = ∫ u in (0 : ℝ)..2 * π, g u := by
  have hc : Continuous θ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  calc
    T = ∫ _ in (0 : ℝ)..T, (1 : ℝ) := by simp
    _ = ∫ t in (0 : ℝ)..T, (g ∘ θ) t * v t :=
      intervalIntegral.integral_congr fun t _ => (hg t).symm
    _ = ∫ u in θ 0..θ T, g u :=
      intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hc.continuousOn
        (fun t _ => hd t) (fun t _ => (hv t).le)
    _ = ∫ u in (0 : ℝ)..2 * π, g u := by
      rw [hturn]
      simpa only [zero_add] using hp.intervalIntegral_add_eq (θ 0) 0

/-- For positive indices and a point in the period annulus, the least period equals the
integral of the time density over one turn of the original phase. Derived here by recovering
the radius from the phase and changing variables along the given solution. -/
public lemma period_eq_integral {n k : ℕ} {z : ℂ} {T : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hz : z ∈ periodAnnulus n k) (hT : HasPeriod n k z T) :
    T = ∫ θ : ℝ in (0 : ℝ)..2 * π, density (a n k) (A n k z * sin ((k : ℝ) * θ)) := by
  obtain ⟨hTpos, x, hx, h0, hr, hmin⟩ := hT
  have hz0 : z ≠ 0 := hz.2
  obtain ⟨θ, hθ⟩ := exists_phase hn hk hx h0 hz0 (U_pos_of_mem_periodAnnulus hn hk hz)
  have ha := a_pos hn hk
  have h1 : a n k < 1 := (a_lt_half hn hk).trans (by norm_num)
  let f := fun u : ℝ => A n k z * sin (k * u)
  have hf : Function.Periodic f (2 * π) := by
    intro u
    dsimp only [f]
    rw [mul_add, sin_add_nat_mul_two_pi]
  have htau (t : ℝ) : tau (a n k) (f (θ t)) = U n k (x t) - 1 := by
    obtain ⟨_, _, hU, _, hs⟩ := hθ t
    have hplus : 1 + (U n k (x t) - 1) = U n k (x t) := by linarith
    have h := tau_cancel ha h1 (t := U n k (x t) - 1) (by rwa [hplus])
    rw [hplus, hs] at h
    exact h
  let v := fun t => 1 + a n k * tau (a n k) (f (θ t))
  have hd (t : ℝ) : HasDerivAt θ (v t) t := by
    dsimp only [v]
    rw [htau]
    exact (hθ t).1
  have hv (t : ℝ) : 0 < v t := speed_pos ha h1 _
  have hrad (t : ℝ) (ht : θ t = θ 0 + 2 * π) : ‖x t‖ = ‖x 0‖ := by
    have h := htau t
    rw [ht, hf (θ 0)] at h
    have hU : U n k (x t) = U n k (x 0) := by linarith only [h, htau 0]
    have hm : 0 < m n k := add_pos (mul_pos zero_lt_two hn) hk
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm.ne').mp
    rw [(hθ t).2.2.2.1, (hθ 0).2.2.2.1, hU]
  have hturn := first_turn (x := x) hTpos (by rwa [h0]) (hr.trans h0.symm)
    (fun t ht h => hmin t ht (h.trans h0))
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt)
    (strictMono_of_hasDerivAt_pos hd hv) (fun t => (hθ t).2.1) hrad
  exact time_of_turn hd hv (fun t => div_mul_cancel₀ 1 (hv t).ne')
    (hf.comp (density (a n k))) hturn

end MathlibExt.Dynamics.EquivariantPeriod
