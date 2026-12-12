/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Domains.Economics.Envelope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# The payoff increment from type zero is the integral of the diagonal marginal payoff

An agent of type `e ∈ [0, 1]` who reports `ê` gets the gross payoff `U(e, ê)` and pays `P(ê)`. If
truth-telling is optimal, the equilibrium payoff `Π(e) = U(e, e) - P(e)` is Lipschitz, and the
marginal payoff `D(e)`, the derivative of `y ↦ U(y, e)` at `y = e`, exists for almost every type,
then `Π(e) = Π(0) + ∫_0^e D`: incentive compatibility pins down the agent's payoff, and so the
expected payment, up to a constant, from the gross payoffs alone. This is the step of the proof of
Eső and Szentes's Proposition 1 that recovers the agent's time-0 payoff from its derivative.

## Main statements

* `equilibriumPayoff_eq_initial_add_integral`: `D` is integrable on `[0, 1]` and
  `Π(e) = Π(0) + ∫_0^e D` for every `e ∈ [0, 1]`.

## Implementation notes

The payoffs are functions on `ℝ` and `ℝ × ℝ` of which only the values on `[0, 1]` and `[0, 1]²`
matter, and the marginal payoff at an endpoint is the one-sided derivative within `[0, 1]`. The
proof follows the source: extended by constants outside `[0, 1]`, the equilibrium payoff plus `K`
times the identity is non-decreasing, for `K` its Lipschitz constant, so the payoff is
differentiable almost everywhere (`Monotone.ae_differentiableAt`); at an interior type where both
derivatives exist, the payoff of reporting that type touches the equilibrium payoff from below,
so the two derivatives agree (`Economics.hasFDerivAt_eq_of_eventually_le_of_eq`); and a Lipschitz
function is absolutely continuous, so integrating its derivative gives its increment
(`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`).

## References

* P. Eső and B. Szentes, *Dynamic contracting: an irrelevance theorem*, Theoretical Economics
  12(1) (2017) 109–139, Section 3.1, the proof of Proposition 1 (pp. 117–118). Read in the
  published version, open access under CC BY-NC 3.0.
-/

@[expose] public section

namespace Domains.Economics.EquilibriumPayoffEnvelope

open MeasureTheory Set Filter Topology

/-- **The payoff increment from type zero is the integral of the diagonal marginal payoff.** Let
`U : [0, 1] × [0, 1] → ℝ` and `P : [0, 1] → ℝ`, where an agent of type `e` who reports `ê` gets
`W(e, ê) = U(e, ê) - P(ê)`. Suppose that truth-telling is optimal, `W(e, ê) ≤ W(e, e)` for all
`e, ê ∈ [0, 1]`; that the equilibrium payoff `Π(e) = W(e, e)` is Lipschitz on `[0, 1]`; and that
for every `e ∈ [0, 1]` outside a Lebesgue-null set `N` the map `y ↦ U(y, e)` has derivative `D(e)`
at `y = e`, within `[0, 1]` (one-sided at an endpoint). Then `D`, whatever its values on `N`, is
Lebesgue integrable on `[0, 1]`, and `Π(e) = Π(0) + ∫_0^e D(y) dy` for every `e ∈ [0, 1]`.

Source's version: Eső and Szentes argue this step for the payoffs of their model (their equation
(4)), with the equilibrium payoff Lipschitz by their Lemma 3 (p. 132) and the marginal payoff given
by their model, and write only that the payoff "can be recovered from its derivative". The
statement for arbitrary gross payoffs on the type–report square and payments depending only on the
report, with the derivative off a null set as a hypothesis, and the integrability of `D` whatever
its values on `N`, are derived here.

Source: P. Eső and B. Szentes, *Dynamic contracting: an irrelevance theorem*, Theoretical
Economics 12(1) (2017) 109–139, Section 3.1, the proof of Proposition 1 (pp. 117–118), which writes
the agent's time-0 reporting payoff as `W(ε₀, ε̂₀) = U(ε₀, ε̂₀) - P(ε̂₀)`, uses that the equilibrium
payoff is Lipschitz (their Lemma 3, p. 132), applies Theorem 1 of Milgrom and Segal (2002) almost
everywhere, and recovers the payoff from its derivative. -/
theorem equilibriumPayoff_eq_initial_add_integral (U : ℝ → ℝ → ℝ) (P : ℝ → ℝ) {K : NNReal}
    (hIC : ∀ e ∈ Icc (0 : ℝ) 1, ∀ ê ∈ Icc (0 : ℝ) 1, U e ê - P ê ≤ U e e - P e)
    (hLip : LipschitzOnWith K (fun e => U e e - P e) (Icc 0 1)) {N : Set ℝ} (hN : volume N = 0)
    (D : ℝ → ℝ)
    (hD : ∀ e ∈ Icc (0 : ℝ) 1 \ N, HasDerivWithinAt (fun y => U y e) (D e) (Icc 0 1) e) :
    IntegrableOn D (Icc 0 1) ∧
      ∀ e ∈ Icc (0 : ℝ) 1, U e e - P e = (U 0 0 - P 0) + ∫ y in (0 : ℝ)..e, D y := by
  set pay : ℝ → ℝ := fun e => U e e - P e with hpay
  -- The clamp into `[0, 1]`.
  set p : ℝ → ℝ := fun x => max 0 (min x 1) with hp
  have hp_mem (x : ℝ) : p x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hp_id {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : p x = x := by
    simp only [hp, min_eq_left hx.2, max_eq_right hx.1]
  have hp_mono : Monotone p := fun x y hxy => max_le_max le_rfl (min_le_min hxy le_rfl)
  have hp_sub {x y : ℝ} (hxy : x ≤ y) : p y - p x ≤ y - x := by
    simp only [hp, max_def, min_def]
    split_ifs <;> linarith
  -- Extended by constants, the equilibrium payoff plus `K` times the identity is non-decreasing,
  -- so the equilibrium payoff is differentiable almost everywhere.
  have hmono : Monotone fun x => pay (p x) + K * x := by
    intro x y hxy
    have hdist := hLip.dist_le_mul (p x) (hp_mem x) (p y) (hp_mem y)
    have hpxy := hp_mono hxy
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (p x), abs_of_nonneg (sub_nonneg.2 hpxy)] at hdist
    have h1 := (abs_le.1 hdist).2
    have h2 := mul_le_mul_of_nonneg_left (hp_sub hxy) (NNReal.coe_nonneg K)
    have h3 : (K : ℝ) * (y - x) = K * y - K * x := by ring
    simp only
    linarith
  have hdiff : ∀ᵐ x, x ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℝ pay x := by
    filter_upwards [hmono.ae_differentiableAt] with x hx hx01
    have hsub : DifferentiableAt ℝ (fun x => pay (p x)) x := by
      have h := hx.sub ((differentiableAt_id).const_mul (K : ℝ))
      have heq : ((fun x => pay (p x) + K * x) - fun y => (K : ℝ) * id y) =
          fun x => pay (p x) := by
        funext y
        simp
      rwa [heq] at h
    refine hsub.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx01.1 hx01.2] with y hy
    simp only [hp_id (Ioo_subset_Icc_self hy)]
  -- At an interior type outside `N` where the equilibrium payoff is differentiable, the payoff of
  -- reporting that type touches it from below, so the marginal payoff is its derivative.
  have hnull : ∀ᵐ x : ℝ, x ∉ N ∪ {0, 1} :=
    measure_eq_zero_iff_ae_notMem.1 (measure_union_null hN ((toFinite _).measure_zero _))
  have hae : ∀ᵐ x, x ∈ Icc (0 : ℝ) 1 → deriv pay x = D x := by
    filter_upwards [hdiff, hnull] with e he hnot heIcc
    have he01 : e ∈ Ioo (0 : ℝ) 1 := by
      simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hnot
      exact ⟨lt_of_le_of_ne heIcc.1 (Ne.symm hnot.2.1), lt_of_le_of_ne heIcc.2 hnot.2.2⟩
    have hnN : e ∉ N := fun h => hnot (Or.inl h)
    have hDe : HasDerivAt (fun y => U y e - P e) (D e) e :=
      ((hD e ⟨heIcc, hnN⟩).hasDerivAt (Icc_mem_nhds he01.1 he01.2)).sub_const (P e)
    have hle : ∀ᶠ t in 𝓝 e, U t e - P e ≤ pay t := by
      filter_upwards [Icc_mem_nhds he01.1 he01.2] with t ht
      exact hIC t ht e heIcc
    have h := Economics.hasFDerivAt_eq_of_eventually_le_of_eq hle rfl hDe.hasFDerivAt
      (he he01).hasDerivAt.hasFDerivAt
    have h1 : ContinuousLinearMap.toSpanSingleton ℝ (D e) 1 =
        ContinuousLinearMap.toSpanSingleton ℝ (deriv pay e) 1 := by
      rw [h]
    simpa using h1.symm
  -- A Lipschitz function is absolutely continuous, so integrating its derivative gives its
  -- increment.
  have hAC : AbsolutelyContinuousOnInterval pay 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    rw [uIcc_of_le zero_le_one]
    exact hLip
  refine ⟨?_, fun e he => ?_⟩
  · have hint : IntegrableOn (deriv pay) (Icc 0 1) :=
      (integrableOn_Icc_iff_integrableOn_Ioc eNorm_ne_top).2 hAC.intervalIntegrable_deriv.1
    exact hint.congr_fun_ae ((ae_restrict_iff' measurableSet_Icc).2 hae)
  · have hsub : uIcc 0 e ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le he.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl he.2
    have hftc := (hAC.mono hsub).integral_deriv_eq_sub
    have hcongr : ∫ y in (0 : ℝ)..e, D y = ∫ y in (0 : ℝ)..e, deriv pay y := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with y hy hyI
      rw [uIoc_of_le he.1] at hyI
      exact (hy ⟨hyI.1.le, hyI.2.trans he.2⟩).symm
    rw [hcongr, hftc]
    ring

end Domains.Economics.EquilibriumPayoffEnvelope
