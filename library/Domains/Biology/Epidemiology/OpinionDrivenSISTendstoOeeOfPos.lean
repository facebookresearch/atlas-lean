/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.OpinionDrivenSIS
import MathlibExt.Analysis.ODE.PlanarCompetitive
import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.OrderClosed

/-!
# Bistable convergence to the risk-seeking equilibrium in the NOD-SIS model

For the opinion-driven SIS model of Ordorica Arango, Bizyaeva, Levin and Leonard, if `δ > 0`,
`τ_x > 0`, `k_p > 0`, `0 ≤ k_x < 1 / 3`, `0 ≤ u_0 < 1`, `k_p + u_0 > 1`, `β̄* < β̄`, `β̄* < 1` and
the roots of `f₂` in `(-1, 1) \ {0}` are exactly `x*₋ ≤ x*₊`, then every forward solution
starting with `p(0) ∈ (0, 1)` and `x(0) ∈ (0, 1)` converges to the risk-seeking equilibrium
`OEE⁺ = (1 - δ / (β̄ (1 + x*₊)), x*₊)`.

The proof reflects the model across `x = 0`, turning its cooperative field into a competitive
one on `(0, 1) × (-1, 0)`, shows the reflected trajectory stays in a compact sub-box (uniform
persistence of prevalence and opinion, by barrier arguments), applies the planar competitive
convergence theorem to get convergence to a zero of the field, and identifies that zero as
`OEE⁺` from the four-equilibria classification.

## Main results

* `WantedExt.Biology.Epidemiology.OpinionDrivenSISWanted.tendsto_oee_of_pos`: the convergence
  statement above.

## References

* M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard, *Opinion-driven risk
  perception and reaction in SIS epidemics*, 2025 American Control Conference (ACC) (2025),
  4998–5003, https://doi.org/10.23919/acc63710.2025.11107837; preprint arXiv:2410.12993
  (numbering as in the preprint).
-/

@[expose] public section

open Set Filter Topology Real
open Domains.Biology.Epidemiology.OpinionDrivenSIS
open MathlibExt.Analysis.ODE (IsForwardSolution mul_exp_le_of_hasDerivAt
  nonneg_of_derivative_nonneg_below_zero)
open MathlibExt.Analysis.ODE.PlanarCompetitive (exists_tendsto_of_competitive)

/-- The NOD-SIS field acts coordinate-wise by the two rates (prevalence component). -/
@[simp] private theorem field_apply_zero (P : Params) (z : Fin 2 → ℝ) :
    P.field z 0 = P.infectionRate (z 0) (z 1) := by
  simp [Params.field]

/-- The NOD-SIS field acts coordinate-wise by the two rates (opinion component). -/
@[simp] private theorem field_apply_one (P : Params) (z : Fin 2 → ℝ) :
    P.field z 1 = P.opinionRate (z 0) (z 1) := by
  simp [Params.field]

/-- The transmissibility is positive above the second threshold. -/
private theorem beta_pos (P : Params) (hδ : 0 < P.delta) (hkp : 0 < P.kp)
    (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta) : 0 < P.beta := by
  have hden : 0 < P.kp - 1 + P.u0 := by linarith
  have hstar : 0 < P.betaStar := by
    rw [Params.betaStar]
    exact div_pos (mul_pos hδ hkp) hden
  exact hstar.trans hβs

/-- The logistic growth rate at the critical prevalence is positive above the second
threshold. -/
private theorem rate_pos (P : Params) (hδ : 0 < P.delta) (hkp : 0 < P.kp)
    (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta) :
    0 < P.beta * (1 - (1 - P.u0) / P.kp) - P.delta := by
  have hβ : 0 < P.beta := beta_pos P hδ hkp hA hβs
  have hneg := (limit_rootFunction_neg_iff P hβ hkp hA).mpr hβs
  have hr : P.beta * (1 - (1 - P.u0) / P.kp) - P.delta =
      -P.beta * ((1 - P.u0) / P.kp + P.delta / P.beta - 1) := by
    field_simp
    ring
  rw [hr]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hβ) hneg

/-- The opinion rate is odd in the opinion at fixed prevalence. -/
private theorem opinionRate_reflect (P : Params) (p x : ℝ) :
    -P.opinionRate p x = P.opinionRate p (-x) := by
  simp only [Params.opinionRate, Params.urgency]
  rw [mul_neg, tanh_neg]
  ring_nf

/-- Forward solutions starting in the state square stay there; membership unfolded. -/
private theorem traj_mem (P : Params) (hδ : 0 ≤ P.delta) (hτ : 0 < P.tau)
    {z : ℝ → Fin 2 → ℝ} (hz : IsForwardSolution P.field z) (hz0 : z 0 ∈ stateSquare)
    {t : ℝ} (ht : 0 ≤ t) : (0 ≤ z t 0 ∧ z t 0 ≤ 1) ∧ (-1 ≤ z t 1 ∧ z t 1 ≤ 1) :=
  mem_stateSquare.1 (mapsTo_stateSquare P hδ hτ hz hz0 ht)

/-- Prevalence stays below `max (z 0 0) (1 - δ / (4β̄)) < 1`. -/
private theorem upper_p (P : Params) (hδ : 0 < P.delta) (hτ : 0 < P.tau)
    (hkp : 0 < P.kp) (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta)
    {z : ℝ → Fin 2 → ℝ} (hz : IsForwardSolution P.field z) (hz0 : z 0 ∈ stateSquare)
    (hp0 : z 0 0 ∈ Ioo 0 1) :
    ∃ b, b < 1 ∧ ∀ t, 0 ≤ t → z t 0 ≤ b := by
  have hβ : 0 < P.beta := beta_pos P hδ hkp hA hβs
  have hM1 : 1 - P.delta / (4 * P.beta) < 1 := by
    have hpos : 0 < P.delta / (4 * P.beta) := div_pos hδ (by positivity)
    linarith
  refine ⟨max (z 0 0) (1 - P.delta / (4 * P.beta)), (max_lt_iff).2 ⟨hp0.2, hM1⟩,
    fun t ht => ?_⟩
  have hbar := nonneg_of_derivative_nonneg_below_zero
    (u := fun s => max (z 0 0) (1 - P.delta / (4 * P.beta)) - z s 0)
    (u' := fun s => -P.infectionRate (z s 0) (z s 1)) (a := 0) (b := t)
    (fun s hs => HasDerivAt.const_sub _ ((hasDerivAt_pi.1 (hz s hs.1)) 0))
    (sub_nonneg.mpr (le_max_left _ _)) (fun s hs hle => by
      have hΩ := traj_mem P hδ.le hτ hz hz0 hs.1
      have hge : max (z 0 0) (1 - P.delta / (4 * P.beta)) ≤ z s 0 := by linarith
      have hMle : 1 - P.delta / (4 * P.beta) ≤ z s 0 := le_trans (le_max_right _ _) hge
      have h1 : 1 - z s 0 ≤ P.delta / (4 * P.beta) := by linarith
      have h2 : 0 ≤ 1 - z s 0 := by linarith [hΩ.1.2]
      have hx2 : 1 + z s 1 ≤ 2 := by linarith [hΩ.2.2]
      have hA : P.beta * (1 + z s 1) ≤ P.beta * 2 := mul_le_mul_of_nonneg_left hx2 hβ.le
      have hmul : P.beta * (1 + z s 1) * (1 - z s 0) ≤
          P.beta * 2 * (P.delta / (4 * P.beta)) := by
        calc P.beta * (1 + z s 1) * (1 - z s 0)
            ≤ P.beta * 2 * (1 - z s 0) := mul_le_mul_of_nonneg_right hA h2
          _ ≤ P.beta * 2 * (P.delta / (4 * P.beta)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      have heq : P.beta * 2 * (P.delta / (4 * P.beta)) = P.delta / 2 := by
        field_simp
        ring
      rw [heq] at hmul
      have h4 : P.beta * (1 + z s 1) * (1 - z s 0) * z s 0 ≤ P.delta / 2 * z s 0 :=
        mul_le_mul_of_nonneg_right hmul hΩ.1.1
      have h5 : (0:ℝ) ≤ P.delta / 2 * z s 0 := mul_nonneg (by linarith) hΩ.1.1
      simp only [Params.infectionRate]
      linarith)
  have h := hbar t ⟨ht, le_rfl⟩
  linarith

/-- Gate level past the critical prevalence: `(1 - u_0) / k_p` plus half the logistic
margin. -/
private noncomputable def gateL (P : Params) : ℝ :=
  (1 - P.u0) / P.kp + (P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / (2 * P.beta)

/-- The gate level is positive. -/
private theorem gateL_pos (P : Params) (hδ : 0 < P.delta) (hkp : 0 < P.kp)
    (hu1 : P.u0 < 1) (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta) :
    0 < gateL P := by
  have hβ : 0 < P.beta := beta_pos P hδ hkp hA hβs
  have hr : 0 < P.beta * (1 - (1 - P.u0) / P.kp) - P.delta := rate_pos P hδ hkp hA hβs
  simp only [gateL]
  have hpc : 0 < (1 - P.u0) / P.kp := div_pos (sub_pos.mpr hu1) hkp
  have hm : 0 < (P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / (2 * P.beta) :=
    div_pos hr (by positivity)
  linarith

/-- Below the gate level, the infection rate dominates `(r / 2) p`. -/
private theorem infectionRate_ge_of_le_gate (P : Params) (hδ : 0 < P.delta)
    (hkp : 0 < P.kp) (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta)
    {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx0 : 0 ≤ x)
    (hple : p ≤ gateL P) :
    (P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / 2 * p ≤ P.infectionRate p x := by
  have hβ : 0 < P.beta := beta_pos P hδ hkp hA hβs
  have hβm : P.beta * ((P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / (2 * P.beta)) =
      (P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / 2 := by
    field_simp
  have hLval : P.beta * (1 - gateL P) =
      P.delta + (P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / 2 := by
    simp only [gateL]
    linear_combination -hβm
  have h1 : 1 - p ≤ (1 + x) * (1 - p) :=
    le_mul_of_one_le_left (by linarith) (by linarith)
  have h2 : P.beta * (1 - p) ≤ P.beta * (1 + x) * (1 - p) := by
    calc P.beta * (1 - p) ≤ P.beta * ((1 + x) * (1 - p)) :=
          mul_le_mul_of_nonneg_left h1 hβ.le
      _ = P.beta * (1 + x) * (1 - p) := by ring
  have h3 : P.beta * (1 - gateL P) ≤ P.beta * (1 - p) :=
    mul_le_mul_of_nonneg_left (by linarith) hβ.le
  have hXp : (P.delta + (P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / 2) * p ≤
      P.beta * (1 + x) * (1 - p) * p :=
    mul_le_mul_of_nonneg_right (by linarith [hLval, h2, h3]) hp0
  have hexp : (P.delta + (P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / 2) * p =
      P.delta * p + (P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / 2 * p := by ring
  rw [hexp] at hXp
  simp only [Params.infectionRate]
  linarith

/-- Prevalence stays above a positive floor: the gate level is a one-way gate. -/
private theorem lower_p (P : Params) (hδ : 0 < P.delta) (hτ : 0 < P.tau)
    (hkp : 0 < P.kp) (hkx0 : 0 ≤ P.kx) (hu0 : 0 ≤ P.u0) (hu1 : P.u0 < 1)
    (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta)
    {z : ℝ → Fin 2 → ℝ} (hz : IsForwardSolution P.field z) (hz0 : z 0 ∈ stateSquare)
    (hp0 : z 0 0 ∈ Ioo 0 1) (hx0 : 0 < z 0 1) :
    ∃ a, 0 < a ∧ ∀ t, 0 ≤ t → a ≤ z t 0 := by
  have hr : 0 < P.beta * (1 - (1 - P.u0) / P.kp) - P.delta := rate_pos P hδ hkp hA hβs
  have hLpos : 0 < gateL P := gateL_pos P hδ hkp hu1 hA hβs
  refine ⟨min (z 0 0) (gateL P), lt_min hp0.1 hLpos, fun t ht => ?_⟩
  have hbar := nonneg_of_derivative_nonneg_below_zero
    (u := fun s => z s 0 - min (z 0 0) (gateL P))
    (u' := fun s => P.infectionRate (z s 0) (z s 1)) (a := 0) (b := t)
    (fun s hs => HasDerivAt.sub_const _ ((hasDerivAt_pi.1 (hz s hs.1)) 0))
    (sub_nonneg.mpr (min_le_left _ _)) (fun s hs hle => by
      have hΩ := traj_mem P hδ.le hτ hz hz0 hs.1
      have hxpos : 0 < z s 1 :=
        (opinion_pos_of_pos P hδ.le hτ hkp.le hkx0 hu0 hz hz0 hx0 hs.1).2
      have hple : z s 0 ≤ gateL P := le_trans (by linarith) (min_le_right _ _)
      have hg := infectionRate_ge_of_le_gate P hδ hkp hA hβs hΩ.1.1 hΩ.1.2 hxpos.le
        hple
      have hnn : 0 ≤ (P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / 2 * z s 0 :=
        mul_nonneg (by linarith [hr]) hΩ.1.1
      linarith)
  have h := hbar t ⟨ht, le_rfl⟩
  linarith

/-- Prevalence eventually exceeds the gate level and stays there. -/
private theorem gate_p (P : Params) (hδ : 0 < P.delta) (hτ : 0 < P.tau)
    (hkp : 0 < P.kp) (hkx0 : 0 ≤ P.kx) (hu0 : 0 ≤ P.u0)
    (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta)
    {z : ℝ → Fin 2 → ℝ} (hz : IsForwardSolution P.field z) (hz0 : z 0 ∈ stateSquare)
    (hp0 : z 0 0 ∈ Ioo 0 1) (hx0 : 0 < z 0 1) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → gateL P ≤ z t 0 := by
  have hr : 0 < P.beta * (1 - (1 - P.u0) / P.kp) - P.delta := rate_pos P hδ hkp hA hβs
  have hkr : 0 < (P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / 2 := div_pos hr two_pos
  have hstay : ∀ T, 0 ≤ T → gateL P ≤ z T 0 → ∀ t, T ≤ t → gateL P ≤ z t 0 := by
    intro T hT hhit t ht
    have hbar := nonneg_of_derivative_nonneg_below_zero
      (u := fun s => z s 0 - gateL P)
      (u' := fun s => P.infectionRate (z s 0) (z s 1)) (a := T) (b := t)
      (fun s hs => HasDerivAt.sub_const _ ((hasDerivAt_pi.1 (hz s (le_trans hT hs.1))) 0))
      (sub_nonneg.mpr hhit) (fun s hs hle => by
        have hΩ := traj_mem P hδ.le hτ hz hz0 (le_trans hT hs.1)
        have hxpos : 0 < z s 1 :=
          (opinion_pos_of_pos P hδ.le hτ hkp.le hkx0 hu0 hz hz0 hx0
            (le_trans hT hs.1)).2
        have hple : z s 0 ≤ gateL P := by linarith
        have hg := infectionRate_ge_of_le_gate P hδ hkp hA hβs hΩ.1.1 hΩ.1.2 hxpos.le
          hple
        have hnn : 0 ≤ (P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / 2 * z s 0 :=
          mul_nonneg hkr.le hΩ.1.1
        linarith)
    have h := hbar t ⟨ht, le_rfl⟩
    linarith
  by_cases hhit : ∃ s, 0 ≤ s ∧ gateL P ≤ z s 0
  · obtain ⟨T, hT, hle⟩ := hhit
    exact ⟨T, hT, hstay T hT hle⟩
  · have hlt : ∀ s, 0 ≤ s → z s 0 < gateL P :=
      fun s hs => lt_of_not_ge (fun h => hhit ⟨s, hs, h⟩)
    have hgrow : ∀ s, 0 ≤ s → 0 < z s 0 →
        (P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / 2 * z s 0 ≤
          P.infectionRate (z s 0) (z s 1) := by
      intro s hs _
      have hΩ := traj_mem P hδ.le hτ hz hz0 hs
      have hxpos : 0 < z s 1 :=
        (opinion_pos_of_pos P hδ.le hτ hkp.le hkx0 hu0 hz hz0 hx0 hs).2
      exact infectionRate_ge_of_le_gate P hδ hkp hA hβs hΩ.1.1 hΩ.1.2 hxpos.le
        (le_of_lt (hlt s hs))
    set T₀ : ℝ := Real.log (2 / z 0 0) /
      ((P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / 2) with hT₀
    have h21 : (1:ℝ) < 2 / z 0 0 := by
      rw [lt_div_iff₀ hp0.1]
      linarith [hp0.1, hp0.2]
    have hT₀nn : 0 ≤ T₀ := by
      rw [hT₀]
      exact div_nonneg (Real.log_pos h21).le hkr.le
    have hexp : Real.exp (((P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / 2) * T₀) =
        2 / z 0 0 := by
      have harg : (P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / 2 * T₀ =
          Real.log (2 / z 0 0) := by
        rw [hT₀, mul_comm, div_mul_cancel₀ _ hkr.ne']
      rw [harg]
      exact Real.exp_log (div_pos two_pos hp0.1)
    have hle := mul_exp_le_of_hasDerivAt (u := fun s => z s 0)
      (u' := fun s => P.infectionRate (z s 0) (z s 1))
      (k := (P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / 2)
      (fun s hs => (hasDerivAt_pi.1 (hz s hs)) 0) hp0.1 hgrow hT₀nn
    rw [hexp] at hle
    have h1 : z T₀ 0 ≤ 1 := (traj_mem P hδ.le hτ hz hz0 hT₀nn).1.2
    have hp0ne : z 0 0 ≠ 0 := hp0.1.ne'
    have heq : z 0 0 * (2 / z 0 0) = 2 := by rw [mul_comm, div_mul_cancel₀ _ hp0ne]
    rw [heq] at hle
    linarith

/-- Opinion stays above a positive floor once prevalence exceeds the gate level. -/
private theorem persist_x (P : Params) (hδ : 0 < P.delta) (hτ : 0 < P.tau)
    (hkp : 0 < P.kp) (hkx0 : 0 ≤ P.kx) (hu0 : 0 ≤ P.u0)
    (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta)
    {z : ℝ → Fin 2 → ℝ} (hz : IsForwardSolution P.field z) (hz0 : z 0 ∈ stateSquare)
    (hx0 : 0 < z 0 1) {T : ℝ} (hT : 0 ≤ T)
    (hgate : ∀ t, T ≤ t → gateL P ≤ z t 0) :
    ∃ c, 0 < c ∧ ∀ t, 0 ≤ t → c ≤ z t 1 := by
  have hβ : 0 < P.beta := beta_pos P hδ hkp hA hβs
  have hr : 0 < P.beta * (1 - (1 - P.u0) / P.kp) - P.delta := rate_pos P hδ hkp hA hβs
  set μ : ℝ := P.kp * ((P.beta * (1 - (1 - P.u0) / P.kp) - P.delta) / (2 * P.beta)) with hμdef
  set U : ℝ := P.kp + P.kx + P.u0 with hU
  have hU0 : 0 < U := by rw [hU]; linarith [hkp, hkx0, hu0]
  have hμ : 0 < μ := by
    rw [hμdef]
    exact mul_pos hkp (div_pos hr (mul_pos two_pos hβ))
  have hpc : P.kp * ((1 - P.u0) / P.kp) = 1 - P.u0 := by
    rw [mul_comm, div_mul_cancel₀ _ hkp.ne']
  have humu : P.kp * gateL P + P.u0 = 1 + μ := by
    simp only [gateL]
    rw [hμdef]
    linear_combination hpc
  have hU3 : 0 < U ^ 3 := pow_pos hU0 3
  have hsqrt : 0 < Real.sqrt (3 * μ / U ^ 3) :=
    Real.sqrt_pos.mpr (div_pos (by linarith [hμ]) hU3)
  set cs : ℝ := min (Real.sqrt (3 * μ / U ^ 3) / 2) (1 / 2) with hcs
  have hcspos : 0 < cs := by
    rw [hcs]
    exact lt_min (div_pos hsqrt two_pos) (by norm_num)
  have hcslt : cs < Real.sqrt (3 * μ / U ^ 3) := by
    have h1 : cs ≤ Real.sqrt (3 * μ / U ^ 3) / 2 := by rw [hcs]; exact min_le_left _ _
    have h2 : Real.sqrt (3 * μ / U ^ 3) / 2 < Real.sqrt (3 * μ / U ^ 3) := by
      linarith [hsqrt]
    exact lt_of_le_of_lt h1 h2
  have hxT : 0 < z T 1 :=
    (opinion_pos_of_pos P hδ.le hτ hkp.le hkx0 hu0 hz hz0 hx0 hT).2
  set c : ℝ := min (z T 1) cs / 2 with hc
  have hcpos : 0 < c := by
    rw [hc]
    exact div_pos (lt_min hxT hcspos) two_pos
  have hclt : c < Real.sqrt (3 * μ / U ^ 3) := by
    have h1 : c ≤ cs := by
      rw [hc]
      have hle : min (z T 1) cs ≤ cs := min_le_right _ _
      have hnn : 0 ≤ min (z T 1) cs := (lt_min hxT hcspos).le
      linarith
    exact lt_of_le_of_lt h1 hcslt
  have hcsq : c ^ 2 < 3 * μ / U ^ 3 := (Real.lt_sqrt hcpos.le).mp hclt
  have hcsq' : 0 < μ - U ^ 3 * c ^ 2 / 3 := by
    have h : c ^ 2 * U ^ 3 < 3 * μ := by
      rw [lt_div_iff₀ hU3] at hcsq
      linarith [hcsq]
    linarith
  have hbarrier : ∀ t, T ≤ t → c ≤ z t 1 := by
    intro t ht
    have hbar := nonneg_of_derivative_nonneg_below_zero
      (u := fun s => z s 1 - c) (u' := fun s => P.opinionRate (z s 0) (z s 1))
      (a := T) (b := t)
      (fun s hs => HasDerivAt.sub_const _ ((hasDerivAt_pi.1 (hz s (le_trans hT hs.1))) 1))
      (by
        have hle : min (z T 1) cs ≤ z T 1 := min_le_left _ _
        have hnn : 0 ≤ min (z T 1) cs := (lt_min hxT hcspos).le
        rw [hc]
        linarith) (fun s hs hle => by
        have hΩ := traj_mem P hδ.le hτ hz hz0 (le_trans hT hs.1)
        have hxpos : 0 < z s 1 :=
          (opinion_pos_of_pos P hδ.le hτ hkp.le hkx0 hu0 hz hz0 hx0
            (le_trans hT hs.1)).2
        have hple : gateL P ≤ z s 0 := hgate s hs.1
        have hxc : z s 1 ≤ c := by linarith
        have h1 : P.kp * gateL P ≤ P.kp * z s 0 :=
          mul_le_mul_of_nonneg_left hple hkp.le
        have h2 : 0 ≤ P.kx * (z s 1) ^ 2 := mul_nonneg hkx0 (sq_nonneg _)
        have hu_lo : 1 + μ ≤ P.urgency (z s 0) (z s 1) := by
          simp only [Params.urgency]
          linarith [humu, h1, h2]
        have hsq : (z s 1) ^ 2 ≤ 1 :=
          (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨hΩ.2.1, hΩ.2.2⟩)
        have hu_hi : P.urgency (z s 0) (z s 1) ≤ U := by
          rw [hU]
          simp only [Params.urgency]
          have g1 : P.kp * z s 0 ≤ P.kp * 1 := mul_le_mul_of_nonneg_left hΩ.1.2 hkp.le
          have g2 : P.kx * (z s 1) ^ 2 ≤ P.kx * 1 := mul_le_mul_of_nonneg_left hsq hkx0
          linarith
        have hu_pos : 0 < P.urgency (z s 0) (z s 1) := by linarith [hu_lo, hμ]
        have htanh : P.urgency (z s 0) (z s 1) * z s 1 -
            (P.urgency (z s 0) (z s 1) * z s 1) ^ 3 / 3 ≤
            tanh (P.urgency (z s 0) (z s 1) * z s 1) :=
          sub_pow_three_div_three_le_tanh (mul_nonneg hu_pos.le hxpos.le)
        have hu3 : P.urgency (z s 0) (z s 1) ^ 3 ≤ U ^ 3 :=
          pow_le_pow_left₀ hu_pos.le hu_hi 3
        have hx2 : (z s 1) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hxpos.le hxc 2
        have e1 : P.urgency (z s 0) (z s 1) ^ 3 * (z s 1) ^ 3 ≤ U ^ 3 * (z s 1) ^ 3 :=
          mul_le_mul_of_nonneg_right hu3 (pow_nonneg hxpos.le 3)
        have e2 : (z s 1) ^ 3 ≤ c ^ 2 * z s 1 := by
          calc (z s 1) ^ 3 = (z s 1) ^ 2 * z s 1 := by ring
            _ ≤ c ^ 2 * z s 1 := mul_le_mul_of_nonneg_right hx2 hxpos.le
        have e3 : U ^ 3 * (z s 1) ^ 3 ≤ U ^ 3 * (c ^ 2 * z s 1) :=
          mul_le_mul_of_nonneg_left e2 (pow_nonneg hU0.le 3)
        have hcube : (P.urgency (z s 0) (z s 1) * z s 1) ^ 3 ≤ U ^ 3 * (c ^ 2 * z s 1) := by
          calc (P.urgency (z s 0) (z s 1) * z s 1) ^ 3
              = P.urgency (z s 0) (z s 1) ^ 3 * (z s 1) ^ 3 := mul_pow _ _ _
            _ ≤ U ^ 3 * (z s 1) ^ 3 := e1
            _ ≤ U ^ 3 * (c ^ 2 * z s 1) := e3
        have hlin1 : z s 1 * μ ≤ z s 1 * (P.urgency (z s 0) (z s 1) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hu_lo]) hxpos.le
        have g1 : z s 1 * μ - U ^ 3 * (c ^ 2 * z s 1) / 3 ≤
            z s 1 * (P.urgency (z s 0) (z s 1) - 1) -
              (P.urgency (z s 0) (z s 1) * z s 1) ^ 3 / 3 := by
          linarith [hlin1, hcube]
        have g2 : z s 1 * (μ - U ^ 3 * c ^ 2 / 3) ≤
            z s 1 * (P.urgency (z s 0) (z s 1) - 1) -
              (P.urgency (z s 0) (z s 1) * z s 1) ^ 3 / 3 := by
          linarith [g1]
        have g3 : 0 < z s 1 * (μ - U ^ 3 * c ^ 2 / 3) := mul_pos hxpos hcsq'
        have hfin : 0 ≤ -z s 1 + tanh (P.urgency (z s 0) (z s 1) * z s 1) := by
          linarith [htanh, g2, g3]
        simpa only [Params.opinionRate] using div_nonneg hfin hτ.le)
    have h := hbar t ⟨ht, le_rfl⟩
    linarith
  have hneg : -1 / P.tau ≤ 0 := by
    have hτpos : (0:ℝ) < 1 / P.tau := div_pos one_pos hτ
    have heq : -1 / P.tau = -(1 / P.tau) := by ring
    rw [heq]
    exact neg_nonpos.mpr hτpos.le
  have hbase : ∀ t, 0 ≤ t → t ≤ T → z 0 1 * Real.exp (-1 / P.tau * T) ≤ z t 1 := by
    intro t ht htT
    have hop := (opinion_pos_of_pos P hδ.le hτ hkp.le hkx0 hu0 hz hz0 hx0 ht).1
    have hmono : Real.exp (-1 / P.tau * T) ≤ Real.exp (-1 / P.tau * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left htT hneg)
    have hmul : z 0 1 * Real.exp (-1 / P.tau * T) ≤ z 0 1 * Real.exp (-1 / P.tau * t) :=
      mul_le_mul_of_nonneg_left hmono hx0.le
    exact le_trans hmul hop
  refine ⟨min (z 0 1 * Real.exp (-1 / P.tau * T)) c,
    lt_min (mul_pos hx0 (Real.exp_pos _)) hcpos, fun t ht => ?_⟩
  rcases le_total t T with htT | htT
  · exact le_trans (min_le_left _ _) (hbase t ht htT)
  · exact le_trans (min_le_right _ _) (hbarrier t htT)

/-- Reflection across the indifferent axis. -/
private noncomputable def reflect (z : Fin 2 → ℝ) : Fin 2 → ℝ := ![z 0, -z 1]

@[simp] private theorem reflect_apply_zero (z : Fin 2 → ℝ) : reflect z 0 = z 0 := by
  simp [reflect]

@[simp] private theorem reflect_apply_one (z : Fin 2 → ℝ) : reflect z 1 = -z 1 := by
  simp [reflect]

/-- Reflection is an involution. -/
private theorem reflect_reflect (z : Fin 2 → ℝ) : reflect (reflect z) = z := by
  simp only [reflect]
  funext i
  fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.isValue]

/-- Reflection is continuous. -/
private theorem continuous_reflect : Continuous reflect := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · have h : Continuous fun z : Fin 2 → ℝ => z 0 := continuous_apply 0
    simpa [reflect, Fin.zero_eta, Fin.isValue] using h
  · have h : Continuous fun z : Fin 2 → ℝ => z 1 := continuous_apply 1
    simpa [reflect, Fin.mk_one, Fin.isValue] using h.neg

/-- The reflected field: conjugation by reflection turns the cooperative field competitive. -/
private noncomputable def G (P : Params) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![P.infectionRate (z 0) (-z 1), P.opinionRate (z 0) (z 1)]

@[simp] private theorem G_apply_zero (P : Params) (z : Fin 2 → ℝ) :
    G P z 0 = P.infectionRate (z 0) (-z 1) := by
  simp [G]

@[simp] private theorem G_apply_one (P : Params) (z : Fin 2 → ℝ) :
    G P z 1 = P.opinionRate (z 0) (z 1) := by
  simp [G]

/-- The Jacobian of the reflected field. -/
private theorem hasFDerivAt_G (P : Params) (z : Fin 2 → ℝ) :
    HasFDerivAt (G P) (LinearMap.toContinuousLinearMap (Matrix.toLin'
      !![P.beta * (1 - z 1) * (1 - 2 * z 0) - P.delta, -P.beta * (1 - z 0) * z 0;
        (1 - tanh (P.urgency (z 0) (z 1) * z 1) ^ 2) * P.kp * z 1 / P.tau,
        (-1 + (1 - tanh (P.urgency (z 0) (z 1) * z 1) ^ 2) *
          (P.urgency (z 0) (z 1) + 2 * P.kx * z 1 ^ 2)) / P.tau])) z := by
  have hX := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) z
  have hY := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) z
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun w => G P w 0) _ _
    simp only [G_apply_zero, Params.infectionRate]
    convert ((((hY.neg.const_add 1).const_mul P.beta).fun_mul (hX.const_sub 1)).fun_mul
      hX).fun_sub (hX.const_mul P.delta) using 1
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring
  · change HasFDerivAt (fun w => G P w 1) _ _
    simp only [G_apply_one, Params.opinionRate, Params.urgency, div_eq_mul_inv]
    have hg := (((hX.const_mul P.kp).fun_add ((hY.pow 2).const_mul P.kx)).add_const
      P.u0).fun_mul hY
    have ht : HasFDerivAt (fun w : Fin 2 → ℝ => tanh ((P.kp * w 0 + P.kx * w 1 ^ 2 + P.u0) * w 1))
        _ z := (hasDerivAt_tanh _).comp_hasFDerivAt z hg
    convert (hY.fun_neg.fun_add ht).mul_const P.tau⁻¹ using 1
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring

/-- The reflected field is `C¹`. -/
private theorem contDiff_G (P : Params) : ContDiff ℝ 1 (G P) := by
  have h0 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z 0) := contDiff_pi.1 contDiff_id 0
  have h1 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z 1) := contDiff_pi.1 contDiff_id 1
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · change ContDiff ℝ 1 (fun z => G P z 0)
    simp only [G_apply_zero, Params.infectionRate]
    exact (((contDiff_const.mul (contDiff_const.add h1.neg)).mul (contDiff_const.sub h0)).mul
      h0).sub (contDiff_const.mul h0)
  · change ContDiff ℝ 1 (fun z => G P z 1)
    simp only [G_apply_one, Params.opinionRate, Params.urgency]
    exact (h1.neg.add (contDiff_tanh.comp ((((contDiff_const.mul h0).add
      (contDiff_const.mul (h1.pow 2))).add contDiff_const).mul h1))).div_const _

/-- The reflected field is competitive on `(0, 1) × (-∞, 0)`. -/
private theorem hcomp_G (P : Params) (hδ : 0 < P.delta) (hkp : 0 < P.kp)
    (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta) (hτ : 0 < P.tau) :
    ∀ z ∈ {z : Fin 2 → ℝ | z 0 ∈ Ioo 0 1 ∧ z 1 < 0},
      fderiv ℝ (G P) z (Pi.single 1 1) 0 ≤ 0 ∧
      fderiv ℝ (G P) z (Pi.single 0 1) 1 ≤ 0 := by
  intro z hz
  obtain ⟨hz0, hz1⟩ := hz
  have hβ : 0 < P.beta := beta_pos P hδ hkp hA hβs
  have hJ := hasFDerivAt_G P z
  have e01 : fderiv ℝ (G P) z (Pi.single 1 1) 0 = -(P.beta * (1 - z 0) * z 0) := by
    rw [hJ.fderiv]
    simp [Matrix.toLin'_apply]
  have e10 : fderiv ℝ (G P) z (Pi.single 0 1) 1 =
      (1 - tanh (P.urgency (z 0) (z 1) * z 1) ^ 2) * P.kp * z 1 / P.tau := by
    rw [hJ.fderiv]
    simp [Matrix.toLin'_apply]
  refine ⟨?_, ?_⟩
  · rw [e01]
    exact neg_nonpos.mpr (mul_pos (mul_pos hβ (sub_pos.mpr hz0.2)) hz0.1).le
  · rw [e10]
    have ht1 : tanh (P.urgency (z 0) (z 1) * z 1) < 1 := tanh_lt_one _
    have ht2 : -1 < tanh (P.urgency (z 0) (z 1) * z 1) := neg_one_lt_tanh _
    have ht3 : (0:ℝ) < 1 - tanh (P.urgency (z 0) (z 1) * z 1) ^ 2 := by
      nlinarith [ht1, ht2]
    have hnpos : (1 - tanh (P.urgency (z 0) (z 1) * z 1) ^ 2) * P.kp * z 1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht3.le hkp.le) hz1.le
    exact div_nonpos_of_nonpos_of_nonneg hnpos hτ.le

/-- The reflected trajectory solves the reflected field. -/
private theorem eta_hasDerivAt (P : Params)
    {z : ℝ → Fin 2 → ℝ} (hz : IsForwardSolution P.field z) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => reflect (z s)) (G P (reflect (z t))) t := by
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · have h := (hasDerivAt_pi.1 (hz t ht)) 0
    simpa [reflect_apply_zero, reflect_apply_one, G_apply_zero, field_apply_zero,
      Fin.zero_eta, Fin.isValue] using h
  · have h1 : HasDerivAt (fun s => -(z s 1)) (-P.field (z t) 1) t :=
      ((hasDerivAt_pi.1 (hz t ht)) 1).neg
    simpa [reflect_apply_zero, reflect_apply_one, G_apply_one, field_apply_one,
      opinionRate_reflect, Fin.mk_one, Fin.isValue] using h1

namespace WantedExt.Biology.Epidemiology.OpinionDrivenSISWanted

/-- **Bistability: risk seekers converge to `OEE⁺`.** Let `δ > 0`, `τ_x > 0`, `k_p > 0`,
`0 ≤ k_x < 1 / 3`, `0 ≤ u_0 < 1`, `k_p + u_0 > 1`, `β̄ > β̄*` and `β̄* < 1`, and suppose the roots
of `f₂` in `(-1, 1) \ {0}` are exactly `x*₋ ≤ x*₊`. Then every forward solution `z` of the
NOD-SIS model with `p(0) ∈ (0, 1)` and `x(0) ∈ (0, 1)` converges to the risk-seeking equilibrium
`OEE⁺ = (1 - δ / (β̄ (1 + x*₊)), x*₊)`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Corollary IV.1 ii). -/
public theorem tendsto_oee_of_pos (P : Params) (hδ : 0 < P.delta) (hτ : 0 < P.tau)
    (hkp : 0 < P.kp) (hkx0 : 0 ≤ P.kx) (hkx : P.kx < 1 / 3) (hu0 : 0 ≤ P.u0)
    (hu1 : P.u0 < 1) (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta)
    (hβs1 : P.betaStar < 1) {xm xp : ℝ}
    (hle : xm ≤ xp) (hroots : P.opinionatedRoots = {xm, xp}) {z : ℝ → Fin 2 → ℝ}
    (hz : IsForwardSolution P.field z) (hp0 : z 0 0 ∈ Ioo 0 1) (hx0 : z 0 1 ∈ Ioo 0 1) :
    Tendsto z atTop (𝓝 (P.oee xp))
    := by
  have _ := hβs1
  have hz0 : z 0 ∈ stateSquare := mem_stateSquare.2
    ⟨⟨hp0.1.le, hp0.2.le⟩, ⟨by linarith [hx0.1], hx0.2.le⟩⟩
  obtain ⟨a, ha0, hpa⟩ := lower_p P hδ hτ hkp hkx0 hu0 hu1 hA hβs hz hz0 hp0 hx0.1
  obtain ⟨b, hb1, hpb⟩ := upper_p P hδ hτ hkp hA hβs hz hz0 hp0
  obtain ⟨Tg, hTg, hgate⟩ := gate_p P hδ hτ hkp hkx0 hu0 hA hβs hz hz0 hp0 hx0.1
  obtain ⟨c, hc0, hxc⟩ := persist_x P hδ hτ hkp hkx0 hu0 hA hβs hz hz0 hx0.1 hTg hgate
  have hUopen : IsOpen {z : Fin 2 → ℝ | z 0 ∈ Ioo 0 1 ∧ z 1 < 0} := by
    rw [Set.ofPred_and]
    exact IsOpen.inter (IsOpen.preimage (continuous_apply 0) isOpen_Ioo)
      (IsOpen.preimage (continuous_apply 1) isOpen_Iio)
  have hF : ContDiffOn ℝ 1 (G P) {z : Fin 2 → ℝ | z 0 ∈ Ioo 0 1 ∧ z 1 < 0} :=
    (contDiff_G P).contDiffOn
  have hcomp := hcomp_G P hδ hkp hA hβs hτ
  have hKU : Icc ![a, -1] ![b, -c] ⊆ {z : Fin 2 → ℝ | z 0 ∈ Ioo 0 1 ∧ z 1 < 0} := by
    intro y hy
    obtain ⟨hlo, hhi⟩ := hy
    have h0lo : a ≤ y 0 := by have h := hlo 0; simpa using h
    have h0hi : y 0 ≤ b := by have h := hhi 0; simpa using h
    have h1hi : y 1 ≤ -c := by have h := hhi 1; simpa using h
    exact ⟨⟨lt_of_lt_of_le ha0 h0lo, lt_of_le_of_lt h0hi hb1⟩,
      lt_of_le_of_lt h1hi (neg_lt_zero.mpr hc0)⟩
  have heta : ∀ t, 0 ≤ t → reflect (z t) ∈ Icc ![a, -1] ![b, -c] := by
    intro t ht
    constructor
    · intro i
      fin_cases i
      · simpa [Fin.zero_eta, Fin.isValue] using hpa t ht
      · have hx1 : z t 1 ≤ 1 := (traj_mem P hδ.le hτ hz hz0 ht).2.2
        simpa [Fin.mk_one, Fin.isValue] using (neg_le_neg_iff.mpr hx1)
    · intro i
      fin_cases i
      · simpa [Fin.zero_eta, Fin.isValue] using hpb t ht
      · simpa [Fin.mk_one, Fin.isValue] using (neg_le_neg_iff.mpr (hxc t ht))
  have hcurve : IsIntegralCurveOn (fun s => reflect (z s)) (fun _ => G P) (Ici 0) :=
    fun t ht => (eta_hasDerivAt P hz t ht).hasDerivWithinAt
  obtain ⟨q, hqK, hGq, hlim⟩ :=
    exists_tendsto_of_competitive (F := G P)
      (U := {z : Fin 2 → ℝ | z 0 ∈ Ioo 0 1 ∧ z 1 < 0}) (K := Icc ![a, -1] ![b, -c])
      (γ := fun s => reflect (z s)) hUopen hF hcomp isCompact_Icc hKU hcurve heta
  set L : Fin 2 → ℝ := reflect q with hLdef
  obtain ⟨hqlo, hqhi⟩ := hqK
  have q0lo : a ≤ q 0 := by have h := hqlo 0; simpa using h
  have q0hi : q 0 ≤ b := by have h := hqhi 0; simpa using h
  have q1lo : -1 ≤ q 1 := by have h := hqlo 1; simpa using h
  have q1hi : q 1 ≤ -c := by have h := hqhi 1; simpa using h
  have e0 : L 0 = q 0 := by rw [hLdef, reflect_apply_zero]
  have e1 : L 1 = -q 1 := by rw [hLdef, reflect_apply_one]
  have hGq0 : P.infectionRate (q 0) (-q 1) = 0 := by
    have h := congrFun hGq 0
    simpa [G_apply_zero] using h
  have hGq1 : P.opinionRate (q 0) (q 1) = 0 := by
    have h := congrFun hGq 1
    simpa [G_apply_one] using h
  have hFL0 : P.infectionRate (L 0) (L 1) = 0 := by rw [e0, e1]; exact hGq0
  have hFL1 : P.opinionRate (L 0) (L 1) = 0 := by
    rw [e0, e1, ← opinionRate_reflect, hGq1, neg_zero]
  have hFL : P.field L = 0 := (field_eq_zero_iff P L).mpr ⟨hFL0, hFL1⟩
  have hzlim : Tendsto z atTop (𝓝 L) := by
    have hlim2 : Tendsto (fun s => reflect (reflect (z s))) atTop (𝓝 (reflect q)) :=
      (continuous_reflect.tendsto q).comp hlim
    have heq : (fun s => reflect (reflect (z s))) = z := by
      funext s
      exact reflect_reflect (z s)
    rw [heq] at hlim2
    exact hlim2
  have hLΩ : L ∈ stateSquare := by
    rw [mem_stateSquare]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [e0]; exact le_trans ha0.le q0lo
    · rw [e0]; exact le_trans q0hi hb1.le
    · rw [e1]
      have hc1 : (-c : ℝ) < 1 := by linarith [hc0]
      linarith [q1hi, hc1]
    · rw [e1]
      linarith [q1lo]
  obtain ⟨hxm, -, hset, -, -, -⟩ :=
    equilibriaIn_eq_of_two_roots P hδ hτ.ne' hkx.le hu1 hA hβs hle hroots
  have hLmem : L ∈ equilibriaIn P := ⟨hLΩ, hFL⟩
  rw [hset] at hLmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hLmem
  have hL0 : a ≤ L 0 := by rw [e0]; exact q0lo
  have hL1 : c ≤ L 1 := by rw [e1]; linarith [q1hi]
  have hne_iife : L ≠ iife := by
    intro h
    have h0 : L 0 = 0 := by rw [h]; simp [iife]
    linarith [hL0, ha0, h0]
  have hne_iee : L ≠ P.iee := by
    intro h
    have h1 : L 1 = 0 := by rw [h]; simp [Params.iee]
    linarith [hL1, hc0, h1]
  have hne_xm : L ≠ P.oee xm := by
    intro h
    have h1 : L 1 = xm := by rw [h]; simp [Params.oee]
    linarith [hL1, hc0, hxm, h1]
  rcases hLmem with h | h | h | h
  · exact absurd h hne_iife
  · exact absurd h hne_iee
  · rw [h] at hzlim
    exact hzlim
  · exact absurd h hne_xm

end WantedExt.Biology.Epidemiology.OpinionDrivenSISWanted
