/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FearRefugeAdditionalFood
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Tests for the predator–prey model with fear, prey refuge and additional food, at the
source's Table 1 parameters (where `ū = 19` and `s = 11/20`) and at two variants, one with a small
conversion coefficient `c = 1/10` and one with `A = 275`: the standing assumptions hold, `E₀` is
unstable, `E₁` is unstable at Table 1 but locally exponentially stable with `c = 1/10`, no
prey-free equilibrium exists at Table 1 since `μ₁ s = 11/200` exceeds `c a η A = 81/2500`, and
with `A = 275` the prey-free state is `E₂ = (0, 10)`, which is locally exponentially stable.

An independent rational parameter choice puts a transverse Hopf point at `(u, v, ω) = (1, 1, 1)`.
The last example obtains nonconstant periodic solutions with periods approaching `2π / √(63/32)`
without assuming any of the Hopf hypotheses. -/

@[expose] public section

namespace DomainsTest.Biology.Ecology.FearRefugeAdditionalFood

open Domains.Biology.Ecology.FearRefugeAdditionalFood MathlibExt.Analysis.ODE

/-- **Table 1 parameters.** `r = 1`, `ω = 10`, `a = 0.36`, `m = 0.42`, `b = 0.5`, `α = 0.5`,
`η = 0.05`, `A = 2`, `d = 0.05`, `p = 0.05`, `c = 0.9`, `l = 0.005`, `μ₁ = 0.1`, `μ₂ = 0.05`.

Source: S. Saha, S. Pal and R. Melnik, arXiv:2310.01392v3, Table 1. -/
noncomputable def table1 : Params :=
  { r := 1, d := 0.05, p := 0.05, a := 0.36, m := 0.42, b := 0.5, α := 0.5, η := 0.05, A := 2,
    c := 0.9, μ₁ := 0.1, μ₂ := 0.05, ω := 10, l := 0.005 }

private theorem table1_admissible : table1.Admissible := by
  constructor <;> norm_num [table1]

private theorem table1_uBar : table1.uBar = 19 := by norm_num [Params.uBar, table1]

private theorem table1_s : table1.s = 11 / 20 := by norm_num [Params.s, table1]

example : ¬ IsLyapunovStable table1.field Params.e₀ :=
  Params.not_isLyapunovStable_e₀ table1_admissible

-- At Table 1 the predator invades the predator-free state: `μ₁ s - c a η A = 0.0226` is less
-- than `(c a - μ₁) (1 - m) ū = 2.46848`, and `a = 0.36` exceeds `a_TC₁`.
example : ¬ IsLyapunovStable table1.field table1.e₁ :=
  (Params.e₁_stability table1_admissible).2.1 (by
    rw [table1_uBar, table1_s]
    norm_num [table1])

example : table1.aTC₁ < table1.a := by
  have h := (Params.e₁_stability table1_admissible).2.2.1
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with hlt | heq
  · have := h.1 hlt
    rw [table1_uBar, table1_s] at this
    norm_num [table1] at this
  · rw [Params.aTC₁, table1_uBar, table1_s] at heq
    norm_num [table1] at heq

-- No prey-free equilibrium at Table 1: `μ₁ s = 0.055` is not below `c a η A = 0.0324`.
example : ¬ ∃ v, 0 < v ∧ table1.field ![0, v] = 0 := by
  rw [(Params.preyFree table1_admissible).1, table1_s]
  norm_num [table1]

/-- Table 1 with `c = 0.1`, so that `c a = 0.036 < μ₁`. -/
noncomputable def lowConversion : Params := { table1 with c := 0.1 }

-- With `c = 0.1`, `(c a - μ₁) (1 - m) ū < 0 < μ₁ s - c a η A`, so `E₁` is locally exponentially
-- stable.
example : IsLocallyExponentiallyStable lowConversion.field lowConversion.e₁ := by
  have hP : lowConversion.Admissible := by
    constructor <;> norm_num [lowConversion, table1]
  refine (Params.e₁_stability hP).1 ?_
  have hu : lowConversion.uBar = 19 := by norm_num [Params.uBar, lowConversion, table1]
  have hs : lowConversion.s = 11 / 20 := by norm_num [Params.s, lowConversion, table1]
  rw [hu, hs]
  norm_num [lowConversion, table1]

/-- Table 1 with `A = 275`, so that `μ₁ s = 0.7375 < c a η A = 4.455`. -/
noncomputable def moreFood : Params := { table1 with A := 275 }

private theorem moreFood_admissible : moreFood.Admissible := by
  constructor <;> norm_num [moreFood, table1]

private theorem moreFood_exists :
    moreFood.μ₁ * moreFood.s < moreFood.c * moreFood.a * moreFood.η * moreFood.A := by
  norm_num [Params.s, moreFood, table1]

-- With `A = 275`, a prey-free equilibrium exists.
example : ∃ v, 0 < v ∧ moreFood.field ![0, v] = 0 :=
  (Params.preyFree moreFood_admissible).1.2 moreFood_exists

-- It is `(0, 10)`: `c a η A · 10 / (s + 10 l) = 44.55 / 7.425 = 6 = 10 μ₁ + 100 μ₂`.
private theorem moreFood_field : moreFood.field ![0, 10] = 0 := by
  funext i
  fin_cases i <;> norm_num [Params.field, Params.den, Params.s, moreFood, table1]

-- So `ṽ = 10`, where the stability expression is positive and `E₂` is locally exponentially
-- stable.
example : IsLocallyExponentiallyStable moreFood.field moreFood.e₂ := by
  have hv : moreFood.vTilde = 10 :=
    (((Params.preyFree moreFood_admissible).2 moreFood_exists).2.2 10 (by norm_num)
      moreFood_field).symm
  refine (Params.e₂_stability moreFood_admissible moreFood_exists).1 ?_
  rw [hv]
  norm_num [Params.e₂Expr, Params.s, moreFood, table1]

end DomainsTest.Biology.Ecology.FearRefugeAdditionalFood

end

namespace DomainsTest.Biology.Ecology.FearRefugeAdditionalFood.Hopf

open Filter Topology
open Domains.Biology.Ecology.FearRefugeAdditionalFood

private noncomputable def critical : Params :=
  { r := 6, d := 3 / 4, p := 1 / 4, a := 8, m := 1 / 2, b := 1, α := 1,
    η := 1 / 4, A := 1, c := 1 / 2, μ₁ := 23 / 16, μ₂ := 1 / 16, ω := 1, l := 1 / 4 }

private theorem crit_adm : critical.Admissible := by constructor <;> norm_num [critical]

-- Solve the two per-capita equilibrium equations for prey and fear in terms of predator biomass.
private noncomputable def prey (v : ℝ) := (v ^ 2 + 28 * v + 51) / (2 * (41 - v))
private noncomputable def foodDen (v : ℝ) := v ^ 3 - 46 * v ^ 2 + 1249 * v + 396
private noncomputable def fear (v : ℝ) := (16 * (41 - v) * (v + 4) / foodDen v - 1) / v
private noncomputable def stateAt (v : ℝ) : Fin 2 → ℝ := ![prey v, v]

private theorem one_values : prey 1 = 1 ∧ fear 1 = 1 := by norm_num [prey, fear, foodDen]

private theorem fear_smooth : ContDiffAt ℝ 1 fear 1 := by
  unfold fear foodDen
  fun_prop (disch := norm_num)

private theorem fear_deriv : HasDerivAt fear (-(21 / 10)) 1 := by
  have h := hasDerivAt_id' (𝕜 := ℝ) 1
  have hb : HasDerivAt foodDen 1160 1 := by
    have hb := (((h.pow 3).sub ((h.pow 2).const_mul 46)).add (h.const_mul 1249)).add_const 396
    apply hb.congr_deriv
    norm_num
  apply ((((((h.const_sub 41).const_mul 16).mul (h.add_const 4)).div hb
    (by norm_num [foodDen])).sub_const 1).div h one_ne_zero).congr_deriv
  norm_num [foodDen]

private theorem prey_deriv : HasDerivAt prey (2 / 5) 1 := by
  have h := hasDerivAt_id' (𝕜 := ℝ) 1
  apply ((((h.pow 2).add (h.const_mul 28)).add_const 51).div
    ((h.const_sub 41).const_mul 2) (by norm_num)).congr_deriv
  norm_num

private theorem coexistence : ∀ᶠ v in 𝓝 (1 : ℝ),
    ({ critical with ω := fear v } : Params).field (stateAt v) = 0 ∧ 0 < prey v ∧ 0 < v := by
  have hpos : 0 < prey 1 := one_values.1.symm ▸ one_pos
  have hD : Continuous foodDen := by unfold foodDen; fun_prop
  filter_upwards [prey_deriv.continuousAt.eventually (lt_mem_nhds hpos),
    Ioo_mem_nhds (a := (0 : ℝ)) (b := 2) (x := 1) (by norm_num) (by norm_num),
    hD.continuousAt.eventually_ne (by norm_num [foodDen] : foodDen 1 ≠ 0)] with v hu hv hB
  have hn : 41 - v ≠ 0 := by linarith [hv.2]
  have hv4 : v + 4 ≠ 0 := by linarith [hv.1]
  have den : critical.den (stateAt v) = 16 * (v + 4) / (41 - v) := by
    simp only [critical, Params.den, Params.s, stateAt, Matrix.cons_val_zero, Matrix.cons_val_one,
      prey]
    field_simp
    ring
  have birth : 1 + fear v * v = 16 * (41 - v) * (v + 4) / foodDen v := by
    unfold fear
    rw [div_mul_cancel₀ _ hv.1.ne']
    ring
  refine ⟨?_, hu, hv.1⟩
  funext i
  rw [Params.field_eq_mul_rate]
  suffices h : ({ critical with ω := fear v } : Params).rate i (stateAt v) = 0 by simp [h]
  fin_cases i
  · change 6 / (1 + fear v * v) - 3 / 4 - 1 / 4 * prey v - 8 * (1 - 1 / 2) * v /
      critical.den (stateAt v) = 0
    rw [den, birth]
    unfold prey
    field_simp
    unfold foodDen
    ring
  · change 1 / 2 * 8 * ((1 - 1 / 2) * prey v + 1 / 4 * 1) / critical.den (stateAt v) -
      23 / 16 - 1 / 16 * v = 0
    rw [den]
    unfold prey
    field_simp
    ring

private noncomputable def branchTrace (v : ℝ) :=
  (({ critical with ω := fear v } : Params).jac (stateAt v)).trace

-- This is a transverse crossing, not merely an imaginary pair at one equilibrium.
private theorem trace_deriv : HasDerivAt branchTrace (51 / 320) 1 := by
  let D := fun v => 5 / 4 + (1 / 2) * prey v + (1 / 4) * v
  have h := hasDerivAt_id' (𝕜 := ℝ) 1
  have hu := prey_deriv.const_mul (1 / 2)
  have hD : HasDerivAt D (9 / 20) 1 := by
    apply ((hu.const_add (5 / 4)).add (h.const_mul (1 / 4))).congr_deriv
    norm_num
  have hn : D 1 ^ 2 ≠ 0 := by norm_num [D, one_values.1]
  have h1 := (hasDerivAt_const (1 : ℝ) (6 : ℝ)).div ((fear_deriv.mul h).const_add 1)
    (by norm_num [one_values.2])
  have h2 := ((h.const_mul 4).mul ((h.const_mul (1 / 4)).const_add (5 / 4))).div (hD.pow 2) hn
  have h3 := (((hu.add_const (1 / 4)).const_mul 4).mul (hu.const_add (5 / 4))).div (hD.pow 2) hn
  have ht := ((((h1.sub h2).sub_const (3 / 4)).sub hu).add
    ((h3.sub_const (23 / 16)).sub (h.const_mul (1 / 8)))).congr_deriv (g' := 51 / 320)
    (by norm_num [D, one_values.1, one_values.2, Pi.pow_apply])
  apply ht.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro v
  simp [branchTrace, Matrix.trace_fin_two, Params.jac, Params.den, Params.s, critical, stateAt, D]
  ring_nf

private theorem critical_data :
    (critical.jac ![1, 1]).trace = 0 ∧ (critical.jac ![1, 1]).det = 63 / 32 := by
  norm_num [Matrix.trace_fin_two, Matrix.det_fin_two, critical, Params.jac, Params.den, Params.s]

-- Apply the public theorem at an actual crossing. All model and branch hypotheses are discharged.
example (ε : ℝ) (hε : 0 < ε) : ∃ w T : ℝ, ∃ γ : ℝ → Fin 2 → ℝ,
    |w - 1| < ε ∧ 0 < T ∧ |T - 2 * Real.pi / Real.sqrt (63 / 32)| < ε ∧
    (∀ t, HasDerivAt γ (({ critical with ω := w } : Params).field (γ t)) t) ∧
    Function.Periodic γ T ∧ (∃ t, γ t ≠ γ 0) ∧ ∀ t, dist (γ t) ![1, 1] < ε := by
  have hd := fear_smooth.hasStrictDerivAt fear_deriv one_ne_zero
  have hn : -(21 / 10 : ℝ) ≠ 0 := by norm_num
  let v := hd.localInverse fear (-(21 / 10)) 1 hn
  have hv : HasDerivAt v (-(21 / 10))⁻¹ 1 := by
    simpa only [one_values.2] using (hd.to_localInverse hn).hasDerivAt
  have hv1 : v 1 = 1 := by
    simpa only [one_values.2] using (hd.eventually_left_inverse hn).self_of_nhds
  have hright : ∀ᶠ w in 𝓝 (1 : ℝ), fear (v w) = w := by
    simpa only [one_values.2] using hd.eventually_right_inverse hn
  have hvt : Tendsto v (𝓝 1) (𝓝 1) := by simpa only [hv1] using hv.continuousAt.tendsto
  let x := fun w => stateAt (v w)
  have hx1 : x 1 = ![1, 1] := by simp [x, stateAt, hv1, one_values.1]
  have hx : ContinuousAt x 1 := by
    have hprey := prey_deriv.continuousAt.tendsto.comp hvt
    rw [continuousAt_pi]
    intro i
    fin_cases i
    · simpa [x, stateAt, hv1, ContinuousAt, Function.comp_def] using hprey
    · exact hv.continuousAt
  have he : ∀ᶠ w in 𝓝 (1 : ℝ), ({ critical with ω := w } : Params).field (x w) = 0 ∧
      0 < x w 0 ∧ 0 < x w 1 := by
    filter_upwards [hvt.eventually coexistence, hright] with w he hw
    rw [hw] at he
    exact he
  have ht := (trace_deriv.comp_of_eq 1 hv hv1.symm).congr_of_eventuallyEq (f₁ := fun w =>
    (({ critical with ω := w } : Params).jac (x w)).trace) (hright.mono fun w hw => by
      change _ = (({ critical with ω := fear (v w) } : Params).jac (x w)).trace
      rw [hw])
  have hdet := critical_data.2
  have hcrit : ({ critical with ω := (1 : ℝ)} : Params) = critical := rfl
  have H := WantedExt.Biology.Ecology.FearRefugeAdditionalFoodWanted.hopf_bifurcation critical
    crit_adm x (ωH := 1) one_pos hx he (by rw [hcrit, hx1]; exact critical_data.1)
    (by rw [hcrit, hx1, hdet]; norm_num) (by rw [ht.deriv]; norm_num) ε hε
  simpa only [hx1, hcrit, hdet, Function.Periodic] using H

end DomainsTest.Biology.Ecology.FearRefugeAdditionalFood.Hopf
