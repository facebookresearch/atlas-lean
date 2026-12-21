/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variable input-output multiplier in a roundabout economy

`WantedExt.Economics.VariableInputOutputMultiplierWanted.roundaboutF` is the CES aggregator,
`WantedExt.Economics.VariableInputOutputMultiplierWanted.inputShare` is the input share, and
`WantedExt.Economics.VariableInputOutputMultiplierWanted.ioMultiplier` is the output elasticity.

## Main results

`WantedExt.Economics.VariableInputOutputMultiplierWanted.variableInputOutputMultiplier`
proves the reciprocal-share identity, steady-state normalization, elasticity, and second
log-derivative identities on the given open interval. Fermat's theorem yields the first-order
condition and the envelope identity, without differentiating the optimizer. The resulting
explicit multiplier formula supplies its derivative.

Source: D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic
shocks: beyond Hulten's theorem", Econometrica 87(4):1155–1203, 2019,
https://doi.org/10.3982/ECTA15202: Section 3.2, the roundabout economy, equation
(7) and Proposition 6 (variable IO multiplier).
-/

@[expose] public section

namespace WantedExt.Economics.VariableInputOutputMultiplierWanted

noncomputable def roundaboutF (ω ρ u : ℝ) : ℝ :=
  Real.rpow (ω + (1 - ω) * Real.rpow u ρ) (1 / ρ)

noncomputable def inputShare (ybar xbar ω ρ : ℝ) (xOpt : ℝ → ℝ) (A : ℝ) : ℝ :=
  xOpt A / (ybar * A * roundaboutF ω ρ (xOpt A / xbar))

noncomputable def ioMultiplier (Y : ℝ → ℝ) (A : ℝ) : ℝ :=
  A * deriv Y A / Y A

open Filter
open scoped Topology

private lemma cesFacts (ω ρ u : ℝ) (hω : 0 < ω) (hω1 : ω < 1)
    (hρ : ρ ≠ 0) (hu : 0 < u) :
    0 < roundaboutF ω ρ u ∧
    HasDerivAt (roundaboutF ω ρ)
      ((1 - ω) * (u / roundaboutF ω ρ u) ^ (ρ - 1)) u := by
  have hB : 0 < ω + (1 - ω) * u ^ ρ :=
    add_pos hω (mul_pos (sub_pos.mpr hω1) (Real.rpow_pos_of_pos hu ρ))
  have hF : 0 < roundaboutF ω ρ u := Real.rpow_pos_of_pos hB _
  refine ⟨hF, ?_⟩
  have hd := ((Real.hasDerivAt_rpow_const (p := ρ) (Or.inl hu.ne')).const_mul
    (1 - ω)).const_add ω
  have hdF := hd.rpow_const (p := 1 / ρ) (Or.inl hB.ne')
  have he : (1 / ρ - 1) = -(1 / ρ * (ρ - 1)) := by field_simp; ring_nf
  have hpower : (ω + (1 - ω) * u ^ ρ) ^ (1 / ρ - 1) =
      ((roundaboutF ω ρ u) ^ (ρ - 1))⁻¹ := by
    rw [he, Real.rpow_neg hB.le, Real.rpow_mul hB.le]
    rfl
  convert hdF using 1
  · rfl
  · rw [Real.div_rpow hu.le hF.le, hpower]
    field_simp

private lemma optimizerCondition (ω ρ ybar xbar A x V : ℝ)
    (hω : 0 < ω) (hω1 : ω < 1) (hρ : ρ ≠ 0)
    (hybar : 0 < ybar) (hxbar : xbar = (1 - ω) * ybar) (hx : 0 < x)
    (hV : V = ybar * A * roundaboutF ω ρ (x / xbar) - x)
    (hmax : ∀ z : ℝ, 0 < z → ybar * A * roundaboutF ω ρ (z / xbar) - z ≤ V) :
    A * ((x / xbar) / roundaboutF ω ρ (x / xbar)) ^ (ρ - 1) = 1 := by
  have hb : 0 < xbar := hxbar ▸ mul_pos (sub_pos.mpr hω1) hybar
  have hu : 0 < x / xbar := div_pos hx hb
  have hloc : IsLocalMax (fun u => ybar * A * roundaboutF ω ρ u - xbar * u)
      (x / xbar) := by
    filter_upwards [eventually_gt_nhds hu] with u hu
    have h := hmax (xbar * u) (mul_pos hb hu)
    simpa [hV, mul_div_cancel_left₀, hb.ne', mul_div_cancel₀] using h
  have hd := ((cesFacts ω ρ (x / xbar) hω hω1 hρ hu).2.const_mul
    (ybar * A)).sub ((hasDerivAt_id (x / xbar)).const_mul xbar)
  have hz := hloc.hasDerivAt_eq_zero hd
  rw [hxbar] at hz
  have hn : ybar * (1 - ω) ≠ 0 := mul_ne_zero hybar.ne' (sub_pos.mpr hω1).ne'
  apply (mul_left_cancel₀ hn)
  rw [hxbar]
  nlinarith [hz]

private lemma envelope (ω ρ ybar xbar : ℝ) (J : Set ℝ) (hJ : IsOpen J)
    (xOpt Y : ℝ → ℝ) (hx : ∀ A ∈ J, 0 < xOpt A)
    (hY : ∀ A ∈ J, Y A = ybar * A * roundaboutF ω ρ (xOpt A / xbar) - xOpt A)
    (hm : ∀ A ∈ J, ∀ z : ℝ, 0 < z →
      ybar * A * roundaboutF ω ρ (z / xbar) - z ≤ Y A)
    (hd : DifferentiableOn ℝ Y J) (A : ℝ) (hA : A ∈ J) :
    deriv Y A = ybar * roundaboutF ω ρ (xOpt A / xbar) := by
  have hf : HasDerivAt (fun t => ybar * t * roundaboutF ω ρ (xOpt A / xbar) - xOpt A)
      (ybar * roundaboutF ω ρ (xOpt A / xbar)) A := by
    convert (((hasDerivAt_id A).const_mul ybar).mul_const
      (roundaboutF ω ρ (xOpt A / xbar))).sub_const (xOpt A) using 1
    · funext t
      dsimp only [id_eq]
    · ring_nf
  have hmin : IsLocalMin
      (fun t => Y t - (ybar * t * roundaboutF ω ρ (xOpt A / xbar) - xOpt A)) A := by
    filter_upwards [hJ.mem_nhds hA] with t ht
    rw [hY A hA, sub_self]
    exact sub_nonneg.mpr (hm t ht (xOpt A) (hx A hA))
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero
    ((hd.differentiableAt (hJ.mem_nhds hA)).hasDerivAt.sub hf))

private lemma sharePower (ω θ ρ u F A : ℝ) (hu : 0 < u) (hF : 0 < F)
    (hA : 0 < A) (hθ : 0 < θ) (hρ : ρ = (θ - 1) / θ)
    (hfoc : A * (u / F) ^ (ρ - 1) = 1) :
    (1 - ω) * u / (A * F) = (1 - ω) * A ^ (θ - 1) := by
  have hr : (ρ - 1) * (-(θ - 1)) = ρ := by rw [hρ]; field_simp; ring_nf
  have hi : (u / F) ^ (ρ - 1) = A⁻¹ := by
    apply (mul_left_cancel₀ hA.ne')
    simp [hfoc, hA.ne']
  have hp := congrArg (fun z : ℝ => z ^ (-(θ - 1))) hi
  rw [← Real.rpow_mul (div_pos hu hF).le, hr, ← Real.rpow_neg_one A,
    ← Real.rpow_mul hA.le] at hp
  have he : (-1 : ℝ) * (-(θ - 1)) = θ - 1 := by ring_nf
  rw [he, Real.div_rpow hu.le hF.le] at hp
  have hp1 : (u / F) ^ (ρ - 1) = (u ^ ρ / F ^ ρ) / (u / F) := by
    rw [Real.rpow_sub (div_pos hu hF) ρ 1, Real.rpow_one,
      Real.div_rpow hu.le hF.le]
  rw [hp1] at hfoc
  have hAF : A * F * u ^ ρ = u * F ^ ρ := by
    field_simp at hfoc
    nlinarith [hfoc]
  have hn : F ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hF ρ).ne'
  rw [← hp]
  field_simp
  nlinarith [congrArg (fun t => (1 - ω) * t) hAF]

private lemma logSecond (Y : ℝ → ℝ) (J : Set ℝ) (hJ : IsOpen J)
    (hYpos : ∀ A ∈ J, 0 < Y A) (hYdiff : DifferentiableOn ℝ Y J)
    (A : ℝ) (hA : 0 < A) (hAJ : A ∈ J)
    (hξ : DifferentiableAt ℝ (ioMultiplier Y) A) :
    deriv (deriv (fun t => Real.log (Y (Real.exp t)))) (Real.log A) =
      A * deriv (ioMultiplier Y) A := by
  have hE : Real.exp (Real.log A) ∈ J := by simpa [Real.exp_log hA] using hAJ
  have heq : deriv (fun t => Real.log (Y (Real.exp t))) =ᶠ[𝓝 (Real.log A)]
      (fun t => ioMultiplier Y (Real.exp t)) := by
    filter_upwards [(Real.continuous_exp.continuousAt).preimage_mem_nhds
      (hJ.mem_nhds hE)] with t ht
    have hd := ((hYdiff.differentiableAt (hJ.mem_nhds ht)).hasDerivAt.comp t
      (Real.hasDerivAt_exp t)).log (hYpos _ ht).ne'
    have he := hd.deriv
    dsimp only [Function.comp_apply] at he
    rw [he]
    unfold ioMultiplier
    ring_nf
  have hdξ : HasDerivAt (ioMultiplier Y)
      (deriv (ioMultiplier Y) (Real.exp (Real.log A))) (Real.exp (Real.log A)) := by
    simpa [Real.exp_log hA] using hξ.hasDerivAt
  rw [heq.deriv_eq]
  simpa [Real.exp_log hA, mul_comm, Function.comp_def] using
    (hdξ.comp (Real.log A) (Real.hasDerivAt_exp (Real.log A))).deriv

/-- **Variable input-output multiplier in a roundabout economy.** Fix `ω ∈ (0, 1)`
and `θ > 0` with `θ ≠ 1`, and put `ρ = (θ - 1) / θ` (hence `ρ < 1` and `ρ ≠ 0`).
Gross output is `ybar * A * F (z / xbar)` with the CES aggregator
`F u = (ω + (1 - ω) * u ^ ρ) ^ (1 / ρ)`, where `z > 0` is the good used as input
and `xbar = (1 - ω) * ybar` is the steady-state normalization. Net output is the
efficient maximum `Y A = max_{z > 0} (ybar * A * F (z / xbar) - z)`, attained at a
unique point `xOpt A`, and the input-output multiplier is `ξ = ∂ log Y / ∂ log A`.
On an open interval `J` of technologies containing `1` on which `Y` is twice
differentiable, with `s A = xOpt A / (ybar * A * F (xOpt A / xbar))` the input
share of gross output: `ξ = 1 / (1 - s)` with `ξ = 1 / ω` at `A = 1`;
`∂ log ξ / ∂ log A = (ξ - 1) * (θ - 1)`; and
`∂² log Y / ∂ (log A)² = ∂ ξ / ∂ log A = ξ * (ξ - 1) * (θ - 1)`.

Log-derivatives `∂ log f / ∂ log A` are rendered as `A * deriv f A / f A` (and
`∂ ξ / ∂ log A` as `A * deriv ξ A`); the second log-derivative of `Y` is the
second derivative of `t ↦ Real.log (Y (Real.exp t))` at `Real.log A`. Positivity
of `ybar`, of technologies in `J`, of `Y` on `J`, and the maximizer are supplied
as domain conditions for the logarithms and shares.

Source: D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic
shocks: beyond Hulten's theorem", Econometrica 87(4):1155–1203, 2019,
https://doi.org/10.3982/ECTA15202: Section 3.2, the roundabout economy, equation
(7) and Proposition 6 (variable IO multiplier). -/
public theorem variableInputOutputMultiplier
    (ω θ ρ ybar xbar : ℝ)
    (hω0 : 0 < ω) (hω1 : ω < 1)
    (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (hρ : ρ = (θ - 1) / θ)
    (hybar : 0 < ybar)
    (hxbar : xbar = (1 - ω) * ybar)
    (J : Set ℝ)
    (hJopen : IsOpen J)
    (h1J : 1 ∈ J)
    (hJord : Set.OrdConnected J)
    (hJpos : ∀ A ∈ J, 0 < A)
    (xOpt Y : ℝ → ℝ)
    (hxOpt_pos : ∀ A ∈ J, 0 < xOpt A)
    (hY_eq : ∀ A ∈ J,
      Y A = ybar * A * roundaboutF ω ρ (xOpt A / xbar) - xOpt A)
    (hmax : ∀ A ∈ J, ∀ z : ℝ, 0 < z →
      ybar * A * roundaboutF ω ρ (z / xbar) - z ≤ Y A)
    (huniq : ∀ A ∈ J, ∀ z : ℝ, 0 < z →
      ybar * A * roundaboutF ω ρ (z / xbar) - z = Y A → z = xOpt A)
    (hYpos : ∀ A ∈ J, 0 < Y A)
    (hY_diff : DifferentiableOn ℝ Y J ∧ DifferentiableOn ℝ (deriv Y) J) :
    (∀ A ∈ J, ioMultiplier Y A = 1 / (1 - inputShare ybar xbar ω ρ xOpt A))
      ∧ ioMultiplier Y 1 = 1 / ω
      ∧ (∀ A ∈ J, A * deriv (ioMultiplier Y) A / ioMultiplier Y A =
          (ioMultiplier Y A - 1) * (θ - 1))
      ∧ (∀ A ∈ J, deriv (deriv (fun t => Real.log (Y (Real.exp t))))
            (Real.log A) = A * deriv (ioMultiplier Y) A
          ∧ A * deriv (ioMultiplier Y) A =
            ioMultiplier Y A * (ioMultiplier Y A - 1) * (θ - 1)) := by
  have _hinterval := hJord
  have _hunique := huniq
  have hρ0 : ρ ≠ 0 := by rw [hρ]; exact div_ne_zero (sub_ne_zero.mpr hθ1) hθ.ne'
  have hb : 0 < xbar := hxbar ▸ mul_pos (sub_pos.mpr hω1) hybar
  have henv := envelope ω ρ ybar xbar J hJopen xOpt Y hxOpt_pos hY_eq hmax hY_diff.1
  have hdata : ∀ A ∈ J,
      ioMultiplier Y A = 1 / (1 - inputShare ybar xbar ω ρ xOpt A) ∧
      inputShare ybar xbar ω ρ xOpt A = (1 - ω) * A ^ (θ - 1) ∧
      0 < ioMultiplier Y A ∧ 1 - (1 - ω) * A ^ (θ - 1) ≠ 0 := by
    intro A hAJ
    have hA := hJpos A hAJ
    have hx := hxOpt_pos A hAJ
    have hu : 0 < xOpt A / xbar := div_pos hx hb
    have hF := (cesFacts ω ρ (xOpt A / xbar) hω0 hω1 hρ0 hu).1
    have hP : 0 < ybar * A * roundaboutF ω ρ (xOpt A / xbar) :=
      mul_pos (mul_pos hybar hA) hF
    have hden : 1 - inputShare ybar xbar ω ρ xOpt A =
        Y A / (ybar * A * roundaboutF ω ρ (xOpt A / xbar)) := by
      unfold inputShare
      rw [hY_eq A hAJ]
      field_simp
    have hm : ioMultiplier Y A =
        (ybar * A * roundaboutF ω ρ (xOpt A / xbar)) / Y A := by
      unfold ioMultiplier
      rw [henv A hAJ]
      ring_nf
    have hrec : ioMultiplier Y A = 1 / (1 - inputShare ybar xbar ω ρ xOpt A) := by
      rw [hden, one_div_div, hm]
    have hfoc := optimizerCondition ω ρ ybar xbar A (xOpt A) (Y A)
      hω0 hω1 hρ0 hybar hxbar hx (hY_eq A hAJ) (hmax A hAJ)
    have hs := sharePower ω θ ρ (xOpt A / xbar)
      (roundaboutF ω ρ (xOpt A / xbar)) A hu hF hA hθ hρ hfoc
    have hshare : inputShare ybar xbar ω ρ xOpt A = (1 - ω) * A ^ (θ - 1) := by
      rw [← hs]
      unfold inputShare
      rw [hxbar]
      field_simp
    refine ⟨hrec, hshare, ?_, ?_⟩
    · rw [hm]; exact div_pos hP (hYpos A hAJ)
    · rw [← hshare, hden]
      exact (div_pos (hYpos A hAJ) hP).ne'
  have hformula : ∀ A ∈ J,
      ioMultiplier Y A = 1 / (1 - (1 - ω) * A ^ (θ - 1)) := by
    intro A hA
    rw [(hdata A hA).1, (hdata A hA).2.1]
  have hderiv : ∀ A ∈ J, DifferentiableAt ℝ (ioMultiplier Y) A ∧
      A * deriv (ioMultiplier Y) A =
        ioMultiplier Y A * (ioMultiplier Y A - 1) * (θ - 1) := by
    intro A hAJ
    have hA := hJpos A hAJ
    have hn := (hdata A hAJ).2.2.2
    have hd : HasDerivAt (fun t : ℝ => 1 / (1 - (1 - ω) * t ^ (θ - 1)))
        ((1 - ω) * (θ - 1) * A ^ (θ - 2) /
          (1 - (1 - ω) * A ^ (θ - 1)) ^ 2) A := by
      have hp := ((Real.hasDerivAt_rpow_const (p := θ - 1) (Or.inl hA.ne')).const_mul
        (1 - ω)).const_sub 1
      convert hp.inv hn using 1
      · funext t; simp only [Pi.inv_apply, one_div]
      · congr 1; ring_nf
    have hnear : ∀ᶠ t in 𝓝 A, t ∈ J := hJopen.mem_nhds hAJ
    have hdξ := hd.congr_of_eventuallyEq (hnear.mono (fun t ht => hformula t ht))
    refine ⟨hdξ.differentiableAt, ?_⟩
    have hp : A ^ (θ - 2) = A ^ (θ - 1) / A := by
      convert Real.rpow_sub_one hA.ne' (θ - 1) using 1
      congr 1
      ring_nf
    rw [hdξ.deriv, hformula A hAJ, hp]
    field_simp
    ring_nf
  refine ⟨fun A hA => (hdata A hA).1, ?_, ?_, ?_⟩
  · rw [hformula 1 h1J, Real.one_rpow]
    congr 1
    ring_nf
  · intro A hA
    rw [(hderiv A hA).2]
    field_simp [(hdata A hA).2.2.1.ne']
  · intro A hA
    exact ⟨logSecond Y J hJopen hYpos hY_diff.1 A (hJpos A hA) hA
      (hderiv A hA).1, (hderiv A hA).2⟩

end WantedExt.Economics.VariableInputOutputMultiplierWanted
