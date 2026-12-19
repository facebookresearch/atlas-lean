/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PPOClippedSurrogate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# PPO clipped surrogate tests

Closed checks of the clipped surrogate objective and its results. The four cases of
`clipTerm_eq_ite` are computed at `ε = 1/5`. A Bernoulli policy on one state,
`π_θ(true) = θ` and `π_θ(false) = 1 - θ`, with `θold = 1/2` and a batch of two timesteps (the
action `true` with advantage estimate `1`, then `false` with `-1`) has ratios `2θ` and `2(1 - θ)`;
at `θ = 9/10` both terms are clipped, `L^CLIP = 1/5 < 4/5 = L^CPI`,
`eventually_clipTerm_ratio_eq_and_hasFDerivAt` applies to both terms and
`hasGradientAt_clipTerm_ratio` to the first, while the two surrogates agree at `θold`, where, for
every `D`, one has derivative `D` exactly when the other does. The
almost-sure positivity of the old mass or density at sampled actions,
`ae_forall_pos_of_map_eq_compProd`, is applied to a timestep sampled on the product space itself,
where its hypotheses hold, with masses on `Bool` and the counting measure, with a probability mass
function on `Bool`, whose law has its masses as density with respect to the counting measure, and
with the standard Gaussian density on `ℝ`, whose law is `gaussianReal 0 1`.
-/

namespace Cslib.MachineLearning.PPO

open Filter Topology MeasureTheory ProbabilityTheory

/-! ### The cases of a term at `ε = 1/5` -/

-- `r ≥ 1 + ε` and `Â > 0`: the term is `(1 + ε) Â`.
example : clipTerm (1 / 5) 2 1 = 6 / 5 := by norm_num [clipTerm]

-- `r ≤ 1 - ε` and `Â < 0`: the term is `(1 - ε) Â`.
example : clipTerm (1 / 5) (1 / 2) (-1) = -4 / 5 := by norm_num [clipTerm]

-- `r ≤ 1 - ε` with `Â > 0`, and `r ≥ 1 + ε` with `Â < 0`: the term is `r Â`.
example : clipTerm (1 / 5) (1 / 2) 1 = 1 / 2 := by norm_num [clipTerm]
example : clipTerm (1 / 5) 2 (-1) = -2 := by norm_num [clipTerm]

-- Inside the clipping range the term is `r Â`, whatever the sign of `Â`.
example : clipTerm (1 / 5) (11 / 10) (-3) = -33 / 10 := by norm_num [clipTerm]

-- The same cases through `clipTerm_eq_ite`.
example : clipTerm (1 / 5) (1 / 2) (-1) = -4 / 5 := by
  rw [clipTerm_eq_ite (by norm_num)]
  norm_num

example : clipTerm (1 / 5) 2 (-1) = -2 := by
  rw [clipTerm_eq_ite (by norm_num)]
  norm_num

/-! ### A Bernoulli policy -/

-- `π_θ(true) = θ` and `π_θ(false) = 1 - θ` at the single state: a mass function for `θ ∈ [0, 1]`.
def bernoulli (θ : ℝ) (_ : Unit) (b : Bool) : ℝ := if b then θ else 1 - θ

-- The batch: the action `true` with advantage estimate `1`, then `false` with `-1`.
def acts : Fin 2 → Bool := ![true, false]

def advs : Fin 2 → ℝ := ![1, -1]

-- The ratios at `θold = 1/2` are `r₀(θ) = 2θ` and `r₁(θ) = 2(1 - θ)`.
example (θ : ℝ) : ratio bernoulli (1 / 2) (fun _ => ()) acts 0 θ = 2 * θ := by
  simp only [ratio, bernoulli, acts]
  norm_num
  ring

example (θ : ℝ) : ratio bernoulli (1 / 2) (fun _ => ()) acts 1 θ = 2 * (1 - θ) := by
  simp only [ratio, bernoulli, acts]
  norm_num
  ring

-- At `θ = 9/10` the ratios are `9/5 ≥ 6/5` with `Â₀ = 1` and `1/5 ≤ 4/5` with `Â₁ = -1`, so the
-- terms are `6/5` and `-4/5`: `L^CLIP(9/10) = 1/5`, while `L^CPI(9/10) = (9/5 - 1/5) / 2 = 4/5`.
example : clippedSurrogate bernoulli (1 / 2) (fun _ => ()) acts advs (1 / 5) (9 / 10) = 1 / 5 := by
  simp only [clippedSurrogate, Finset.expect_eq_sum_div_card, Fin.sum_univ_two, ratio, bernoulli,
    acts, advs, clipTerm, Finset.card_univ, Fintype.card_fin]
  norm_num

example : conservativeSurrogate bernoulli (1 / 2) (fun _ => ()) acts advs (9 / 10) = 4 / 5 := by
  simp only [conservativeSurrogate, Finset.expect_eq_sum_div_card, Fin.sum_univ_two, ratio,
    bernoulli, acts, advs, Finset.card_univ, Fintype.card_fin]
  norm_num

-- `L^CLIP ≤ L^CPI` at every parameter.
example (θ : ℝ) :
    clippedSurrogate bernoulli (1 / 2) (fun _ => ()) acts advs (1 / 5) θ ≤
      conservativeSurrogate bernoulli (1 / 2) (fun _ => ()) acts advs θ :=
  clippedSurrogate_le_conservativeSurrogate _ _ _ _ _ _ _

-- The two surrogates agree at `θold = 1/2`, where both old masses are `1/2`.
example :
    clippedSurrogate bernoulli (1 / 2) (fun _ => ()) acts advs (1 / 5) (1 / 2) =
      conservativeSurrogate bernoulli (1 / 2) (fun _ => ()) acts advs (1 / 2) :=
  clippedSurrogate_self advs (by norm_num) fun t => by fin_cases t <;> norm_num [bernoulli, acts]

-- Each ratio is continuous in `θ`.
theorem continuous_ratio_bernoulli (t : Fin 2) :
    Continuous (ratio bernoulli (1 / 2) (fun _ => ()) acts t) := by
  unfold ratio bernoulli
  fin_cases t <;> simp [acts] <;> fun_prop

-- So, for every `D`, one surrogate has derivative `D` at `θold = 1/2` exactly when the other does.
example (D : ℝ →L[ℝ] ℝ) :
    HasFDerivAt (clippedSurrogate bernoulli (1 / 2) (fun _ => ()) acts advs (1 / 5)) D (1 / 2) ↔
      HasFDerivAt (conservativeSurrogate bernoulli (1 / 2) (fun _ => ()) acts advs) D (1 / 2) :=
  hasFDerivAt_clippedSurrogate_iff advs (by norm_num)
    (fun t => by fin_cases t <;> norm_num [bernoulli, acts])
    (fun t => (continuous_ratio_bernoulli t).continuousAt) D

-- At `θ₀ = 9/10` the first term is beyond the clipping range with `Â₀ > 0`: it is constant near
-- `θ₀`, with derivative `0` and gradient `0` there.
example :
    (∀ᶠ θ in 𝓝 (9 / 10 : ℝ),
        clipTerm (1 / 5) (ratio bernoulli (1 / 2) (fun _ => ()) acts 0 θ) (advs 0) =
          clipTerm (1 / 5) (ratio bernoulli (1 / 2) (fun _ => ()) acts 0 (9 / 10)) (advs 0)) ∧
      HasFDerivAt
        (fun θ => clipTerm (1 / 5) (ratio bernoulli (1 / 2) (fun _ => ()) acts 0 θ) (advs 0))
        (0 : ℝ →L[ℝ] ℝ) (9 / 10) :=
  eventually_clipTerm_ratio_eq_and_hasFDerivAt (by norm_num)
    (continuous_ratio_bernoulli 0).continuousAt
    (Or.inr ⟨by norm_num [ratio, bernoulli, acts], by norm_num [advs]⟩)

example :
    HasGradientAt
      (fun θ => clipTerm (1 / 5) (ratio bernoulli (1 / 2) (fun _ => ()) acts 0 θ) (advs 0)) 0
      (9 / 10) :=
  hasGradientAt_clipTerm_ratio (by norm_num) (continuous_ratio_bernoulli 0).continuousAt
    (Or.inr ⟨by norm_num [ratio, bernoulli, acts], by norm_num [advs]⟩)

-- The second term at `θ₀ = 9/10`, below the clipping range with `Â₁ < 0`, likewise.
example :
    HasFDerivAt
      (fun θ => clipTerm (1 / 5) (ratio bernoulli (1 / 2) (fun _ => ()) acts 1 θ) (advs 1))
      (0 : ℝ →L[ℝ] ℝ) (9 / 10) :=
  (eventually_clipTerm_ratio_eq_and_hasFDerivAt (by norm_num)
    (continuous_ratio_bernoulli 1).continuousAt
    (Or.inl ⟨by norm_num [ratio, bernoulli, acts], by norm_num [advs]⟩)).2

/-! ### Sampled actions -/

-- One timestep sampled on `Unit × A` itself, with the law `μ ⊗ₘ κ` for the constant kernel `κ`
-- with density `f` with respect to `ν`, the state the first coordinate and the action the second:
-- the hypotheses of `ae_forall_pos_of_map_eq_compProd` hold, so `f > 0` at the sampled action for
-- almost every sample.
theorem ae_pos_sampled {A : Type*} [MeasurableSpace A] (ν : Measure A) {f : A → ℝ}
    (hf : Measurable f) (μ : Measure Unit) :
    ∀ᵐ ω ∂(μ ⊗ₘ Kernel.const Unit (ν.withDensity fun b => ENNReal.ofReal (f b))), 0 < f ω.2 := by
  have h := ae_forall_pos_of_map_eq_compProd (Ω := Unit × A)
    (P := μ ⊗ₘ Kernel.const Unit (ν.withDensity fun b => ENNReal.ofReal (f b)))
    (T := Unit) (π := fun (_ : Unit) (_ : Unit) b => f b) (θold := ()) (hf.comp measurable_snd)
    (ν := ν) (fun x => Kernel.const_apply _ x) (μ := fun _ => μ) (s := fun _ ω => ω.1)
    (a := fun _ ω => ω.2) (fun _ => measurable_fst) (fun _ => measurable_snd) (fun _ => by simp)
  filter_upwards [h] with ω hω using hω ()

-- The counting measure on `Bool`, with masses `p`.
example (p : Bool → ℝ) (μ : Measure Unit) :
    ∀ᵐ ω ∂(μ ⊗ₘ Kernel.const Unit (Measure.count.withDensity fun b => ENNReal.ofReal (p b))),
      0 < p ω.2 :=
  ae_pos_sampled Measure.count (measurable_of_finite p) μ

-- A probability mass function `p` on `Bool` has as law the measure with density `p` with respect
-- to the counting measure, so a policy given by mass functions meets the kernel hypothesis, and the
-- sampled action has positive mass for almost every sample.
example (p : PMF Bool) (μ : Measure Unit) :
    ∀ᵐ ω ∂(μ ⊗ₘ Kernel.const Unit p.toMeasure), 0 < (p ω.2).toReal := by
  have hp : p.toMeasure = Measure.count.withDensity fun b => ENNReal.ofReal (p b).toReal := by
    ext s hs
    rw [PMF.toMeasure_apply p hs, count_withDensity, Measure.sum_apply _ hs]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ s <;> simp [hb, ENNReal.ofReal_toReal (PMF.apply_ne_top p b)]
  rw [hp]
  exact ae_pos_sampled Measure.count (measurable_of_finite _) μ

-- Lebesgue measure on `ℝ` and the standard Gaussian density, whose law is `gaussianReal 0 1`.
example (μ : Measure Unit) :
    ∀ᵐ ω ∂(μ ⊗ₘ Kernel.const Unit (gaussianReal 0 1)), 0 < gaussianPDFReal 0 1 ω.2 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact ae_pos_sampled volume (measurable_gaussianPDFReal 0 1) μ

end Cslib.MachineLearning.PPO
