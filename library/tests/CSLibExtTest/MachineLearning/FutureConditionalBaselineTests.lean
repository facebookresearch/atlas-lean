/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.FutureConditionalBaseline
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Tactic.FinCases

/-!
# Tests for future-conditional baselines

One state, two actions `true` and `false` taken with probability `1/2` each, and the score
`s(true) = 1/2`, `s(false) = -1/2` (the score of a logistic policy at parameter `0`). The
outcome space is `Bool × Bool`: the action and a second coin.

* Noise independent of the action. The return is `G = 1{A = true} + N`, with `N = ±1` a fair
  coin, and the statistic is `Φ = N`. Both baselines `1/2 = E[G]` and `1/2 + N = E[G | N]` keep
  the gradient `1/4`; the estimate has variance `1/4` with the first one and `0` with the second.
  The mean square of the advantage is `5/4` with the first and `1/4` with the second.
* Statistic caused by the action. The return is `G = 1{A = true}` and the statistic `Φ` is the
  action flipped with probability `1/4`. The baseline `E[G | Φ]` without correction gives the
  mean `3/16` instead of the gradient `1/4`; the corrected baseline gives `1/4`.
* Positivity of the posterior cannot be dropped. With `Φ = A` and the baseline `1{Φ = true}`, the
  other action has posterior `0` but carries `π s ≠ 0`, and the corrected estimate has the mean
  `1/8` instead of `1/4`.
* With a third action that is never taken, of posterior `0` and with `π s = 0`, the corrected
  baseline still keeps the gradient `1/4`.
* Under a geometric law, the return `2^n` is not integrable: its conditional expectations are `0`
  and the two mean squares of the comparison are equal.
-/

namespace CSLibExtTest.MachineLearning.FutureConditionalBaseline

open Cslib.MachineLearning.FutureConditionalBaseline MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Two coins -/

/-- The probability of a side of a coin that shows `true` with probability `u`. -/
noncomputable def side (u : ℝ) (b : Bool) : ℝ := if b then u else 1 - u

/-- The probability of a pair of sides of two independent coins. -/
noncomputable def wt (u v : ℝ) (ω : Bool × Bool) : ℝ := side u ω.1 * side v ω.2

theorem wt_nonneg {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (ω : Bool × Bool) :
    0 ≤ wt u v ω := by
  rcases ω with ⟨_ | _, _ | _⟩ <;> simp only [wt, side] <;> norm_num <;> nlinarith

theorem sum_wt (u v : ℝ) : ∑ ω, wt u v ω = 1 := by
  simp [Fintype.sum_prod_type, wt, side]
  ring

/-- Two independent coins, the first showing `true` with probability `u` and the second with
probability `v`. -/
noncomputable def law (u v : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    Measure (Bool × Bool) :=
  (PMF.ofFintype (fun ω => ENNReal.ofReal (wt u v ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => wt_nonneg hu hv ω, sum_wt,
      ENNReal.ofReal_one])).toMeasure

instance {u v : ℝ} {hu : 0 ≤ u ∧ u ≤ 1} {hv : 0 ≤ v ∧ v ≤ 1} :
    IsProbabilityMeasure (law u v hu hv) := by
  unfold law
  infer_instance

theorem integral_law {u v : ℝ} {hu : 0 ≤ u ∧ u ≤ 1} {hv : 0 ≤ v ∧ v ≤ 1}
    (h : Bool × Bool → ℝ) : ∫ ω, h ω ∂(law u v hu hv) = ∑ ω, wt u v ω * h ω := by
  rw [law, PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [smul_eq_mul, PMF.ofFintype_apply, ENNReal.toReal_ofReal (wt_nonneg hu hv ω)]

-- A conditional expectation given a function `k` of the two coins, checked on the events of
-- `k`.
theorem condExp_of_sums {u v : ℝ} {hu : 0 ≤ u ∧ u ≤ 1} {hv : 0 ≤ v ∧ v ≤ 1}
    (k : Bool × Bool → Unit × Bool) (h : Bool × Bool → ℝ) (F : Unit × Bool → ℝ)
    (hS : ∀ S : Set (Unit × Bool), ∑ ω, wt u v ω * S.indicator F (k ω) =
      ∑ ω, wt u v ω * S.indicator (fun _ => h ω) (k ω)) :
    (law u v hu hv)[h | MeasurableSpace.comap k inferInstance] =ᵐ[law u v hu hv]
      fun ω => F (k ω) := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (Measurable.of_discrete (f := k)).comap_le
    Integrable.of_finite (fun s _ _ => Integrable.of_finite.integrableOn) (fun s hs _ => ?_)
    ((measurable_of_countable F).comp (comap_measurable k)).stronglyMeasurable.aestronglyMeasurable
  obtain ⟨S, -, rfl⟩ := hs
  have hm : MeasurableSet (k ⁻¹' S) := .of_discrete
  rw [← integral_indicator hm, ← integral_indicator hm, integral_law, integral_law]
  convert hS S using 2 <;> rfl

/-- The policy: each action with probability `1/2`. -/
noncomputable def π (_ : Unit) (_ : Bool) : ℝ := 1 / 2

/-- The score of the policy: `1/2` for `true`, `-1/2` for `false`. -/
noncomputable def s (_ : Unit) (a : Bool) : ℝ := if a then 1 / 2 else -1 / 2

theorem hscore (x : Unit) : ∑ a, π x a * s x a = 0 := by
  simp [π, s]
  norm_num

/-! ### Noise independent of the action -/

theorem hhalf : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num

/-- Two fair coins: the action and the noise. -/
noncomputable abbrev μa : Measure (Bool × Bool) := law (1 / 2) (1 / 2) hhalf hhalf

/-- The noise: `1` or `-1`. -/
noncomputable def noise (y : Bool) : ℝ := if y then 1 else -1

/-- The return: `1` for the action `true`, plus the noise. -/
noncomputable def Ga (ω : Bool × Bool) : ℝ := (if ω.1 then 1 else 0) + noise ω.2

-- Given the noise, each action still has probability `1/2`.
theorem condExp_action_a (a : Bool) :
    μa[fun ω => if ω.1 = a then 1 else 0 |
      MeasurableSpace.comap (fun ω : Bool × Bool => ((), ω.2)) inferInstance] =ᵐ[μa]
        fun _ => π () a := by
  refine condExp_of_sums _ _ (fun _ => π () a) fun S => ?_
  by_cases h1 : ((), true) ∈ S <;> by_cases h2 : ((), false) ∈ S <;> cases a <;>
    simp [Fintype.sum_prod_type, Set.indicator, wt, side, π, h1, h2] <;> norm_num

-- The value given the noise is `1/2 + N`.
theorem condExp_return_a :
    μa[Ga | MeasurableSpace.comap (fun ω : Bool × Bool => ((), ω.2)) inferInstance] =ᵐ[μa]
      fun ω => 1 / 2 + noise ω.2 := by
  refine condExp_of_sums _ _ (fun z => 1 / 2 + noise z.2) fun S => ?_
  by_cases h1 : ((), true) ∈ S <;> by_cases h2 : ((), false) ∈ S <;>
    simp [Fintype.sum_prod_type, Set.indicator, wt, side, Ga, noise, h1, h2] <;> norm_num

-- Both baselines keep the gradient `1/4`; the variances of the two estimates are `1/4` and `0`,
-- and the mean squares of the advantages are `5/4` and `1/4`.
example :
    ∫ ω, s () ω.1 * Ga ω ∂μa = 1 / 4 ∧
    ∫ ω, s () ω.1 * (Ga ω - 1 / 2) ∂μa = 1 / 4 ∧
    ∫ ω, s () ω.1 * (Ga ω - (1 / 2 + noise ω.2)) ∂μa = 1 / 4 ∧
    Var[fun ω => s () ω.1 * (Ga ω - 1 / 2); μa] = 1 / 4 ∧
    Var[fun ω => s () ω.1 * (Ga ω - (1 / 2 + noise ω.2)); μa] = 0 ∧
    ∫ ω, (Ga ω - (1 / 2 + noise ω.2)) ^ 2 ∂μa = 1 / 4 ∧
    ∫ ω, (Ga ω - 1 / 2) ^ 2 ∂μa = 5 / 4 := by
  have h := integral_score_mul_futureBaseline (μ := μa) (X := fun _ => ())
    (A := fun ω : Bool × Bool => ω.1) (Φ := fun ω => ω.2) (π := π) (s := s)
    measurable_const measurable_fst measurable_snd (fun _ => measurable_const)
    (fun _ => measurable_const) (ae_of_all _ fun _ => hscore ()) Ga
  have hgrad : ∫ ω, s () ω.1 * Ga ω ∂μa = 1 / 4 := by
    rw [integral_law]
    simp [Fintype.sum_prod_type, wt, side, s, Ga, noise]
    norm_num
  have hc : ∀ a, μa[fun ω => if ω.1 = a then 1 else 0 |
      MeasurableSpace.comap (fun ω : Bool × Bool => ((), ω.2)) inferInstance] =ᵐ[μa]
        fun ω => π () a := condExp_action_a
  refine ⟨hgrad, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hgrad]
    exact ((h.2.1 hc).2 (fun _ => 1 / 2) measurable_const fun _ => Integrable.of_finite).2
      Integrable.of_finite
  · rw [← hgrad]
    exact ((h.2.1 hc).2 (fun z => 1 / 2 + noise z.2) (measurable_of_countable _)
      fun _ => Integrable.of_finite).2 Integrable.of_finite
  · rw [variance_eq_integral Measurable.of_discrete.aemeasurable, integral_law, integral_law]
    simp [Fintype.sum_prod_type, wt, side, s, Ga, noise]
    norm_num
  · rw [variance_eq_integral Measurable.of_discrete.aemeasurable, integral_law, integral_law]
    simp [Fintype.sum_prod_type, wt, side, s, Ga, noise]
    norm_num
  · rw [integral_law]
    simp [Fintype.sum_prod_type, wt, side, Ga, noise]
    norm_num
  · rw [integral_law]
    simp [Fintype.sum_prod_type, wt, side, Ga, noise]
    norm_num

-- The hindsight value has the smaller mean square: `1/4 ≤ 5/4`, in `[0, ∞]`.
example :
    ∫⁻ ω, ‖Ga ω - μa[Ga | MeasurableSpace.comap (fun ω : Bool × Bool => ((), ω.2))
        inferInstance] ω‖ₑ ^ 2 ∂μa ≤
      ∫⁻ ω, ‖Ga ω - μa[Ga | MeasurableSpace.comap (fun _ : Bool × Bool => ())
        inferInstance] ω‖ₑ ^ 2 ∂μa :=
  (integral_score_mul_futureBaseline (μ := μa) (X := fun _ => ())
    (A := fun ω : Bool × Bool => ω.1) (Φ := fun ω => ω.2) (π := π) (s := s)
    measurable_const measurable_fst measurable_snd (fun _ => measurable_const)
    (fun _ => measurable_const) (ae_of_all _ fun _ => hscore ()) Ga).2.2

/-! ### A statistic caused by the action -/

theorem hquarter : (0 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 := by norm_num

/-- A fair action and a flip with probability `1/4`. -/
noncomputable abbrev μb : Measure (Bool × Bool) := law (1 / 2) (1 / 4) hhalf hquarter

/-- The statistic: the action, flipped when the second coin shows `true`. -/
def Φb (ω : Bool × Bool) : Bool := xor ω.1 ω.2

/-- The return: `1` for the action `true`. -/
noncomputable def Gb (ω : Bool × Bool) : ℝ := if ω.1 then 1 else 0

/-- The posterior of the action given the statistic: `3/4` for the action equal to it. -/
noncomputable def post (z : Unit × Bool) (a : Bool) : ℝ := if a = z.2 then 3 / 4 else 1 / 4

/-- The baseline `E[G | Φ]`: `3/4` when the statistic is `true`. -/
noncomputable def bb (z : Unit × Bool) : ℝ := if z.2 then 3 / 4 else 1 / 4

-- The posterior is the conditional law of the action given the statistic.
theorem condExp_action_b (a : Bool) :
    μb[fun ω => if ω.1 = a then 1 else 0 |
      MeasurableSpace.comap (fun ω : Bool × Bool => ((), Φb ω)) inferInstance] =ᵐ[μb]
        fun ω => post ((), Φb ω) a := by
  refine condExp_of_sums _ _ (fun z => post z a) fun S => ?_
  by_cases h1 : ((), true) ∈ S <;> by_cases h2 : ((), false) ∈ S <;> cases a <;>
    simp [Fintype.sum_prod_type, Set.indicator, wt, side, post, Φb, h1, h2] <;> norm_num

-- Without correction the baseline `E[G | Φ]` biases the mean to `3/16`; with the correction the
-- mean is the gradient `1/4`.
example :
    ∫ ω, s () ω.1 * Gb ω ∂μb = 1 / 4 ∧
    ∫ ω, s () ω.1 * (Gb ω - bb ((), Φb ω)) ∂μb = 3 / 16 ∧
    ∫ ω, s () ω.1 * (Gb ω - π () ω.1 / post ((), Φb ω) ω.1 * bb ((), Φb ω)) ∂μb = 1 / 4 := by
  have h := integral_score_mul_futureBaseline (μ := μb) (X := fun _ => ())
    (A := fun ω : Bool × Bool => ω.1) (Φ := Φb) (π := π) (s := s)
    measurable_const measurable_fst Measurable.of_discrete (fun _ => measurable_const)
    (fun _ => measurable_const) (ae_of_all _ fun _ => hscore ()) Gb
  have hgrad : ∫ ω, s () ω.1 * Gb ω ∂μb = 1 / 4 := by
    rw [integral_law]
    simp [Fintype.sum_prod_type, wt, side, s, Gb]
    norm_num
  refine ⟨hgrad, ?_, ?_⟩
  · rw [integral_law]
    simp [Fintype.sum_prod_type, wt, side, s, Gb, bb, Φb]
    norm_num
  · rw [← hgrad]
    refine (h.1 post bb (fun _ => measurable_of_countable _) (measurable_of_countable _)
      condExp_action_b (ae_of_all _ fun _ a _ => ?_) fun _ => Integrable.of_finite).2
      Integrable.of_finite
    simp only [post]
    split_ifs <;> norm_num

/-! ### Positivity of the posterior cannot be dropped -/

/-- The posterior when the statistic is the action itself: `1` for the action taken. -/
noncomputable def postCopy (z : Unit × Bool) (a : Bool) : ℝ := if a = z.2 then 1 else 0

/-- The baseline `1` when the statistic is `true`. -/
noncomputable def bCopy (z : Unit × Bool) : ℝ := if z.2 then 1 else 0

-- The statistic is the action itself, so the other action has posterior `0` although it carries
-- `π s ≠ 0`. The posterior is right, but the corrected estimate has the mean `1/8` instead of
-- the gradient `1/4`.
example :
    (∀ a, μa[fun ω => if ω.1 = a then 1 else 0 |
      MeasurableSpace.comap (fun ω : Bool × Bool => ((), ω.1)) inferInstance] =ᵐ[μa]
        fun ω => postCopy ((), ω.1) a) ∧
    ∫ ω, s () ω.1 * Gb ω ∂μa = 1 / 4 ∧
    ∫ ω, s () ω.1 * (Gb ω - π () ω.1 / postCopy ((), ω.1) ω.1 * bCopy ((), ω.1)) ∂μa =
      1 / 8 := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · refine condExp_of_sums _ _ (fun z => postCopy z a) fun S => ?_
    by_cases h1 : ((), true) ∈ S <;> by_cases h2 : ((), false) ∈ S <;> cases a <;>
      simp [Fintype.sum_prod_type, Set.indicator, wt, side, postCopy, h1, h2]
  · rw [integral_law]
    simp [Fintype.sum_prod_type, wt, side, s, Gb]
    norm_num
  · rw [integral_law]
    simp [Fintype.sum_prod_type, wt, side, s, Gb, π, postCopy, bCopy]
    norm_num

/-! ### An action with posterior `0` that carries no score -/

/-- Three actions; the third is never taken. -/
noncomputable def π3 (_ : Unit) (a : Fin 3) : ℝ := ![1 / 2, 1 / 2, 0] a

/-- A score with `∑ π s = 0`; the third value is arbitrary. -/
noncomputable def s3 (_ : Unit) (a : Fin 3) : ℝ := ![1 / 2, -1 / 2, 5] a

/-- The action: `0` when the first coin shows `true`, `1` otherwise. -/
def A3 (ω : Bool × Bool) : Fin 3 := if ω.1 then 0 else 1

/-- The posterior given the noisy copy of the action: the third action has posterior `0`. -/
noncomputable def post3 (z : Unit × Bool) (a : Fin 3) : ℝ :=
  ![if z.2 then 3 / 4 else 1 / 4, if z.2 then 1 / 4 else 3 / 4, 0] a

-- The third action has posterior `0` and `π s = 0` there: the corrected baseline keeps the
-- gradient `1/4`.
example :
    ∫ ω, s3 () (A3 ω) * Gb ω ∂μb = 1 / 4 ∧
    ∫ ω, s3 () (A3 ω) * (Gb ω - π3 () (A3 ω) / post3 ((), Φb ω) (A3 ω) * bb ((), Φb ω)) ∂μb =
      1 / 4 := by
  have hscore3 : ∀ x, ∑ a, π3 x a * s3 x a = 0 := fun x => by
    simp [Fin.sum_univ_three, π3, s3]
    norm_num
  have h := integral_score_mul_futureBaseline (μ := μb) (X := fun _ => ()) (A := A3) (Φ := Φb)
    (π := π3) (s := s3) measurable_const Measurable.of_discrete Measurable.of_discrete
    (fun _ => measurable_const) (fun _ => measurable_const) (ae_of_all _ fun _ => hscore3 ()) Gb
  have hgrad : ∫ ω, s3 () (A3 ω) * Gb ω ∂μb = 1 / 4 := by
    rw [integral_law]
    simp [Fintype.sum_prod_type, wt, side, s3, A3, Gb]
    norm_num
  have hcond : ∀ a, μb[fun ω => if A3 ω = a then 1 else 0 |
      MeasurableSpace.comap (fun ω : Bool × Bool => ((), Φb ω)) inferInstance] =ᵐ[μb]
        fun ω => post3 ((), Φb ω) a := fun a => by
    refine condExp_of_sums _ _ (fun z => post3 z a) fun S => ?_
    by_cases h1 : ((), true) ∈ S <;> by_cases h2 : ((), false) ∈ S <;> fin_cases a <;>
      simp [Fintype.sum_prod_type, Set.indicator, wt, side, post3, A3, Φb, h1, h2] <;> norm_num
  refine ⟨hgrad, ?_⟩
  rw [← hgrad]
  refine (h.1 post3 bb (fun _ => measurable_of_countable _) (measurable_of_countable _) hcond
    (ae_of_all _ fun _ a ha => ?_) fun _ => Integrable.of_finite).2 Integrable.of_finite
  fin_cases a
  · simp only [post3]
    split_ifs <;> norm_num
  · simp only [post3]
    split_ifs <;> norm_num
  · simp [π3] at ha

/-! ### A return that is not integrable -/

/-- The success probability `1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

-- Under a geometric law with parameter `1/2`, the return `2^n` is not integrable; its
-- conditional expectations are `0`, and the two sides of the comparison are equal.
example :
    ¬ Integrable (fun n : ℕ => (2 : ℝ) ^ n) (geometricMeasure half) ∧
    ∫⁻ n, ‖(2 : ℝ) ^ n - (geometricMeasure half)[fun n => (2 : ℝ) ^ n |
        MeasurableSpace.comap (fun _ : ℕ => ((), ())) inferInstance] n‖ₑ ^ 2
        ∂(geometricMeasure half) =
      ∫⁻ n, ‖(2 : ℝ) ^ n - (geometricMeasure half)[fun n => (2 : ℝ) ^ n |
        MeasurableSpace.comap (fun _ : ℕ => ()) inferInstance] n‖ₑ ^ 2
        ∂(geometricMeasure half) ∧
    ∫⁻ n, ‖(2 : ℝ) ^ n - (geometricMeasure half)[fun n => (2 : ℝ) ^ n |
        MeasurableSpace.comap (fun _ : ℕ => ((), ())) inferInstance] n‖ₑ ^ 2
        ∂(geometricMeasure half) ≤
      ∫⁻ n, ‖(2 : ℝ) ^ n - (geometricMeasure half)[fun n => (2 : ℝ) ^ n |
        MeasurableSpace.comap (fun _ : ℕ => ()) inferInstance] n‖ₑ ^ 2
        ∂(geometricMeasure half) := by
  have hG : ¬ Integrable (fun n : ℕ => (2 : ℝ) ^ n) (geometricMeasure half) := by
    have hne : half ≠ 0 := by
      intro h
      have h' := congrArg Subtype.val h
      norm_num [half] at h'
    rw [integrable_geometricMeasure_iff hne]
    have h : (fun n : ℕ => (1 - (half : ℝ)) ^ n * half * ‖(2 : ℝ) ^ n‖) = fun _ => 1 / 2 := by
      funext n
      simp only [half, norm_pow, Real.norm_ofNat]
      rw [mul_comm, ← mul_assoc, ← mul_pow]
      norm_num
    rw [h, summable_const_iff]
    norm_num
  refine ⟨hG, ?_, ?_⟩
  · rw [condExp_of_not_integrable hG, condExp_of_not_integrable hG]
  · exact (integral_score_mul_futureBaseline (μ := geometricMeasure half) (X := fun _ => ())
      (A := fun _ => ()) (Φ := fun _ => ()) (π := fun _ _ => 1) (s := fun _ _ => 0)
      measurable_const measurable_const measurable_const (fun _ => measurable_const)
      (fun _ => measurable_const) (ae_of_all _ fun _ => by simp) _).2.2

/-! ### The usual baseline -/

section General

variable {Ω 𝒳 α : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace 𝒳] [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

-- With a statistic that carries no information, the second item is the usual statement that a
-- baseline depending on the state only keeps the mean.
example {X : Ω → 𝒳} {A : Ω → α} (hX : Measurable X) (hA : Measurable A) {π s : 𝒳 → α → ℝ}
    (hπ : ∀ a, Measurable fun x => π x a) (hs : ∀ a, Measurable fun x => s x a)
    (hscore : ∀ᵐ ω ∂μ, ∑ a, π (X ω) a * s (X ω) a = 0)
    (hlaw : ∀ a, μ[fun ω => if A ω = a then 1 else 0 |
      MeasurableSpace.comap (fun ω => (X ω, ())) inferInstance] =ᵐ[μ] fun ω => π (X ω) a)
    {G : Ω → ℝ} (hsG : Integrable (fun ω => s (X ω) (A ω) * G ω) μ) {b : 𝒳 → ℝ}
    (hb : Measurable b) (hint : ∀ a, Integrable (fun ω => s (X ω) a * b (X ω)) μ) :
    ∫ ω, s (X ω) (A ω) * (G ω - b (X ω)) ∂μ = ∫ ω, s (X ω) (A ω) * G ω ∂μ :=
  (((integral_score_mul_futureBaseline (Φ := fun _ => ()) hX hA measurable_const hπ hs hscore
    G).2.1 hlaw).2 (fun z => b z.1) (hb.comp measurable_fst) hint).2 hsG

end General

end CSLibExtTest.MachineLearning.FutureConditionalBaseline
