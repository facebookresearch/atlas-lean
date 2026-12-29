/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.DoobIncrements
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-!
# Tests for Doob increments

Two fair coins are tossed one after the other, on `Bool × Bool`. Nothing is known at time `0`,
the first coin at time `1`, and both from time `2` on. The outcome is `1` when both coins show
`true`. The score of step `t` is the coin of step `t + 1` minus `1/2`.

* The gains add up to the outcome minus `1/4`.
* The gain of each step and the outcome have the same mean product `1/8` with its score.
* With the estimate `1/4` at every step, the error of the second step is `-1/8`.
* The second moments of the two estimates are `3/64` with the gains and `3/32` with the outcome
  minus `1/4`, a ratio of `2`.

Every hypothesis is proved.
-/

@[expose] public section

namespace MathlibExt.Probability.DoobIncrementsTests

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.DoobIncrements

-- A fair coin.
private noncomputable def fair : Measure Bool := uniformOn Set.univ

private instance : IsProbabilityMeasure fair := by
  unfold fair; infer_instance

-- Two independent fair coins.
private noncomputable def P : Measure (Bool × Bool) := fair.prod fair

private instance : IsProbabilityMeasure P := by
  unfold P; infer_instance

-- What is known after `n` steps.
@[instance_reducible]
private def seqF : ℕ → MeasurableSpace (Bool × Bool)
  | 0 => ⊥
  | 1 => MeasurableSpace.comap Prod.fst inferInstance
  | _ + 2 => inferInstance

private lemma seqF_le_succ (n : ℕ) : seqF n ≤ seqF (n + 1) := by
  match n with
  | 0 => exact bot_le
  | 1 => exact measurable_fst.comap_le
  | _ + 2 => exact le_rfl

-- The filtration of the two tosses.
private def F : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) where
  seq := seqF
  mono' := monotone_nat_of_le_succ seqF_le_succ
  le' n := by
    match n with
    | 0 => exact bot_le
    | 1 => exact measurable_fst.comap_le
    | _ + 2 => exact le_rfl

-- The value of a coin.
private def coin (b : Bool) : ℝ := if b then 1 else 0

-- The outcome.
private def R (ω : Bool × Bool) : ℝ := coin ω.1 * coin ω.2

-- The two scores.
private noncomputable def S₀ (ω : Bool × Bool) : ℝ := coin ω.1 - 1 / 2

private noncomputable def S₁ (ω : Bool × Bool) : ℝ := coin ω.2 - 1 / 2

private lemma integral_fair (g : Bool → ℝ) : ∫ b, g b ∂fair = (g true + g false) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [fair, measureReal_def, uniformOn_univ, Measure.count_singleton]
  norm_num
  ring

private lemma integral_P (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂P = (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
  rw [P, integral_prod f Integrable.of_finite]
  simp only [integral_fair]
  ring

private lemma memLp (f : Bool × Bool → ℝ) : MemLp f 2 P := MemLp.of_discrete

private lemma indep : IndepFun Prod.fst Prod.snd P := by
  have h1 : HasLaw Prod.fst fair P :=
    ⟨measurable_fst.aemeasurable, by rw [P, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have h2 : HasLaw Prod.snd fair P :=
    ⟨measurable_snd.aemeasurable, by rw [P, Measure.map_snd_prod, measure_univ, one_smul]⟩
  rw [indepFun_iff_hasLaw_prodMk_prod h1 h2]
  exact ⟨measurable_id.aemeasurable, by simp [P]⟩

private lemma condExp_R_two : P[R | F 2] = R :=
  condExp_of_stronglyMeasurable (F.le 2) (measurable_of_countable R).stronglyMeasurable
    Integrable.of_finite

private lemma condExp_R_zero : P[R | F 0] = fun _ => 1 / 4 := by
  change P[R | ⊥] = _
  rw [condExp_bot']
  funext ω
  rw [integral_P]
  norm_num [R, coin]

private lemma S₀_meas : StronglyMeasurable[F (0 + 1)] S₀ := by
  change StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance] S₀
  exact ((measurable_of_countable fun b : Bool => coin b - 1 / 2).comp
    (comap_measurable Prod.fst)).stronglyMeasurable

private lemma S₁_meas : StronglyMeasurable[F (1 + 1)] S₁ :=
  (measurable_of_countable S₁).stronglyMeasurable

private lemma S₀_mean : P[S₀ | F 0] =ᵐ[P] 0 := by
  change P[S₀ | ⊥] =ᵐ[P] 0
  rw [condExp_bot']
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [integral_P]
  norm_num [S₀, coin]

private lemma S₁_mean : P[S₁ | F 1] =ᵐ[P] 0 := by
  have hS : StronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance] S₁ :=
    ((measurable_of_countable fun b : Bool => coin b - 1 / 2).comp
      (comap_measurable Prod.snd)).stronglyMeasurable
  have h := condExp_indep_eq measurable_snd.comap_le (F.le 1) hS indep.symm
  filter_upwards [h] with ω hω
  rw [hω, integral_P]
  norm_num [S₁, coin]

/-! ### The theorems on this space -/

-- The gains add up to the outcome minus `1/4`.
example : (fun ω => ∑ t ∈ range 2, (P[R | F (t + 1)] ω - P[R | F t] ω)) =ᵐ[P]
    fun ω => R ω - 1 / 4 := by
  have h := (sum_increments (μ := P) F R).1 2 Integrable.of_finite
    (measurable_of_countable R).stronglyMeasurable
  rw [condExp_R_zero] at h
  exact h

-- The same mean product with the score, `1/8`, at both steps.
example : ∫ ω, (P[R | F 1] ω - P[R | F 0] ω) * S₀ ω ∂P = 1 / 8 ∧
    ∫ ω, (P[R | F 2] ω - P[R | F 1] ω) * S₁ ω ∂P = 1 / 8 := by
  have h0 := (integral_increment_smul (μ := P) (ℱ := F) (memLp R) S₀_meas (memLp S₀) S₀_mean).1
  have h1 := (integral_increment_smul (μ := P) (ℱ := F) (memLp R) S₁_meas (memLp S₁) S₁_mean).1
  simp only [smul_eq_mul] at h0 h1
  refine ⟨h0.trans ?_, h1.trans ?_⟩ <;>
  · rw [integral_P]; norm_num [R, S₀, S₁, coin]

-- With the estimate `1/4` at both times, the error of the second step is `-1/8`.
example : ∫ ω, (1 / 4 - P[R | F (1 + 1)] ω) * S₁ ω ∂P = -1 / 8 := by
  have h := (integral_estimated_increment_smul (μ := P) (ℱ := F) (memLp R) S₁_meas (memLp S₁)
    S₁_mean (V₀ := fun _ => 1 / 4) (V₁ := fun _ => 1 / 4) stronglyMeasurable_const
    (memLp fun _ => 1 / 4) (memLp fun _ => 1 / 4)).1
  simp only [smul_eq_mul, sub_self, zero_mul, integral_zero, zero_sub] at h
  rw [← h, integral_P]
  norm_num [R, S₁, coin]

-- The scores of the two steps.
private noncomputable def S (t : ℕ) : Bool × Bool → ℝ := if t = 0 then S₀ else S₁

private lemma norm_S (t : ℕ) (ω : Bool × Bool) : ‖S t ω‖ = 1 / 2 := by
  obtain ⟨a, b⟩ := ω
  unfold S S₀ S₁ coin
  split_ifs <;> cases a <;> cases b <;> norm_num

-- Second moments `3/64` with the gains and `3/32` with the outcome minus `1/4`: a ratio of `2`.
example : ∑ t ∈ range 2, ∫ ω, ‖(P[R | F (t + 1)] ω - P[R | F t] ω) • S t ω‖ ^ 2 ∂P =
      3 / 64 ∧
    ∑ t ∈ range 2, ∫ ω, ‖(R ω - P[R | F 0] ω) • S t ω‖ ^ 2 ∂P = 3 / 32 := by
  have h := (sum_second_moments (T := 2) (μ := P) (ℱ := F) (memLp R)
    (measurable_of_countable R).stronglyMeasurable S (1 / 2)).2.2
    (fun t _ => Filter.Eventually.of_forall (norm_S t))
  have hv : ∫ ω, (R ω - P[R | F 0] ω) ^ 2 ∂P = 3 / 16 := by
    rw [condExp_R_zero, integral_P]
    norm_num [R, coin]
  rw [hv] at h
  refine ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩

end MathlibExt.Probability.DoobIncrementsTests
