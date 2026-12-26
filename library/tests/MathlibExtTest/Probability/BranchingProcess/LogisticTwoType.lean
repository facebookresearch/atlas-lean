/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Tests for the two-type logistic branching process with mutation and its
Gillespie–Wright–Fisher limit: the moments of binary offspring rates (replacement by `2` children
at rate `b`, by none at rate `d`), the total rate and a jump probability of the chain at an
explicit state, the holding time, the time change `K t` and the law of the first step of the
jump–hold chain, values of the Gillespie–Wright–Fisher generator computed by hand (including its
squared noise coefficient with the plus sign), an instance of Katzenberger's computation and of the
moment duality, non-vacuity and non-triviality of the martingale problem, and a sequence of
parameters and initial laws that satisfies every hypothesis of the wanted convergence theorem
`WantedExt.Probability.BranchingProcess.LogisticTwoTypeWanted.tendstoInDistribution_frequencyPath`.
-/

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (JumpHold.jumpTime JumpHold.holdingTime
  JumpHold.path_eq_ctmcJumpChain JumpHold.inputMeasure JumpHold.stepMeasure)

/-! ### Binary offspring rates -/

/-- **Binary offspring rates**: an individual is replaced by `2` children (a birth) at rate `b`
and by none (a death) at rate `d`. -/
noncomputable def binaryRates (b d : ℝ≥0) : Measure ℕ :=
  b • Measure.dirac 2 + d • Measure.dirac 0

instance (b d : ℝ≥0) : IsFiniteMeasure (binaryRates b d) := by
  unfold binaryRates
  infer_instance

theorem integral_binaryRates (b d : ℝ≥0) (f : ℕ → ℝ) :
    ∫ i, f i ∂binaryRates b d = b * f 2 + d * f 0 := by
  have hb : Integrable f (b • Measure.dirac 2) :=
    (integrable_dirac (a := 2) eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  have hd : Integrable f (d • Measure.dirac 0) :=
    (integrable_dirac (a := 0) eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  rw [binaryRates, integral_add_measure hb hd, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp [NNReal.smul_def]

/-- The mean net reproduction rate of the binary offspring rates is `b - d`. -/
example (b d : ℝ≥0) : offspringMean (binaryRates b d) = b - d := by
  rw [offspringMean, integral_binaryRates]
  norm_num
  ring

/-- The second moment of the net offspring number of the binary offspring rates is `b + d`. -/
example (b d : ℝ≥0) : offspringSecondMoment (binaryRates b d) = b + d := by
  rw [offspringSecondMoment, integral_binaryRates]
  norm_num

/-! ### The jump rates at an explicit state -/

/-- The jump rates with binary offspring rates `μp = 3 δ₂ + δ₀`, `μm = 2 δ₂ + δ₀`, `m = 1`,
`θp = 1`, `θm = 2` and `K = 10`. -/
noncomputable def κ₀ : ℕ × ℕ → Measure (ℕ × ℕ) :=
  rateMeasure (binaryRates 3 1) (binaryRates 2 1) 1 1 2 10

theorem binaryRates_univ (b d : ℝ≥0) : binaryRates b d univ = b + d := by
  simp [binaryRates]

/-- The total rate out of `(2, 1)`: `2 · 4 + 1 · 3 + 3² / 10 + 2 / 10 + 2 / 10 = 123 / 10`. -/
theorem κ₀_univ : κ₀ (2, 1) univ = ((123 / 10 : ℝ≥0) : ℝ≥0∞) := by
  rw [κ₀, rateMeasure_univ, binaryRates_univ, binaryRates_univ]
  norm_cast
  norm_num

/-- The rate of the jump from `(2, 1)` to `(3, 1)`, a birth of type `+`: `2 · 3 = 6`. -/
theorem κ₀_singleton : κ₀ (2, 1) {(3, 1)} = 6 := by
  simp [κ₀, rateMeasure, binaryRates,
    Measure.map_apply measurable_from_nat (measurableSet_singleton _)]
  norm_num

/-- The holding rate at `(2, 1)` is the total rate `123 / 10`. -/
theorem holdRate_κ₀ : holdRate κ₀ (2, 1) = 123 / 10 := by
  have h : ¬(κ₀ (2, 1) univ = 0 ∨ κ₀ (2, 1) univ = ∞) := by
    rw [κ₀_univ]
    simp only [ENNReal.coe_eq_zero, ENNReal.coe_ne_top, or_false]
    norm_num
  rw [holdRate, ite_eq_right h, κ₀_univ, ENNReal.coe_toReal]
  norm_num

/-- From `(2, 1)` the next jump is a birth of type `+` with probability `6 / (123 / 10) = 20 / 41`
(`holdRate_mul_jumpPMF`). -/
theorem jumpPMF_κ₀ : (jumpPMF κ₀ (2, 1) (3, 1)).toReal = 20 / 41 := by
  have h := holdRate_mul_jumpPMF (κ := κ₀) (x := (2, 1))
    (by rw [κ₀_univ, ENNReal.coe_ne_zero]; norm_num) (by rw [κ₀_univ]; exact ENNReal.coe_ne_top)
    (3, 1)
  rw [holdRate_κ₀, κ₀_singleton] at h
  norm_num at h
  linarith

/-! ### The jump–hold chain and its paths -/

/-- The holding rate at `(3, 1)` is the total rate
`3 · 4 + 1 · 3 + 4² / 10 + 3 / 10 + 2 / 10 = 171 / 10`. -/
theorem holdRate_κ₀_three_one : holdRate κ₀ (3, 1) = 171 / 10 := by
  have hu : κ₀ (3, 1) univ = ((171 / 10 : ℝ≥0) : ℝ≥0∞) := by
    rw [κ₀, rateMeasure_univ, binaryRates_univ, binaryRates_univ]
    norm_cast
    norm_num
  have h : ¬(κ₀ (3, 1) univ = 0 ∨ κ₀ (3, 1) univ = ∞) := by
    rw [hu]
    simp only [ENNReal.coe_eq_zero, ENNReal.coe_ne_top, or_false]
    norm_num
  rw [holdRate, ite_eq_right h, hu, ENNReal.coe_toReal]
  norm_num

/-- Deterministic steps from `(2, 1)`: every step sends every state to `(3, 1)`, with clock `1`. -/
def ω₁ : Sample (ℕ × ℕ) :=
  ((2, 1), fun _ => (fun _ => (3, 1), 1))

/-- Along `ω₁`, the first jump time of the chain with jump rates `κ₀` is the first clock divided
by the holding rate at `(2, 1)`: `1 / (123 / 10) = 10 / 123`. -/
theorem jumpTime_ω₁_one : JumpHold.jumpTime (holdRate κ₀) ω₁.1 ω₁.2 (0 + 1) = 10 / 123 := by
  simp [JumpHold.jumpTime, JumpHold.holdingTime, ProbabilityTheory.ctmcJumpChain, ω₁,
    holdRate_κ₀]

/-- Along `ω₁`, the second jump time is `10 / 123 + 1 / (171 / 10)`, the second holding time being
the second clock divided by the holding rate at `(3, 1)`. -/
theorem jumpTime_ω₁_two :
    JumpHold.jumpTime (holdRate κ₀) ω₁.1 ω₁.2 (1 + 1) = 10 / 123 + 10 / 171 := by
  simp [JumpHold.jumpTime, Finset.sum_range_succ, JumpHold.holdingTime,
    ProbabilityTheory.ctmcJumpChain, ω₁, holdRate_κ₀, holdRate_κ₀_three_one]

/-- **The holding time is the clock divided by the holding rate.** Along `ω₁`, the chain with jump
rates `κ₀` stays at `(2, 1)` during the times `s` with `0 ≤ s < 10 / 123`. -/
theorem path_ω₁_of_lt {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 10 / 123) : path κ₀ ω₁ s = (2, 1) := by
  have h := JumpHold.path_eq_ctmcJumpChain (holdRate_pos κ₀) (x := ω₁.1) (ω := ω₁.2) (s := s)
    (k := 0) (fun _ => zero_le_one) (by simpa [JumpHold.jumpTime] using hs0)
    (by rw [jumpTime_ω₁_one]; exact hs)
  simpa [path, ProbabilityTheory.ctmcJumpChain, ω₁] using h

/-- Along `ω₁`, the chain is at `(3, 1)` from time `10 / 123` until its next jump time
`10 / 123 + 10 / 171`. -/
theorem path_ω₁_of_le {s : ℝ} (hs : 10 / 123 ≤ s) (hs' : s < 10 / 123 + 10 / 171) :
    path κ₀ ω₁ s = (3, 1) := by
  have h := JumpHold.path_eq_ctmcJumpChain (holdRate_pos κ₀) (x := ω₁.1) (ω := ω₁.2) (s := s)
    (k := 1) (fun _ => zero_le_one) (by rw [← jumpTime_ω₁_one] at hs; exact hs)
    (by rw [jumpTime_ω₁_two]; exact hs')
  simpa [path, ProbabilityTheory.ctmcJumpChain, ω₁] using h

/-- **The time change `K t`.** With `K = 2`, the fraction of type `-` along `ω₁` on `[0, 1 / 20]`
is `1 / 3`, its value at `(2, 1)`, before time `5 / 123`, and `1 / 4`, its value at `(3, 1)`, from
time `5 / 123` on: the chain jumps at time `10 / 123 = 2 · (5 / 123)` (`path_ω₁_of_lt`,
`path_ω₁_of_le`). -/
theorem frequencyPath_ω₁ (t : Icc (0 : ℝ) (1 / 20)) :
    frequencyPath κ₀ 2 (1 / 20) ω₁ t = if (5 / 123 : ℝ) ≤ t then 1 / 4 else 1 / 3 := by
  have hc : IsCadlag (fun t : Icc (0 : ℝ) (1 / 20) =>
      1 / 3 - MathlibExt.Probability.Martingale.stepInd (1 / 20) (5 / 123) t / 12) :=
    (MathlibExt.Probability.Martingale.isCadlag_stepInd (1 / 20) (5 / 123)).continuous_comp
      (g := fun y : ℝ => 1 / 3 - y / 12) (by fun_prop)
  have hf : frequencyPath κ₀ 2 (1 / 20) ω₁ = toSkorokhod (fun t : Icc (0 : ℝ) (1 / 20) =>
      1 / 3 - MathlibExt.Probability.Martingale.stepInd (1 / 20) (5 / 123) t / 12) := by
    unfold frequencyPath
    congr 1
    funext t
    obtain ⟨t, ht0, ht1⟩ := t
    by_cases h : (5 / 123 : ℝ) ≤ t
    · rw [path_ω₁_of_le (s := ((2 : ℕ) : ℝ) * t) (by push_cast; linarith)
        (by push_cast; linarith)]
      simp [frequency, MathlibExt.Probability.Martingale.stepInd, h]
      norm_num
    · rw [path_ω₁_of_lt (s := ((2 : ℕ) : ℝ) * t) (by push_cast; linarith)
        (by push_cast; linarith)]
      simp [frequency, MathlibExt.Probability.Martingale.stepInd, h]
      norm_num
  rw [hf, toSkorokhod_of_isCadlag hc]
  by_cases h : (5 / 123 : ℝ) ≤ t
  · simp [MathlibExt.Probability.Martingale.stepInd, h]
    norm_num
  · simp [MathlibExt.Probability.Martingale.stepInd, h]

/-- The path on `[0, T]` of the process `W t ω = t` is the identity of `[0, T]`. -/
example (T : ℝ) (t : Icc (0 : ℝ) T) :
    restrictPath T (fun (s : ℝ≥0) (_ : Unit) => (s : ℝ)) () t = t := by
  have hc : IsCadlag (fun t : Icc (0 : ℝ) T => ((Real.toNNReal t : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp continuous_subtype_val)).isCadlag
  have h := toSkorokhod_of_isCadlag hc t
  rw [Real.coe_toNNReal _ t.2.1] at h
  exact h

/-- Under `law κ ν`, the first clock has the exponential law of rate `1`. -/
example (κ : ℕ × ℕ → Measure (ℕ × ℕ)) (ν : Measure (ℕ × ℕ)) [IsProbabilityMeasure ν] :
    (law κ ν).map (fun ω => (ω.2 0).2) = expMeasure 1 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have h1 : (fun ω : Sample (ℕ × ℕ) => (ω.2 0).2) =
      Prod.snd ∘ (fun ω' : ℕ → (ℕ × ℕ → ℕ × ℕ) × ℝ => ω' 0) ∘ Prod.snd := rfl
  rw [h1, ← Measure.map_map measurable_snd ((measurable_pi_apply 0).comp measurable_snd),
    ← Measure.map_map (measurable_pi_apply 0) measurable_snd, law, Measure.map_snd_prod,
    measure_univ, one_smul, JumpHold.inputMeasure, Measure.infinitePi_map_eval,
    JumpHold.stepMeasure, Measure.map_snd_prod, measure_univ, one_smul]

/-- Under `law κ ν`, the first step sends a state `x` to a state with law `jumpPMF κ x`. -/
theorem law_map_step (κ : ℕ × ℕ → Measure (ℕ × ℕ)) (ν : Measure (ℕ × ℕ)) [IsProbabilityMeasure ν]
    (x : ℕ × ℕ) : (law κ ν).map (fun ω => (ω.2 0).1 x) = (jumpPMF κ x).toMeasure := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have h1 : (fun ω : Sample (ℕ × ℕ) => (ω.2 0).1 x) =
      (fun ξ : ℕ × ℕ → ℕ × ℕ => ξ x) ∘ Prod.fst ∘
        (fun ω' : ℕ → (ℕ × ℕ → ℕ × ℕ) × ℝ => ω' 0) ∘ Prod.snd := rfl
  rw [h1, ← Measure.map_map (measurable_pi_apply x)
      (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)),
    ← Measure.map_map measurable_fst ((measurable_pi_apply 0).comp measurable_snd),
    ← Measure.map_map (measurable_pi_apply 0) measurable_snd, law, Measure.map_snd_prod,
    measure_univ, one_smul, JumpHold.inputMeasure, Measure.infinitePi_map_eval,
    JumpHold.stepMeasure, Measure.map_fst_prod, measure_univ, one_smul,
    Measure.infinitePi_map_eval]

/-- Under `law κ₀ ν`, the first step sends `(2, 1)` to `(3, 1)` with probability `20 / 41`
(`law_map_step`, `jumpPMF_κ₀`). -/
example (ν : Measure (ℕ × ℕ)) [IsProbabilityMeasure ν] :
    ((law κ₀ ν).map (fun ω => (ω.2 0).1 (2, 1)) {(3, 1)}).toReal = 20 / 41 := by
  rw [law_map_step, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact jumpPMF_κ₀

/-! ### The Gillespie–Wright–Fisher generator -/

theorem deriv_sq_fun : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := by
  funext y
  simp

/-- With `m = 1`, `sp = 1`, `sm = 0`, `vp = 3`, `vm = 1` and no mutation, the generator applied to
the identity is the drift: at `w = 1 / 2` it is `-((1 - 3) - (0 - 1)) · (1 / 4) = 1 / 4`. -/
theorem gwf_id : gillespieWrightFisherGenerator 1 1 0 3 1 0 0 (fun y => y) (1 / 2) = 1 / 4 := by
  simp [gillespieWrightFisherGenerator]
  norm_num

/-- With the same parameters, the generator applied to `y ↦ y ^ 2` at `w = 1 / 2` is
`1 / 4 · 1 + σ² / 2 · 2` with `σ² = (1 + 3 / 2 + 1 / 2) / 4 = 3 / 4`, that is `1`. -/
theorem gwf_sq : gillespieWrightFisherGenerator 1 1 0 3 1 0 0 (fun y => y ^ 2) (1 / 2) = 1 := by
  simp [gillespieWrightFisherGenerator, deriv_sq_fun]
  norm_num

/-- **The squared noise coefficient has the plus sign.** `L (y²) - 2 w L (y)` is the squared noise
coefficient: with `m = 1`, `vp = 3`, `vm = 1` at `w = 1 / 2` it is
`(m + vm) w (1 - w) + (vp - vm) w² (1 - w) = 1 / 2 + 1 / 4 = 3 / 4`, and not the value
`(m + vm) w (1 - w) - (vp - vm) w² (1 - w) = 1 / 4` of the coefficient printed in the statement of
Theorem 2 of Dai Pra and Kern (2026). -/
example :
    gillespieWrightFisherGenerator 1 1 0 3 1 0 0 (fun y => y ^ 2) (1 / 2) -
        2 * (1 / 2) * gillespieWrightFisherGenerator 1 1 0 3 1 0 0 (fun y => y) (1 / 2) =
      (1 + 1) * (1 / 2) * (1 - 1 / 2) + (3 - 1) * (1 / 2) ^ 2 * (1 - 1 / 2) ∧
    gillespieWrightFisherGenerator 1 1 0 3 1 0 0 (fun y => y ^ 2) (1 / 2) -
        2 * (1 / 2) * gillespieWrightFisherGenerator 1 1 0 3 1 0 0 (fun y => y) (1 / 2) ≠
      (1 + 1) * (1 / 2) * (1 - 1 / 2) - (3 - 1) * (1 / 2) ^ 2 * (1 - 1 / 2) := by
  rw [gwf_id, gwf_sq]
  norm_num

/-! ### The operator of order `1` -/

/-- The derivative along `(1, 0)` of the first coordinate is `1`. -/
theorem lineDeriv_fst_fst (x : ℝ × ℝ) : lineDeriv ℝ (fun y : ℝ × ℝ => y.1) x (1, 0) = 1 := by
  simp [lineDeriv]

/-- The derivative along `(0, 1)` of the first coordinate is `0`. -/
theorem lineDeriv_fst_snd (x : ℝ × ℝ) : lineDeriv ℝ (fun y : ℝ × ℝ => y.1) x (0, 1) = 0 := by
  simp [lineDeriv]

/-- On the first coordinate the operator of order `1` is the drift of `x₊`,
`sp x₊ + θm x₋ - θp x₊`, read off the definition (the second derivatives vanish). -/
example (m sp sm vp vm θp θm : ℝ) (x : ℝ × ℝ) :
    slowGenerator m sp sm vp vm θp θm (fun y => y.1) x = sp * x.1 + θm * x.2 - θp * x.1 := by
  simp only [slowGenerator, lineDeriv_fst_fst, lineDeriv_fst_snd]
  simp [lineDeriv]

/-- On the first coordinate the drift of order `K` is `m (1 - (x₊ + x₋)) x₊`, read off the
definition. -/
example (m : ℝ) (x : ℝ × ℝ) : fastDrift m (fun y => y.1) x = m * (1 - (x.1 + x.2)) * x.1 := by
  simp only [fastDrift, lineDeriv_fst_fst, lineDeriv_fst_snd]
  ring

/-- At `(1 / 3, 1 / 2)`, off the line `x₊ + x₋ = 1`, the drift of order `K` with `m = 1` moves the
first coordinate, at rate `(1 - 5 / 6) · (1 / 3) = 1 / 18`, but not the squared fraction of type
`-` (`fastDrift_frequency`). -/
example : fastDrift 1 (fun y => y.1) (1 / 3, 1 / 2) = 1 / 18 ∧
    fastDrift 1 (fun x => frequency x ^ 2) (1 / 3, 1 / 2) = 0 := by
  constructor
  · simp only [fastDrift, lineDeriv_fst_fst, lineDeriv_fst_snd]
    norm_num
  · exact fastDrift_frequency 1 (φ := fun y => y ^ 2) (by fun_prop) (by norm_num)

/-- Katzenberger's computation for `φ (y) = y ^ 2` at `(1 / 2, 1 / 2)`, with the parameters of
`gwf_sq`: the operator of order `1` applied to the squared frequency is `1`. -/
example : slowGenerator 1 1 0 3 1 0 0 (fun x => frequency x ^ 2) (1 / 2, 1 / 2) = 1 := by
  have h := slowGenerator_comp_frequency 1 1 0 3 1 0 0 (φ := fun y => y ^ 2) (by fun_prop) (1 / 2)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, gwf_sq] at h
  exact h

/-! ### Moment duality -/

/-- The moment duality at `n = 2`, `w = 1 / 2` with `m = 1`, `sp = 1`, `sm = 0`, `vp = vm = 1`,
`θp = 1`, `θm = 0`. The generator gives `1 / 4 · 1 + (2 / 4) / 2 · 2 = 3 / 4`; the dual generator
with coalescence rate `2`, killing rate `1` and branching rate `1` gives
`(2 + 2) (1 / 2 - 1 / 4) + 2 (1 / 8 - 1 / 4) = 3 / 4`. -/
example : gillespieWrightFisherGenerator 1 1 0 1 1 1 0 (fun y => y ^ 2) (1 / 2) = 3 / 4 ∧
    dualGenerator 2 1 1 (fun k => (1 / 2 : ℝ) ^ k) 2 = 3 / 4 := by
  constructor
  · simp [gillespieWrightFisherGenerator, deriv_sq_fun]
    norm_num
  · simp [dualGenerator]
    norm_num

/-- The same duality read off `gillespieWrightFisherGenerator_pow_eq_dualGenerator`. -/
example : gillespieWrightFisherGenerator 1 1 0 1 1 1 0 (fun y => y ^ 2) (1 / 2) =
    dualGenerator 2 1 1 (fun k => (1 / 2 : ℝ) ^ k) 2 := by
  rw [gillespieWrightFisherGenerator_pow_eq_dualGenerator]
  norm_num

/-! ### The martingale problem -/

section MartingaleProblem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Without mutation from `+` to `-` (`θp = 0`), the constant process `0` solves the martingale
problem: at `w = 0` the drift and the squared noise coefficient vanish. -/
theorem isGillespieWrightFisherSolution_zero (m sp sm vp vm θm : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (μ : Measure Ω) :
    IsGillespieWrightFisherSolution m sp sm vp vm 0 θm ℱ μ (fun _ _ => 0) := by
  refine ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ => continuous_const,
    stronglyAdapted_const ℱ 0, fun f _ => ?_⟩
  have h : (fun (t : ℝ≥0) (_ : Ω) => f 0 - f 0 - ∫ _ in (0 : ℝ)..(t : ℝ),
      gillespieWrightFisherGenerator m sp sm vp vm 0 θm f 0) = 0 := by
    funext t ω
    simp [gillespieWrightFisherGenerator]
  rw [h]
  exact martingale_zero ℝ ℱ μ

/-- Without mutation from `-` to `+` (`θm = 0`), the constant process `1` solves the martingale
problem. -/
theorem isGillespieWrightFisherSolution_one (m sp sm vp vm θp : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (μ : Measure Ω) :
    IsGillespieWrightFisherSolution m sp sm vp vm θp 0 ℱ μ (fun _ _ => 1) := by
  refine ⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun _ => continuous_const,
    stronglyAdapted_const ℱ 1, fun f _ => ?_⟩
  have h : (fun (t : ℝ≥0) (_ : Ω) => f 1 - f 1 - ∫ _ in (0 : ℝ)..(t : ℝ),
      gillespieWrightFisherGenerator m sp sm vp vm θp 0 f 1) = 0 := by
    funext t ω
    simp [gillespieWrightFisherGenerator]
  rw [h]
  exact martingale_zero ℝ ℱ μ

/-- With mutation from `+` to `-` (`θp ≠ 0`), the constant process `0` does not solve the martingale
problem under a probability measure: for `f = id` the process `-θp t` would be a martingale. -/
example (m sp sm vp vm θp θm : ℝ) (hθ : θp ≠ 0) (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    ¬IsGillespieWrightFisherSolution m sp sm vp vm θp θm ℱ μ (fun _ _ => 0) := by
  rintro ⟨-, -, -, h⟩
  have hm := (h id contDiff_id).setIntegral_eq (zero_le_one : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
  simp [gillespieWrightFisherGenerator] at hm
  exact hθ hm

end MartingaleProblem

/-! ### The hypotheses of the convergence theorem can hold -/

/-- Binary offspring rates of type `+` with the selective advantage `s / K`: births at rate
`2 + s / K` and deaths at rate `1`. -/
noncomputable def binarySeq (s : ℝ≥0) (K : ℕ) : Measure ℕ :=
  binaryRates (2 + s / K) 1

instance (s : ℝ≥0) (K : ℕ) : IsFiniteMeasure (binarySeq s K) := by
  unfold binarySeq
  infer_instance

theorem offspringMean_binaryRates (b d : ℝ≥0) : offspringMean (binaryRates b d) = b - d := by
  rw [offspringMean, integral_binaryRates]
  norm_num
  ring

theorem offspringSecondMoment_binaryRates (b d : ℝ≥0) :
    offspringSecondMoment (binaryRates b d) = b + d := by
  rw [offspringSecondMoment, integral_binaryRates]
  norm_num

/-- The mean net reproduction rate of `binarySeq s K` is `1 + s / K` (`offspringMean_binaryRates`),
so `K (offspringMean (binarySeq s K) - 1)` tends to `s`. -/
theorem tendsto_offspringMean_binarySeq (s : ℝ≥0) :
    Tendsto (fun K : ℕ => (K : ℝ) * (offspringMean (binarySeq s K) - ((1 : ℝ≥0) : ℝ))) atTop
      (𝓝 s) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  rw [binarySeq, offspringMean_binaryRates]
  push_cast
  field_simp
  ring

/-- The second moment of `binarySeq s K` tends to `3`. -/
theorem tendsto_offspringSecondMoment_binarySeq (s : ℝ≥0) :
    Tendsto (fun K : ℕ => offspringSecondMoment (binarySeq s K)) atTop (𝓝 3) := by
  have h : Tendsto (fun K : ℕ => (2 : ℝ) + s * (K : ℝ)⁻¹ + 1) atTop (𝓝 (2 + s * 0 + 1)) :=
    ((tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat).const_add 2).add_const 1
  rw [show (2 : ℝ) + s * 0 + 1 = 3 by ring] at h
  refine h.congr fun K => ?_
  rw [binarySeq, offspringSecondMoment_binaryRates]
  push_cast
  ring

theorem lintegral_binaryRates (b d : ℝ≥0) :
    ∫⁻ i, (i : ℝ≥0∞) ^ (2 + (1 : ℝ)) ∂binaryRates b d = 8 * b := by
  rw [binaryRates, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  norm_num
  rw [ENNReal.smul_def, smul_eq_mul, mul_comm]

/-- The moment of order `2 + 1` of the binary offspring rates is bounded along `binarySeq s` and
for the rates `2 δ₂ + δ₀` of type `-`. -/
theorem lintegral_binarySeq_le (s : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ K, ∫⁻ i, (i : ℝ≥0∞) ^ (2 + (1 : ℝ)) ∂binarySeq s K ≤ C ∧
      ∫⁻ i, (i : ℝ≥0∞) ^ (2 + (1 : ℝ)) ∂binaryRates 2 1 ≤ C := by
  refine ⟨8 * (2 + s), fun K => ⟨?_, ?_⟩⟩
  · have hK : s / K ≤ s := by
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp
      · exact div_le_self (zero_le : 0 ≤ s) (by exact_mod_cast hK)
    rw [binarySeq, lintegral_binaryRates]
    exact_mod_cast (show (8 : ℝ≥0) * (2 + s / K) ≤ 8 * (2 + s) by gcongr)
  · rw [lintegral_binaryRates]
    exact_mod_cast (show (8 : ℝ≥0) * 2 ≤ 8 * (2 + s) by
      gcongr
      exact le_add_of_nonneg_right (zero_le : 0 ≤ s))

/-- The initial states `(K, 0)`, all of type `+` at carrying capacity, divided by `K`, converge in
law to `(1, 0) = (1 - W₀, W₀)` with `W₀ = 0`. -/
theorem tendstoInDistribution_initial :
    TendstoInDistribution (fun (K : ℕ) (x : ℕ × ℕ) => ((x.1 : ℝ) / K, (x.2 : ℝ) / K)) atTop
      (fun w => (1 - w, w)) (fun K => Measure.dirac ((K, 0) : ℕ × ℕ)) (Measure.dirac (0 : ℝ)) where
  forall_aemeasurable K := (measurable_of_countable _).aemeasurable
  aemeasurable_limit := by fun_prop
  tendsto := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    apply ProbabilityMeasure.toMeasure_injective
    have hK0 : (K : ℝ) ≠ 0 := by positivity
    simp only [Measure.coe_toProbabilityMeasure]
    rw [Measure.map_dirac' (f := fun x : ℕ × ℕ => ((x.1 : ℝ) / K, (x.2 : ℝ) / K))
      (measurable_of_countable _), Measure.map_dirac' (f := fun w : ℝ => (1 - w, w)) (by fun_prop)]
    simp [hK0]

/-- **Non-vacuity of the convergence theorem.** The binary offspring rates `binarySeq s K` of type
`+` and `2 δ₂ + δ₀` of type `-`, with `m = 1`, `sp = s`, `sm = 0`, `vp = vm = 3` and `η = 1`, and
the initial states `(K, 0)` with `W₀ = 0` satisfy every hypothesis of
`WantedExt.Probability.BranchingProcess.LogisticTwoTypeWanted.tendstoInDistribution_frequencyPath`.
For `θp = 0` the constant process `0` on a one-point space solves the martingale problem with
initial law `δ₀`, as the conclusion's first part asserts. -/
example (s θm : ℝ≥0) :
    (0 : ℝ≥0) < 1 ∧ (0 : ℝ) < 3 ∧ (0 : ℝ) < 1 ∧
      Tendsto (fun K : ℕ => (K : ℝ) * (offspringMean (binarySeq s K) - ((1 : ℝ≥0) : ℝ))) atTop
        (𝓝 s) ∧
      Tendsto (fun K : ℕ => (K : ℝ) * (offspringMean (binaryRates 2 1) - ((1 : ℝ≥0) : ℝ))) atTop
        (𝓝 0) ∧
      Tendsto (fun K => offspringSecondMoment (binarySeq s K)) atTop (𝓝 3) ∧
      Tendsto (fun _ : ℕ => offspringSecondMoment (binaryRates 2 1)) atTop (𝓝 3) ∧
      (∃ C : ℝ≥0, ∀ K, ∫⁻ i, (i : ℝ≥0∞) ^ (2 + (1 : ℝ)) ∂binarySeq s K ≤ C ∧
        ∫⁻ i, (i : ℝ≥0∞) ^ (2 + (1 : ℝ)) ∂binaryRates 2 1 ≤ C) ∧
      TendstoInDistribution (fun (K : ℕ) (x : ℕ × ℕ) => ((x.1 : ℝ) / K, (x.2 : ℝ) / K)) atTop
        (fun w => (1 - w, w)) (fun K => Measure.dirac ((K, 0) : ℕ × ℕ)) (Measure.dirac (0 : ℝ)) ∧
      IsGillespieWrightFisherSolution ((1 : ℝ≥0) : ℝ) s 0 3 3 ((0 : ℝ≥0) : ℝ) θm
        (⊥ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit)) (Measure.dirac ()) (fun _ _ => 0) ∧
      (Measure.dirac ()).map (fun _ : Unit => (0 : ℝ)) = Measure.dirac 0 := by
  refine ⟨one_pos, by norm_num, one_pos, tendsto_offspringMean_binarySeq s, ?_,
    tendsto_offspringSecondMoment_binarySeq s, ?_, lintegral_binarySeq_le s,
    tendstoInDistribution_initial, ?_, ?_⟩
  · refine tendsto_const_nhds.congr fun K => ?_
    rw [offspringMean_binaryRates]
    norm_num
  · refine tendsto_const_nhds.congr fun K => ?_
    rw [offspringSecondMoment_binaryRates]
    norm_num
  · simpa using isGillespieWrightFisherSolution_zero 1 s 0 3 3 θm
      (⊥ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit)) (Measure.dirac ())
  · simp

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
