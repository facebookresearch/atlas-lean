/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SampledEpidemicTree

/-!
# Tests for the sampled tree of an epidemic with age-dependent removal

* Contour order: the first infective precedes the infectives it infects; of two infectives
  infected by the same infective, the one infected later comes first, and so do its descendants.
* Branches toward the later tip: for two tips infected by the first infective, and for a tip
  infected by an earlier tip, the branch is the later tip's ancestor-or-self infected by their
  most recent common ancestor.
* Kernels: `U(0) = 1`, so the killing probability after a sample at time `t` is `1 / U(t)`, and
  `C(z) = 0` for `z ≤ 0`.
* Scale function: for `λ ≥ 0`, the Laplace exponent of `killedLifespanMeasure` is
  `ψ₁(λ) - q`, with `ψ₁` the Laplace exponent of `b c₁ V₁`.
* Sampled tips and paths: a first infective sampled at time `t / 2` is a sampled tip; a single
  sampling time in `(0, t]` is a valid path; the chain's first path law is the law of `S₁`.
-/

open MeasureTheory Set Domains.Biology.Epidemiology.SampledEpidemicTree
open Domains.Biology.PopulationGenetics
open scoped ENNReal

namespace DomainsTest.Biology.Epidemiology.SampledEpidemicTree

/-! ### Contour order -/

/-- The first infective precedes the first infective it infects. -/
example : ContourPrecedes [] [0] := List.Lex.nil

/-- An infective precedes the infectives it infects. -/
example : ContourPrecedes [1] [0, 1] := List.Lex.cons List.Lex.nil

/-- Of the first two infectives infected by the first infective, the later one comes first. -/
example : ContourPrecedes [1] [0] := List.Lex.rel (by decide)

/-- The descendants of the later one also come before the earlier one. -/
example : ContourPrecedes [0, 1] [0] := List.Lex.rel (by decide)

/-- The earlier one does not precede the later one. -/
example : ¬ ContourPrecedes [0] [1] := by
  intro h
  cases h with
  | rel h => exact absurd h (by decide)

/-! ### Branches toward the later tip -/

/-- For the infectives `[1]` and `[0]` infected by the first infective, the branch toward `[0]` is
`[0]` itself. -/
example : branchToward [1] [0] = [0] := by
  have h : mrcaDepth [1] [0] = 1 := by
    classical
    unfold mrcaDepth
    rw [Nat.find_eq_iff]
    refine ⟨by simp, fun n hn => ?_⟩
    interval_cases n
    decide
  simp [branchToward, h]

/-- For a tip `[2]` and a tip `[0, 2]` that it infected, the branch toward `[0, 2]` is `[0, 2]`. -/
example : branchToward [2] [0, 2] = [0, 2] := by
  have h : mrcaDepth [2] [0, 2] = 1 := by
    classical
    unfold mrcaDepth
    rw [Nat.find_eq_iff]
    refine ⟨by simp, fun n hn => ?_⟩
    interval_cases n
    decide
  simp [branchToward, h]

/-- For the infectives `[1, 2]` and `[0, 2]` infected by `[2]`, the branch toward `[0, 2]` is
`[0, 2]`, a child of their most recent common ancestor `[2]`. -/
example : branchToward [1, 2] [0, 2] = [0, 2] := by
  have h : mrcaDepth [1, 2] [0, 2] = 1 := by
    classical
    unfold mrcaDepth
    rw [Nat.find_eq_iff]
    refine ⟨by simp, fun n hn => ?_⟩
    interval_cases n
    decide
  simp [branchToward, h]

/-- For `[0, 1]`, infected by `[1]`, and `[0]`, both descending from the first infective, the
branch toward `[0]` is `[0]`. -/
example : branchToward [0, 1] [0] = [0] := by
  have h : mrcaDepth [0, 1] [0] = 1 := by
    classical
    unfold mrcaDepth
    rw [Nat.find_eq_iff]
    refine ⟨by simp, fun n hn => ?_⟩
    interval_cases n
    decide
  simp [branchToward, h]

/-! ### Kernels -/

/-- `U(0) = 1`. -/
example (M : EpidemicModel) (W : ℝ → ℝ) : primitiveScale M W 0 = 1 := by
  simp [primitiveScale]

/-- At `x = t` the quotient `k(x)` is `1 / U(t)`, the killing probability after a sample at the
observation time when `W` is the scale function of `killedLifespanMeasure M`. -/
example (M : EpidemicModel) (W : ℝ → ℝ) :
    killProb M W M.t = 1 / primitiveScale M W M.t := by
  simp [killProb, primitiveScale]

/-- `C(z) = 0` for `z ≤ 0`: no sampled infectious period ends at a nonpositive time. -/
example (M : EpidemicModel) (W : ℝ → ℝ) (z : ℝ) (hz : z ≤ 0) : convolvedScale M W z = 0 := by
  simp [convolvedScale, ENNReal.ofReal_of_nonpos hz]

/-- The epidemic is a probability measure. -/
example (M : EpidemicModel) : IsProbabilityMeasure (epidemicMeasure M) := inferInstance

/-! ### Scale function -/

/-- For `λ ≥ 0`, the Laplace exponent of `b c₁ V₁ + b c₂ δ_∞` is `ψ₁(λ) - q`. -/
example (M : EpidemicModel) (x : ℝ) (hx : 0 ≤ x) :
    SplittingTree.laplaceExponent (killedLifespanMeasure M) x =
      SplittingTree.laplaceExponent (ENNReal.ofReal (M.b * M.c1) • M.V1) x -
        sampledInfectionRate M := by
  set g : ℝ≥0∞ → ℝ := fun r => if r = ∞ then 1 else 1 - Real.exp (-(x * r.toReal)) with hg
  have hmeas : Measurable g := by
    refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
    exact measurable_const.sub
      (Real.measurable_exp.comp ((measurable_const.mul ENNReal.measurable_toReal).neg))
  have hIcc : ∀ r, g r ∈ Icc (0 : ℝ) 1 := by
    intro r
    simp only [hg]
    split_ifs
    · simp
    · have h1 : 0 ≤ x * r.toReal := mul_nonneg hx ENNReal.toReal_nonneg
      have h2 : Real.exp (-(x * r.toReal)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h3 : 0 < Real.exp (-(x * r.toReal)) := Real.exp_pos _
      constructor <;> linarith
  have hint : ∀ (μ : Measure ℝ≥0∞) [IsFiniteMeasure μ], Integrable g μ := fun μ _ =>
    Integrable.of_mem_Icc 0 1 hmeas.aemeasurable (Filter.Eventually.of_forall hIcc)
  have h₁ : Integrable g (ENNReal.ofReal (M.b * M.c1) • M.V1) :=
    (hint M.V1).smul_measure ENNReal.ofReal_ne_top
  have h₂ : Integrable g (ENNReal.ofReal (M.b * M.c2) • Measure.dirac (⊤ : ℝ≥0∞)) :=
    (hint _).smul_measure ENNReal.ofReal_ne_top
  have hq : (ENNReal.ofReal (M.b * M.c2)).toReal = M.b * M.c2 :=
    ENNReal.toReal_ofReal (mul_nonneg M.b_pos.le M.c2_nonneg)
  unfold SplittingTree.laplaceExponent killedLifespanMeasure sampledInfectionRate
  rw [integral_add_measure h₁ h₂, integral_smul_measure g (ENNReal.ofReal (M.b * M.c2)),
    integral_dirac, hq]
  simp [hg]
  ring

/-! ### Sampled tips and paths -/

/-- A first infective whose period ends with sampling at time `t / 2` is a sampled tip. -/
example (M : EpidemicModel) :
    IsSampledTip M (fun _ => ((true, ENNReal.ofReal (M.t / 2)), fun _ => 1)) [] := by
  have ht := M.t_pos
  refine ⟨trivial, rfl, ENNReal.ofReal_ne_top, ?_⟩
  simp only [toSplittingTree, SplittingTree.life, SplittingTree.birthTime]
  rw [ENNReal.toReal_ofReal (by linarith)]
  linarith

/-- A single sampling time in `(0, t]` is a valid path of one sampled tip. -/
example (M : EpidemicModel) : IsValidSampledPath M 0 (fun _ => M.t, fun i => i.elim0) :=
  ⟨fun _ => ⟨M.t_pos, le_rfl⟩, fun i => i.elim0⟩

/-- The first path law of a killed Markov chain is the law of `S₁`. -/
example (L : SampledTreeLaw) :
    sampledChainPathLaw L 0 = L.first.map fun z => (fun _ => z, fun i => i.elim0) := rfl

end DomainsTest.Biology.Epidemiology.SampledEpidemicTree
