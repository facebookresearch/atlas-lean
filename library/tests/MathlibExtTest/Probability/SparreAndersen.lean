/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SparreAndersen
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-! # Survival with Cauchy jumps and the boundary case of lattice jumps -/

open MeasureTheory ProbabilityTheory Finset Set Filter Topology
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.SparreAndersen

private noncomputable abbrev μ := cauchyMeasure 0 1
private noncomputable abbrev P := Measure.infinitePi (fun _ : ℕ ↦ μ)
open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)
private abbrev W := randomWalkPartialSum (fun i : ℕ ↦ (Function.eval i : (ℕ → ℝ) → ℝ))

private lemma symmetric : μ.map Neg.neg = μ := by
  ext s hs; unfold μ
  rw [Measure.map_apply measurable_neg hs, cauchyMeasure_of_scale_ne_zero _ one_ne_zero,
    withDensity_apply _ (hs.preimage measurable_neg), withDensity_apply _ hs]
  have hh := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage hs
    (measurable_cauchyPDF 0 1)
  simpa only [cauchyPDF, cauchyPDFReal, sub_zero, neg_sq] using hh

-- The standard Cauchy step has no first or second moment. Its three-step survival mass,
-- first hit on step three and unique maximum on step one have the same universal values.
example : let t := hittingAfter W (Iic 0) 1
    P.real {ω | (3 : WithTop ℕ) < t ω} = 5 / 16 ∧
    P.real {ω | t ω = 3} = 1 / 16 ∧
    P.real {ω | ∀ j ≤ 3, j ≠ 1 → W j ω < W 1 ω} = 3 / 16 := by
  intro t
  have : NullSingletonClass μ := by
    unfold μ; rw [cauchyMeasure_of_scale_ne_zero _ one_ne_zero]; infer_instance
  have hl (n : ℕ) : HasLaw (Function.eval n) μ P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) n).hasLaw
  have hi : iIndepFun (fun i : ℕ ↦ (Function.eval i : (ℕ → ℝ) → ℝ)) P :=
    iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have h := sparre_andersen_survival _ hi μ hl symmetric
  have hmax := (sparre_andersen_unique_maximum _ hi μ hl symmetric).2
    3 1 (by decide)
  have h₁ := h.2.1 3; have h₂ := h.2.2.1 2
  norm_num [Nat.centralBinom, Nat.choose] at h₁ h₂ hmax
  exact ⟨h₁, h₂, hmax⟩

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev coin := bernoulliMeasure true false half
private noncomputable abbrev Q := coin.prod coin
private def step (b : Bool) : ℝ := if b then 1 else - 1

-- With atoms, equality at zero really is a first hit. Two fair signs must both be
-- positive to survive strictly for two steps: the mass is 1/4 rather than 3/8.
example : Q.real {p : Bool × Bool | 0 < step p.1 ∧ 0 < step p.1 + step p.2} = 1 / 4 ∧
    Q.real {p : Bool × Bool | 0 < step p.1 ∧ 0 < step p.1 + step p.2} ≠
      ((2 : ℕ).centralBinom : ℝ) / 4 ^ 2 := by
  have he : {p : Bool × Bool | 0 < step p.1 ∧ 0 < step p.1 + step p.2} = {true} ×ˢ {true} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> norm_num [step]
  have hc : coin.real {true} = 1 / 2 := by
    rw [measureReal_def, bernoulliMeasure_apply_of_mem_of_notMem half
      (measurableSet_singleton _) (by simp) (by simp)]
    norm_num [half, unitInterval.coe_toNNReal]
  rw [he, measureReal_prod_prod, hc]; norm_num [Nat.centralBinom, Nat.choose]

end MathlibExtTest.Probability.SparreAndersen
