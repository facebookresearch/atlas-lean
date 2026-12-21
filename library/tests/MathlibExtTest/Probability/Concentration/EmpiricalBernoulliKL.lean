/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.EmpiricalBernoulliKL
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! # Empirical Bernoulli divergence on an independent product space -/

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped ENNReal

namespace MathlibExtTest.Probability.EmpiricalBernoulliKL

private noncomputable abbrev sample (n : ℕ) (p : unitInterval) :=
  Measure.pi (fun _ : Fin n ↦ bernoulliMeasure true false p)

private lemma law (n : ℕ) (p : unitInterval) (i : Fin n) :
    HasLaw (fun v : Fin n → Bool ↦ v i) (bernoulliMeasure true false p) (sample n p) :=
  (measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure true false p) i).hasLaw

private lemma indep (n : ℕ) (p : unitInterval) :
    iIndepFun (fun i (v : Fin n → Bool) ↦ v i) (sample n p) :=
  iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

example : (empiricalBernoulliMean (by decide : 0 < 3) ![true, false, true] : ℝ) = 2 / 3 := by
  norm_num [empiricalBernoulliMean, Fin.sum_univ_succ]

-- For two trials, the three count contributions are 1, 1/2, 1 even for a biased coin.
example {p : unitInterval} (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    (∫⁻ v, EReal.exp (2 * binaryRelativeEntropy (empiricalBernoulliMean (by decide : 0 < 2) v) p)
      ∂sample 2 p) = ENNReal.ofReal (5 / 2) := by
  have h := (bernoulli_empirical_kl_exp_moment (by decide : 0 < 2) (indep 2 p) (law 2 p)).2.1 h0 h1
  have hset : Finset.Iic 2 = ({0, 1, 2} : Finset ℕ) := by decide
  rw [hset] at h
  convert h using 1
  norm_num [Nat.choose]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num)
    (by positivity), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

-- With a deterministic success probability the moment is one on its actual sample law,
-- although an impossible observation has infinite divergence.
example : (∫⁻ v, EReal.exp (3 * binaryRelativeEntropy
    (empiricalBernoulliMean (by decide : 0 < 3) v) 0) ∂sample 3 0) = 1 ∧
    (∫⁻ v, EReal.exp (3 * binaryRelativeEntropy
    (empiricalBernoulliMean (by decide : 0 < 3) v) 1) ∂sample 3 1) = 1 ∧
    binaryRelativeEntropy (empiricalBernoulliMean (by decide : 0 < 3) (fun _ ↦ true)) 0 = ⊤ := by
  have hzero := bernoulli_empirical_kl_exp_moment (by decide : 0 < 3) (indep 3 0) (law 3 0)
  have hone := bernoulli_empirical_kl_exp_moment (by decide : 0 < 3) (indep 3 1) (law 3 1)
  refine ⟨hzero.2.2 (.inl rfl), hone.2.2 (.inr rfl), ?_⟩
  have hone : empiricalBernoulliMean (by decide : 0 < 3) (fun _ ↦ true) = 1 := by
    apply Subtype.ext; norm_num [empiricalBernoulliMean]
  simp [hone, binaryRelativeEntropy, binaryRelativeEntropyTerm]

end MathlibExtTest.Probability.EmpiricalBernoulliKL
