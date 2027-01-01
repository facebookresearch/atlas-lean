/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OrnsteinUhlenbeckEulerMaruyama
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for Euler paths with prescribed innovations -/

namespace MathlibExtTest.Probability.OrnsteinUhlenbeckEulerMaruyama

open MeasureTheory ProbabilityTheory
open scoped NNReal

-- A genuine innovation sequence, including the variance-zero case.
private noncomputable abbrev noiseLaw (v : ℝ≥0) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 v)

private abbrev innovation (k : ℕ) (ω : ℕ → ℝ) : ℝ := ω k

private lemma innovation_law (v : ℝ≥0) (k : ℕ) :
    HasLaw (innovation k) (gaussianReal 0 v) (noiseLaw v) :=
  ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩

private lemma independent (v : ℝ≥0) : iIndepFun innovation (noiseLaw v) :=
  iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)

-- σ = 2 and h = 1/2: each given innovation has variance 2 and must not be scaled again.
example : let v := Real.toNNReal ((2 : ℝ) ^ 2 * (1 / 2))
    let X := (ouEulerMaruyama (noiseLaw v) 1 3 2 (1 / 2) 7 (by norm_num) (by norm_num)
      innovation (innovation_law v) (independent v)).val
    let ω : ℕ → ℝ := fun k ↦ if k = 0 then 5 else -1
    X 1 ω = 10 ∧ X 2 ω = 11 / 2 := by
  dsimp only
  let v := Real.toNNReal ((2 : ℝ) ^ 2 * (1 / 2))
  let result := ouEulerMaruyama (noiseLaw v) 1 3 2 (1 / 2) 7 (by norm_num) (by norm_num)
    innovation (innovation_law v) (independent v)
  let ω : ℕ → ℝ := fun k ↦ if k = 0 then 5 else -1
  change result.val 1 ω = 10 ∧ result.val 2 ω = 11 / 2
  obtain ⟨start, step⟩ := result.property
  have first : result.val 1 ω = 10 := by
    rw [step 0 ω, start]
    norm_num [innovation, ω]
  refine ⟨first, ?_⟩
  rw [step 1 ω, first]
  norm_num [innovation, ω]

-- At θh = 2 the drift step reflects about μ before adding ε. On the zero-innovation path
-- it alternates, even though each innovation has the allowed degenerate Gaussian law.
example (n : ℕ) :
    let v := Real.toNNReal ((0 : ℝ) ^ 2 * 1)
    let X := (ouEulerMaruyama (noiseLaw v) 2 2 0 1 5 (by norm_num) (by norm_num)
      innovation (innovation_law v) (independent v)).val
    X n (fun _ ↦ 0) = 2 + 3 * (-1 : ℝ) ^ n := by
  let v := Real.toNNReal ((0 : ℝ) ^ 2 * 1)
  let result := ouEulerMaruyama (noiseLaw v) 2 2 0 1 5 (by norm_num) (by norm_num)
    innovation (innovation_law v) (independent v)
  change result.val n (fun _ ↦ 0) = _
  induction n with
  | zero => rw [result.property.1]; norm_num
  | succ n ih => rw [result.property.2, ih, pow_succ]; dsimp [innovation]; ring

end MathlibExtTest.Probability.OrnsteinUhlenbeckEulerMaruyama
