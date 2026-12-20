/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SecretaryLPCharacterization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.Distributions.Uniform

/-!
# Tests for `MathlibExt.Probability.SecretaryLPCharacterization`

The uniform law on arrival orders satisfies the hypothesis of
`classical_secretary_lp_characterization` for every `n`. With three candidates the linear program
has value `1 / 2`, so the optimal win probability is `1 / 2` for every seed law, and the values
for large `n` lie between `1 / 3` and `2 / 5`.
-/

namespace MathlibExtTest.Probability.SecretaryLPCharacterization

open MeasureTheory Filter
open scoped ENNReal
open MathlibExt.Probability.SecretaryLP MathlibExt.Probability.SecretaryWithAdvice

-- The rank σ-algebra is pulled back from the finite space of maps `Fin n → Fin n`, so its
-- singletons are measurable.
instance instMeasurableSingletonClassPerm (n : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin n)) :=
  ⟨fun σ => ⟨{⇑σ}, measurableSet_singleton _, by ext τ; simp [DFunLike.coe_fn_eq]⟩⟩

/-- The uniform law on the arrival orders of `n` candidates, with unit signals. -/
noncomputable def uniformArrival (n : ℕ) : Measure (Arrival n Unit) :=
  Measure.uniformOfFinset Finset.univ

instance instIsProbabilityMeasureUniformArrival (n : ℕ) :
    IsProbabilityMeasure (uniformArrival n) :=
  ⟨by
    rw [uniformArrival, Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by simp) (by simp)⟩

/-- Every arrival order has probability `1 / n!` under `uniformArrival n`: the hypothesis of
the characterization holds. -/
theorem uniformArrival_fst (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    uniformArrival n {x | x.1 = σ} =
      1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) := by
  have hset : {x : Arrival n Unit | x.1 = σ} = {(σ, fun _ => ())} := by
    ext x
    simp [Prod.ext_iff]
  rw [hset, uniformArrival, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_prod]
  simp [one_div]

/-- With three candidates the linear program has value `1 / 2`: the point `(0, 1/2, 1/6)` is
feasible with objective `1 / 2`, and adding `1 / 6` of the second constraint to `1 / 3` of the
third bounds every feasible objective by `1 / 2`. -/
theorem secretaryLPValue_three : secretaryLPValue 3 = 1 / 2 := by
  refine IsGreatest.csSup_eq ⟨⟨![0, 1 / 2, 1 / 6], ⟨fun i => ?_, fun i => ?_⟩, ?_⟩, ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num [secretaryLPBound, Finset.sum_filter, Fin.sum_univ_three]
  · norm_num [secretaryLPObjective, Fin.sum_univ_three]
  · rintro v ⟨x, ⟨h0, hb⟩, rfl⟩
    have h1 := hb 1
    have h2 := hb 2
    have hx0 := h0 0
    norm_num [secretaryLPBound, Finset.sum_filter, Fin.sum_univ_three] at h1 h2
    norm_num [secretaryLPObjective, Fin.sum_univ_three]
    linarith

/-- Three candidates in uniformly random order: whatever the law of the seed, the optimal win
probability is `1 / 2`, and some threshold rule attains it. -/
example {R : Type*} [MeasurableSpace R] (ν : Measure R) [IsProbabilityMeasure ν] :
    (secretaryWithAdvice (by norm_num : 0 < 3) (uniformArrival 3) ν).val = 1 / 2 ∧
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ 4 ∧
        winProbability (uniformArrival 3) ν (thresholdPolicy (n := 3) (R := R) t) = 1 / 2 := by
  obtain ⟨hval, -, ⟨t, ht1, ht4, -, hwin⟩, -⟩ :=
    classical_secretary_lp_characterization 3 (by norm_num) (uniformArrival 3) ν
      (uniformArrival_fst 3)
  have hhalf : (secretaryWithAdvice (by norm_num : 0 < 3) (uniformArrival 3) ν).val = 1 / 2 := by
    rw [hval, secretaryLPValue_three, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  exact ⟨hhalf, t, ht1, ht4, hwin.trans hhalf⟩

/-- The values of the linear program for many candidates lie strictly between `1 / 3` and
`2 / 5`, since they tend to `1 / e` and `5 / 2 < e < 3`. -/
example : ∀ᶠ k in atTop, 1 / 3 < secretaryLPValue (k + 1) ∧ secretaryLPValue (k + 1) < 2 / 5 := by
  have hlim := (classical_secretary_lp_characterization 1 (by norm_num) (uniformArrival 1)
    (Measure.dirac ()) (uniformArrival_fst 1)).2.2.2
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hpos := Real.exp_pos 1
  have hlow : 1 / 3 < 1 / Real.exp 1 := by
    rw [div_lt_div_iff₀ (by norm_num) hpos]
    linarith
  have hupp : 1 / Real.exp 1 < 2 / 5 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    linarith
  exact (hlim.eventually (lt_mem_nhds hlow)).and (hlim.eventually (gt_mem_nhds hupp))

end MathlibExtTest.Probability.SecretaryLPCharacterization
