/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.BestCandidateSelection
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for selecting the best candidate by repeated trials

* Two candidates, one run each, on five equally likely outcomes: the candidates accept with
  probabilities `4/5` and `1/5`, each estimate misses by more than `ε = 1/5` with probability
  exactly `1/5`, and the procedure that breaks ties towards the worse candidate picks a candidate
  more than `2ε` below the best with probability exactly `2/5 = m η`. The bound of
  `selection_by_trials` is attained.
* The selection step loses exactly `2ε` when the two estimates tie.
* Two candidates whose runs read the same uniform draws, so that each accepts exactly when the other
  rejects: the runs of each candidate are independent, those of different candidates are not, and
  the Hoeffding part of `selection_by_trials` applies.
-/

namespace Cslib.Crypto.FrameworkTests.BestCandidateSelection

open MeasureTheory ProbabilityTheory Finset Real Cslib.Crypto.Framework.BestCandidate

-- The uniform probability measure on `Fin n`.
private noncomputable abbrev unif (n : ℕ) : Measure (Fin n) := Measure.uniformOfFinset univ

private instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (unif n) := by
  refine ⟨?_⟩
  have h : (n : ENNReal) / n = 1 :=
    ENNReal.div_self (by exact_mod_cast NeZero.ne n) (ENNReal.natCast_ne_top n)
  simpa [unif, Measure.uniformOfFinset_apply] using h

private lemma unif_real_coe {n : ℕ} (T : Finset (Fin n)) : (unif n).real ↑T = #T / n := by
  simp [unif, Measure.real, Measure.uniformOfFinset_apply]

/-! ## The bound `m η` is attained -/

-- Candidate `0` rejects only at `0`; candidate `1` accepts only at `1`.
private def acceptA (i : Fin 2) (_ : Fin 1) (ω : Fin 5) : Bool :=
  if i = 0 then decide (ω ≠ 0) else decide (ω = 1)

private noncomputable def pA : Fin 2 → ℝ := fun i => if i = 0 then 4 / 5 else 1 / 5

-- Ties go to candidate `1`.
private def selA (ω : Fin 5) : Fin 2 :=
  if #{j | acceptA 0 j ω} ≤ #{j | acceptA 1 j ω} then 1 else 0

private theorem selA_max : ∀ ω i, #{j | acceptA i j ω} ≤ #{j | acceptA (selA ω) j ω} := by
  decide

private theorem acceptA_prob (i : Fin 2) : (unif 5).real {ω | acceptA i 0 ω} = pA i := by
  fin_cases i
  · change (unif 5).real {ω | acceptA 0 0 ω} = pA 0
    have : {ω | acceptA 0 0 ω} = ↑({1, 2, 3, 4} : Finset (Fin 5)) := by
      ext ω; fin_cases ω <;> simp [acceptA]
    rw [this, unif_real_coe]
    norm_num [pA]
  · change (unif 5).real {ω | acceptA 1 0 ω} = pA 1
    have : {ω | acceptA 1 0 ω} = ↑({1} : Finset (Fin 5)) := by
      ext ω; fin_cases ω <;> simp [acceptA]
    rw [this, unif_real_coe]
    norm_num [pA]

private theorem failA (i : Fin 2) :
    (unif 5).real {ω | 1 / 5 < |(#{j | acceptA i j ω} : ℝ) / (1 : ℕ) - pA i|} = 1 / 5 := by
  fin_cases i
  · change (unif 5).real {ω | 1 / 5 < |(#{j | acceptA 0 j ω} : ℝ) / (1 : ℕ) - pA 0|} = 1 / 5
    have : {ω | 1 / 5 < |(#{j | acceptA 0 j ω} : ℝ) / (1 : ℕ) - pA 0|} =
        ↑({0} : Finset (Fin 5)) := by
      ext ω; fin_cases ω <;> norm_num [acceptA, pA, abs_of_nonneg, abs_of_nonpos]
    rw [this, unif_real_coe]
    norm_num
  · change (unif 5).real {ω | 1 / 5 < |(#{j | acceptA 1 j ω} : ℝ) / (1 : ℕ) - pA 1|} = 1 / 5
    have : {ω | 1 / 5 < |(#{j | acceptA 1 j ω} : ℝ) / (1 : ℕ) - pA 1|} =
        ↑({1} : Finset (Fin 5)) := by
      ext ω; fin_cases ω <;> norm_num [acceptA, pA, abs_of_nonneg, abs_of_nonpos]
    rw [this, unif_real_coe]
    norm_num

private theorem sup'_pA : univ.sup' univ_nonempty pA = 4 / 5 :=
  le_antisymm (sup'_le _ _ fun i _ => by fin_cases i <;> norm_num [pA])
    (le_sup'_of_le _ (mem_univ 0) (by norm_num [pA]))

private theorem badA :
    (unif 5).real {ω | pA (selA ω) < univ.sup' univ_nonempty pA - 2 * (1 / 5)} = 2 / 5 := by
  have : {ω | pA (selA ω) < univ.sup' univ_nonempty pA - 2 * (1 / 5)} =
      ↑({0, 1} : Finset (Fin 5)) := by
    rw [sup'_pA]
    ext ω; fin_cases ω <;> norm_num [selA, acceptA, pA]
  rw [this, unif_real_coe]
  norm_num

-- The first part of the theorem, with `η = 1/5`, gives the bound `2 * (1/5)`, which `badA` attains.
example : (unif 5).real {ω | pA (selA ω) < univ.sup' univ_nonempty pA - 2 * (1 / 5)} ≤
    2 * (1 / 5) := by
  simpa using (selection_by_trials (μ := unif 5) pA (1 / 5) selA_max).1 (1 / 5)
    fun i => (failA i).le

example : (unif 5).real {ω | pA (selA ω) < univ.sup' univ_nonempty pA - 2 * (1 / 5)} =
    (2 : ℕ) * (1 / 5) := by
  rw [badA]
  norm_num

/-! ## The selection step loses exactly `2ε` on a tie -/

-- Both estimates are `3/4`, within `ε = 1/4` of the values `1` and `1/2`; candidate `1` is a
-- largest estimate, and its value is exactly the best value minus `2ε`.
example : univ.sup' univ_nonempty (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 1 / 2) -
    2 * (1 / 4) = (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 1 / 2) 1 := by
  have : univ.sup' univ_nonempty (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 1 / 2) = 1 :=
    le_antisymm (sup'_le _ _ fun i _ => by fin_cases i <;> norm_num)
      (le_sup'_of_le _ (mem_univ 0) (by norm_num))
  rw [this]
  norm_num

example : univ.sup' univ_nonempty (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 1 / 2) -
    2 * (1 / 4) ≤ (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 1 / 2) 1 :=
  sup'_sub_two_mul_le_of_abs_sub_le (q := fun _ => 3 / 4)
    (fun k => by fin_cases k <;> norm_num [abs_of_nonneg, abs_of_nonpos]) fun _ => le_rfl

/-! ## Dependent candidates -/

section Dependent

variable {t : ℕ}

-- Each run `j` reads the uniform draw `ω j ∈ Fin 4`: candidate `0` accepts unless it is `0`, and
-- candidate `1` accepts exactly when it is `0`.
private def acceptB (i : Fin 2) (j : Fin t) (ω : Fin t → Fin 4) : Bool :=
  if i = 0 then decide (ω j ≠ 0) else decide (ω j = 0)

private noncomputable def pB : Fin 2 → ℝ := fun i => if i = 0 then 3 / 4 else 1 / 4

private noncomputable abbrev μB (t : ℕ) : Measure (Fin t → Fin 4) := Measure.pi fun _ => unif 4

-- The candidates are not independent: each run of candidate `1` is the negation of the same run of
-- candidate `0`.
example (j : Fin t) (ω : Fin t → Fin 4) : acceptB 1 j ω = !acceptB 0 j ω := by
  simp [acceptB]

private theorem acceptB_measurable (i : Fin 2) (j : Fin t) : Measurable (acceptB i j) :=
  (measurable_of_countable (fun x : Fin 4 => if i = 0 then decide (x ≠ 0) else decide (x = 0))).comp
    (measurable_pi_apply j)

private theorem acceptB_indep (i : Fin 2) : iIndepFun (acceptB (t := t) i) (μB t) :=
  iIndepFun_pi (X := fun _ x => if i = 0 then decide (x ≠ 0) else decide (x = 0))
    fun _ => (measurable_of_countable _).aemeasurable

private theorem acceptB_prob (i : Fin 2) (j : Fin t) :
    (μB t).real {ω | acceptB i j ω} = pB i := by
  have hpre : {ω : Fin t → Fin 4 | acceptB i j ω} =
      (fun ω => ω j) ⁻¹' {x | if i = 0 then decide (x ≠ 0) else decide (x = 0)} := rfl
  rw [hpre, (measurePreserving_eval (fun _ : Fin t => unif 4) j).measureReal_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  fin_cases i
  · change (unif 4).real {x : Fin 4 | if (0 : Fin 2) = 0 then decide (x ≠ 0) else decide (x = 0)} =
      pB 0
    have : {x : Fin 4 | if (0 : Fin 2) = 0 then decide (x ≠ 0) else decide (x = 0)} =
        ↑({1, 2, 3} : Finset (Fin 4)) := by
      ext x; fin_cases x <;> simp
    rw [this, unif_real_coe]
    norm_num [pB]
  · change (unif 4).real {x : Fin 4 | if (1 : Fin 2) = 0 then decide (x ≠ 0) else decide (x = 0)} =
      pB 1
    have : {x : Fin 4 | if (1 : Fin 2) = 0 then decide (x ≠ 0) else decide (x = 0)} =
        ↑({0} : Finset (Fin 4)) := by
      ext x; fin_cases x <;> simp
    rw [this, unif_real_coe]
    norm_num [pB]

-- Any selection rule that returns a candidate with the most accepting runs.
private noncomputable def selB (ω : Fin t → Fin 4) : Fin 2 :=
  (exists_max_image univ (fun i => #{j | acceptB i j ω}) univ_nonempty).choose

private theorem selB_max (ω : Fin t → Fin 4) (i : Fin 2) :
    #{j | acceptB i j ω} ≤ #{j | acceptB (selB ω) j ω} :=
  (exists_max_image univ (fun i => #{j | acceptB i j ω}) univ_nonempty).choose_spec.2 i
    (mem_univ i)

-- The Hoeffding part applies although the two candidates' runs are dependent: each estimate misses
-- by more than `ε` with probability at most `2 exp (-2 t ε²)`, and the selected candidate is more
-- than `2ε` below the best with probability at most `2 * (2 exp (-2 t ε²))`.
example {ε : ℝ} (hε : 0 ≤ ε) :
    (μB t).real {ω | pB (selB ω) < univ.sup' univ_nonempty pB - 2 * ε} ≤
      2 * (2 * exp (-2 * t * ε ^ 2)) := by
  simpa using ((selection_by_trials (μ := μB t) pB ε selB_max).2 hε
    acceptB_measurable acceptB_indep acceptB_prob).2

-- With `ε = 1/5`, the best value minus `2ε` is `7/20 > 1/4`, so the event is that the procedure
-- returns candidate `1`.
example (ω : Fin t → Fin 4) :
    pB (selB ω) < univ.sup' univ_nonempty pB - 2 * (1 / 5) ↔ selB ω = 1 := by
  have hsup : univ.sup' univ_nonempty pB = 3 / 4 :=
    le_antisymm (sup'_le _ _ fun i _ => by fin_cases i <;> norm_num [pB])
      (le_sup'_of_le _ (mem_univ 0) (by norm_num [pB]))
  rw [hsup]
  generalize selB ω = i
  fin_cases i <;> norm_num [pB]

end Dependent

end Cslib.Crypto.FrameworkTests.BestCandidateSelection
