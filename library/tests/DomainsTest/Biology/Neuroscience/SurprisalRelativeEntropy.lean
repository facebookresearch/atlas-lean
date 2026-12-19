/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.SurprisalRelativeEntropy
import Mathlib.Tactic.NormNum

/-!
# Tests for surprisal as relative entropy

The examples apply the prefix-update identity to four equally likely complete structures.
Two structures have the same string, a third supports the prior prefix but is excluded by
the next word, and the fourth does not support the prior prefix. The next-word probability
is `2 / 3`. Both the relative entropy and the word surprisal are tested in bases two and four.

Source: Roger Levy, "Expectation-based syntactic comprehension", Cognition 106(3) (2008),
1126–1177, Section 2.1, pp. 1130–1131, Equations (3)–(4),
https://doi.org/10.1016/j.cognition.2007.05.006.
-/

@[expose] public section

namespace DomainsTest.Biology.Neuroscience.SurprisalRelativeEntropy

open WantedExt.Biology.SurprisalRelativeEntropyWanted
open WantedExt.Biology.WordSurprisalWanted
open scoped ENNReal

private noncomputable def prior : PMF (Fin 4) :=
  PMF.ofFintype (fun _ => (4 : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private def words (t : Fin 4) : List Bool :=
  if t.val < 2 then [false, true] else if t.val = 2 then [false, false] else [true]

private theorem prefix_masses :
    prefixProbability (prior.map words) [false] = 3 / 4 ∧
      prefixProbability (prior.map words) [false, true] = 1 / 2 := by
  constructor <;> norm_num [prefixProbability, PMF.toOuterMeasure_map_apply, prior,
    PMF.toOuterMeasure_ofFintype_apply, tsum_fintype, Fin.sum_univ_succ, words]
  · rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_ofNat 3,
      ← ENNReal.coe_inv (by norm_num : (4 : NNReal) ≠ 0),
      ← ENNReal.coe_div (by norm_num : (4 : NNReal) ≠ 0),
      ← ENNReal.coe_add, ← ENNReal.coe_add]
    norm_num
  · rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_ofNat 2,
      ← ENNReal.coe_inv (by norm_num : (4 : NNReal) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (2 : NNReal) ≠ 0), ← ENNReal.coe_add]
    norm_num

example : words 0 = words 1 ∧ (0 : Fin 4) ≠ 1 := by decide

example :
    InformationTheory.klDiv (structurePrefixLaw prior words [false, true])
        (structurePrefixLaw prior words [false]) / ENNReal.ofReal (Real.log 2) =
      ENNReal.ofReal (-Real.logb 2 (2 / 3)) ∧
    wordSurprisal (prior.map words) 2 [false] (some true) =
      ENNReal.ofReal (-Real.logb 2 (2 / 3)) := by
  have h := surprisalRelativeEntropy_spec prior words 2 (by norm_num) [false] true
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append,
      prefix_masses.2] using (by norm_num : (0 : ℝ≥0∞) < 1 / 2))
  have hr : (prefixProbability (prior.map words) ([false] ++ [true]) /
      prefixProbability (prior.map words) [false]).toReal = 2 / 3 := by
    norm_num [prefix_masses.1, prefix_masses.2]
  rw [hr] at h
  exact ⟨h.1.trans h.2, h.2⟩

example :
    InformationTheory.klDiv (structurePrefixLaw prior words [false, true])
        (structurePrefixLaw prior words [false]) / ENNReal.ofReal (Real.log 4) =
      ENNReal.ofReal (-Real.logb 4 (2 / 3)) ∧
    wordSurprisal (prior.map words) 4 [false] (some true) =
      ENNReal.ofReal (-Real.logb 4 (2 / 3)) := by
  have h := surprisalRelativeEntropy_spec prior words 4 (by norm_num) [false] true
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append,
      prefix_masses.2] using (by norm_num : (0 : ℝ≥0∞) < 1 / 2))
  have hr : (prefixProbability (prior.map words) ([false] ++ [true]) /
      prefixProbability (prior.map words) [false]).toReal = 2 / 3 := by
    norm_num [prefix_masses.1, prefix_masses.2]
  rw [hr] at h
  exact ⟨h.1.trans h.2, h.2⟩

end DomainsTest.Biology.Neuroscience.SurprisalRelativeEntropy
