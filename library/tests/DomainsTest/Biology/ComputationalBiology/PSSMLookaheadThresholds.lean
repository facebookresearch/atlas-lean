/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.PSSMLookaheadThresholds

/-!
# Tests for word-level lookahead certificates

The two columns assign scores `(-3, 2)` and `(-2, 1)` to `(false, true)` respectively.
The four word scores are `-5`, `-2`, `0` and `3`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.ComputationalBiology.PSSMLookaheadThresholds

open Finset Cslib.Bioinformatics.Motifs.PWM Cslib.Bioinformatics.Motifs.PWM.Lookahead
  Domains.Biology.ComputationalBiology.PSSMLookaheadThresholds

private noncomputable def M : Fin 2 → Bool → ℝ :=
  ![fun b => if b then 2 else -3, fun b => if b then 1 else -2]

private lemma threshold_zero (t : ℝ) : intermediateThreshold M t 0 = t - 1 := by
  rw [intermediateThreshold, show GoodWord.remaining (0 : Fin 2).succ = {1} by decide]
  norm_num [GoodWord.best, show (univ : Finset Bool) = {false, true} by decide, sup'_insert, M]

private lemma threshold_one (t : ℝ) : intermediateThreshold M t 1 = t := by
  rw [intermediateThreshold, show GoodWord.remaining (1 : Fin 2).succ = ∅ by decide]
  simp [GoodWord.best]

private lemma prefix_zero (w : Fin 2 → Bool) : prefixScore M w 0 = M 0 (w 0) := by
  rw [prefixScore, show (univ.filter fun i : Fin 2 => i ≤ 0) = {0} by decide, sum_singleton]

private lemma prefix_one (w : Fin 2 → Bool) : prefixScore M w 1 = score M w := by
  rw [prefixScore, show (univ.filter fun i : Fin 2 => i ≤ 1) = univ by decide, score]

-- The first column ties its intermediate threshold; the second is the first actual failure.
example : passDepth M 3 ![true, false] = 1 := by
  apply (first_failure_iff M 3 ![true, false] 1).2
  constructor
  · rw [threshold_one, prefix_one]
    norm_num [score, Fin.sum_univ_two, M]
  · intro e he
    have heq : e = 0 := Fin.ext (by change e.val < 1 at he; omega)
    rw [heq, threshold_zero, prefix_zero]
    norm_num [M]

-- At threshold zero the very same word ties the cutoff and passes every column.
example : ∀ d, intermediateThreshold M 0 d ≤ prefixScore M ![true, false] d := by
  apply ((lookahead_iff M 0 ![true, false]).2 ?_).2
  norm_num [score, M, Fin.sum_univ_two]

-- Distinct completions of the prefix `false` both miss zero.
example : score M ![false, false] < 0 ∧ score M ![false, true] < 0 := by
  apply shared_prefix_rejects M 0 _ _ 0
  · intro i hi
    have hi0 : i = 0 := le_antisymm hi (Fin.zero_le _)
    subst i
    rfl
  · rw [prefix_zero, threshold_zero]
    norm_num [M]

-- No depth is inspected at width zero. A positive threshold rejects; equality accepts.
example (E : Fin 0 → Bool → ℝ) (w : Fin 0 → Bool) :
    score E w < 1 ∧ (0 : ℝ) ≤ score E w ∧ ¬ ∃ d : Fin 0, passDepth E 1 w = d.val := by
  refine ⟨(rejects_iff E 1 w).1 (Or.inl ⟨rfl, zero_lt_one⟩),
    (lookahead_iff E 0 w).1 ⟨fun _ => le_rfl, fun d => d.elim0⟩, ?_⟩
  rintro ⟨d, -⟩
  exact d.elim0

private lemma collapse_surjective : Function.Surjective (fun _ : Bool => ()) := by
  rintro ⟨⟩
  exact ⟨true, rfl⟩

-- The one-letter compressed alphabet accepts a word scoring -5: its image also has a
-- lift scoring 3. Thus the guarantee is containment, not equality on the original words.
example : score M ![false, false] < 3 ∧
    3 ≤ score (reducedPSSM M (fun _ => ()) collapse_surjective) (fun _ => ()) := by
  constructor
  · norm_num [score, M, Fin.sum_univ_two]
  · change (fun _ : Fin 2 => ()) ∈ {v | 3 ≤ score (reducedPSSM M _ collapse_surjective) v}
    rw [reduced_matches_eq_image]
    exact ⟨![true, true], by norm_num [score, M, Fin.sum_univ_two], rfl⟩

-- A swap preserves score zero and mass 3/16 for the mixed word under a biased background.
example : let π := Equiv.swap (0 : Fin 2) 1
    let q : Bool → ℝ := fun b => if b then 3 / 4 else 1 / 4
    score (M ∘ π) (![true, false] ∘ π) = 0 ∧ bgLik q (![true, false] ∘ π) = 3 / 16 := by
  intro π q
  obtain ⟨hs, hw⟩ := permute_score_weight M q π ![true, false]
  rw [hs, hw]
  norm_num [score, bgLik, Fin.sum_univ_two, Fin.prod_univ_two, M, q]

end DomainsTest.Biology.ComputationalBiology.PSSMLookaheadThresholds
