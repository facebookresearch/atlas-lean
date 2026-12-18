/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GijswijtSequenceComplete

/-!
# Tests for `MathlibExt.Combinatorics.Enumerative.GijswijtSequenceComplete`

Positive tests exercising all 11 promoted theorems on concrete nonzero parameters, plus genuine
negative boundary tests where dropping a hypothesis makes the conclusion fail.
-/

namespace MetaMathlibExt.GijswijtSequenceCompleteTest

-- 1. `gijswijtGlueConcat_suffix_block` (Lemma 4)
example : 1 :: gijswijtGlueConcat 1 2 <:+ gijswijtBlock 1 2 ∧
    ∀ X Y : List ℕ, gijswijtBlock 1 2 = X ++ gijswijtGlueConcat 1 2 ++ Y → Y = [] :=
  gijswijtGlueConcat_suffix_block (by omega) (by omega)

-- 2. `gijswijtGlueConcat_iff_prefix` (Lemma 5)
example : ∃ t, 1 ≤ t ∧ [2] = gijswijtGlueConcat 1 t := by
  have hpre : [2] = gijswijtPrefix 2 [2].length := by decide
  have hcurl : curlingNumber [2] ≤ 1 := by decide
  exact (gijswijtGlueConcat_iff_prefix (m := 1) (by omega) [2]).mp ⟨hpre, hcurl⟩

-- 3. `gijswijtBlock_runs` (Lemma 6)
example (j r : ℕ) (hr : 0 < r)
    (hrun : ∀ i, j ≤ i → i < j + r → (gijswijtBlock 2 3)[i]? = some 2)
    (hleft : j = 0 ∨ (gijswijtBlock 2 3)[j - 1]? ≠ some 2)
    (hright : (gijswijtBlock 2 3)[j + r]? ≠ some 2) :
    r = 3 ∧ (gijswijtBlock 2 3)[j + r]? = some 3 :=
  gijswijtBlock_runs (m := 2) (t := 3) (by omega) (by omega) j r hr hrun hleft hright

-- 4. `gijswijtFirstOccurrence_eq_blockLength` (Lemma 7)
example : ∃ t, 1 ≤ t ∧ gijswijtTerm 1 (gijswijtBlockLength 1 t) = 3 ∧
    gijswijtBlockLength 1 t = gijswijtFirstOccurrence 1 3 :=
  gijswijtFirstOccurrence_eq_blockLength (m := 1) (n := 3) (by omega) (by omega)

-- 5. `gijswijtGlueConcat_blockIndex` (Lemma 9)
example : gijswijtGlueConcat 1 (gijswijtBlockIndex 1 3) =
    gijswijtBlock 2 (gijswijtBlockIndex 2 3) :=
  gijswijtGlueConcat_blockIndex (m := 1) (n := 3) (by omega) (by omega)

-- 6. `gijswijtGlueConcat_blockWord` (Lemma 16)
example : ∃ t, 1 ≤ t ∧ gijswijtGlueConcat 1 t <+: gijswijtBlock 2 3 ∧
    (gijswijtGlueConcat 1 t).length < (gijswijtBlock 2 3).length ∧
    gijswijtBlockWord 2 3 (fun _ => 1) = gijswijtGlueConcat 1 t :=
  (gijswijtGlueConcat_blockWord (m := 1) (u := 3) (by omega) (by omega)).2
    (fun _ => 1) (fun _ _ _ => le_rfl) (by decide)

-- 7. `gijswijtBlockLength_estimates` (Lemma 17, including strictness at `u = m + 3`)
example :
    (gijswijtGlueConcat 1 (1 * 2 ^ 2)).length ≤ gijswijtBlockLength 2 4 ∧
      gijswijtBlockLength 2 4 < (gijswijtGlueConcat 1 (2 ^ 3 + 1)).length := by
  obtain ⟨h1, _, h3⟩ := gijswijtBlockLength_estimates (m := 1) (u := 4) (by omega) (by omega)
  exact ⟨h1, h3 rfl⟩

-- 8. `gijswijtGlueConcat_length_estimates` (Proposition 18)
example :
    gijswijtBlockLength 2 (Nat.clog 2 3) ≤ (gijswijtGlueConcat 1 3).length ∧
      (gijswijtGlueConcat 1 3).length ≤ gijswijtBlockLength 2 (Nat.clog 2 3 + 2) :=
  gijswijtGlueConcat_length_estimates (m := 1) (t := 3) (by omega) (by omega)

-- 9. `gijswijtBlockIndex_estimates` (Proposition 19, including strictness at `n = m + 3`)
example :
    1 * 2 ^ (gijswijtBlockIndex 2 4 - 2) ≤ gijswijtBlockIndex 1 4 ∧
      gijswijtBlockIndex 1 4 < 2 ^ (gijswijtBlockIndex 2 4 - 1) + 1 := by
  obtain ⟨h1, _, h3⟩ := gijswijtBlockIndex_estimates (m := 1) (n := 4) (by omega) (by omega)
  exact ⟨h1, h3 rfl⟩

-- 10. `gijswijtBlockLength_div_lt` (Lemma 20)
private noncomputable def testM : ℕ → ℝ
  | 0 => 4
  | k + 1 => if 7 ≤ k then testM k * (1 + 9 * ((k : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ k) else 4

example : (gijswijtBlockLength 1 7 : ℝ) / ((1 : ℝ) + 1) ^ 6 < testM 7 := by
  have h := gijswijtBlockLength_div_lt testM (by simp [testM]) (fun k hk => by simp [testM, hk])
    (m := 1) (u := 7) (by omega) (by omega)
  simpa using h

-- 11. `gijswijtFirstOccurrence_tower` (Theorem 1)
example : ∃ α : ℝ, α ∈ Set.Ioo (2 : ℝ) (3 : ℝ) ∧
    (gijswijtFirstOccurrence 1 4 : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ α) := by
  obtain ⟨α, hα, heq⟩ := gijswijtFirstOccurrence_tower (n := 4) (by omega)
  refine ⟨α, ?_, ?_⟩
  · simp only [Set.mem_Ioo] at hα ⊢
    norm_num at hα
    exact hα
  · simpa using heq

-- Negative boundary test 1: `gijswijtGlueConcat_suffix_block` fails at `t = 1` (not `2 ≤ t`).
-- All other hypotheses (`1 ≤ m`) hold, yet `B_1^{(1)} = [] ++ T_1^{(1)} ++ [1]`
-- with `Y = [1] ≠ []`.
example : ¬ (∀ X Y : List ℕ,
    gijswijtBlock 1 1 = X ++ gijswijtGlueConcat 1 1 ++ Y → Y = []) := by
  intro h
  have hnil : [1] = [] := h [] [1] (by simp [gijswijtBlock_one, gijswijtGlueConcat_one])
  simp at hnil

-- Negative boundary test 2: `gijswijtBlock_runs` fails at `t = 1` (violating `2 ≤ t`).
-- For `m = 1, t = 1`, `B_1^{(1)} = [1]` has maximal run of `1`s of length `r = 1 ≠ 2`
-- and no following term `2`.
example : ∃ j r, 0 < r ∧
    (∀ i, j ≤ i → i < j + r → (gijswijtBlock 1 1)[i]? = some 1) ∧
    (j = 0 ∨ (gijswijtBlock 1 1)[j - 1]? ≠ some 1) ∧
    (gijswijtBlock 1 1)[j + r]? ≠ some 1 ∧
    ¬ (r = 2 ∧ (gijswijtBlock 1 1)[j + r]? = some 2) := by
  refine ⟨0, 1, by omega, ?_, Or.inl rfl, ?_, ?_⟩
  · intro i hi1 hi2
    have hi0 : i = 0 := by omega
    subst hi0
    simp [gijswijtBlock_one]
  · simp [gijswijtBlock_one]
  · intro ⟨hr, _⟩
    omega

end MetaMathlibExt.GijswijtSequenceCompleteTest
