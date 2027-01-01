/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.PisaFrequencyCriteria

/-!
# Testing the seven criteria on a periodic fixed point

Both letters substitute to `aaab`. For the Pisa parameters $(1,6)$ the root is three,
so the frequency criteria have a negative denominator and still give the right limits.
For $(2,8)$ the root is four, which is not the incidence eigenvector ratio for this word.
-/

namespace MathlibExtTest.PisaFrequencyCriteria

open MetaMathlibExt Filter Topology

private def sub (_ : Bool) := [true, true, true, false]
private def word (n : ℕ) := decide (n % 4 < 3)

private lemma block_len (l : List Bool) : (l.flatMap sub).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [List.flatMap_cons, sub, ih, Nat.mul_add, Nat.add_comm]; omega

private lemma block_get (l : List Bool) (i : ℕ) (hi : i < (l.flatMap sub).length) :
    (l.flatMap sub).getD i false = word i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rcases i with _ | ⟨_ | ⟨_ | ⟨_ | i⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · change (t.flatMap sub).getD i false = word (i + 4)
      have h := ih i (by simpa [List.flatMap_cons, sub] using hi)
      simpa [word] using h

private lemma fixed : IsSubstitutionImage sub word word := by
  constructor
  · intro n; exact ⟨n, by rw [block_len, List.length_ofFn]; omega⟩
  · intro m i hi; exact (block_get _ i hi).symm

private lemma primitive : ∃ p, ∀ i j, 0 <
    ((!![(sub true).count true, (sub false).count true; (sub true).count false,
      (sub false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j := by
  refine ⟨1, ?_⟩
  intro i j; fin_cases i <;> fin_cases j <;> decide

private lemma limits :
    Tendsto (fun n : ℕ => (letterCount word true n : ℝ) / n) atTop (𝓝 (3 / 4)) ∧
      Tendsto (fun n : ℕ => (relativePosition word n : ℝ) / n) atTop (𝓝 (8 / 3)) := by
  have h := pisa_frequency_tfae 1 6 (by decide) (by decide) (by decide) sub primitive fixed
  have hs : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num [hs] at h
  have h1 := h.out 7 1
  have h5 := h.out 7 5
  apply And.intro (h1.mp _) (h5.mp _) <;> refine ⟨4, ?_⟩ <;>
    ext i <;> fin_cases i <;> norm_num [sub, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

example : ¬ Tendsto (fun n : ℕ => (letterPosition word false n : ℝ) / n) atTop (𝓝 5) := by
  intro hbad
  have h := pisa_frequency_tfae 2 8 (by decide) (by decide) (by decide) sub primitive fixed
  have hs : Real.sqrt 36 = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num [hs] at h
  have h4 := (h.out 4 1).mp hbad
  have hfalse := tendsto_nhds_unique limits.1 h4
  norm_num at hfalse

-- At the excluded parameter pair the eigenvector condition still holds on this same
-- word, but the first purported frequency would be 0/0, not its actual value 3/4.
example : let τ : ℝ := (2 + Real.sqrt (2 ^ 2 + 4 * 3)) / 2
    ((!![(sub true).count true, (sub false).count true; (sub true).count false,
      (sub false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec
        ![τ, 1] = (4 : ℝ) • ![τ, 1] := by
  intro τ
  have hs : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  ext i; fin_cases i <;> norm_num [τ, hs, sub, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

example : ¬ Tendsto (fun n : ℕ => (letterCount word true n : ℝ) / n) atTop
    (𝓝 ((3 - 3 : ℝ) / (2 + 1 - 3))) := by
  intro h; norm_num at h
  have eq := tendsto_nhds_unique limits.1 h
  norm_num at eq

end MathlibExtTest.PisaFrequencyCriteria
