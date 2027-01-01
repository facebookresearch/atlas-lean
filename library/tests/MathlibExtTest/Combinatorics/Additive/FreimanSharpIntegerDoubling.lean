/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.FreimanSharpIntegerDoubling
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # The endpoint and the first excluded value of the integer doubling theorem -/

namespace MathlibExtTest.SharpIntegerDoubling
open Finset
open scoped Pointwise

-- A progression containing 0 and 1 has unit step, so it cannot skip the intervening
-- integers to reach a distant positive endpoint.
private lemma length_lower {P : Set ℤ} {l m : ℕ} (ap : P.IsAPOfLength l)
    (h0 : 0 ∈ P) (h1 : 1 ∈ P) (hm : (m : ℤ) ∈ P) : m + 1 ≤ l := by
  obtain ⟨a, d, eq⟩ := ap.eq
  rw [eq] at h0 h1 hm
  obtain ⟨i, hi, ei⟩ := h0
  obtain ⟨j, _, ej⟩ := h1
  obtain ⟨q, hq, em⟩ := hm
  have hi' : i < l := by exact_mod_cast hi
  have hq' : q < l := by exact_mod_cast hq
  simp only [nsmul_eq_mul] at ei ej em
  have unit : d ∣ 1 := ⟨(j : ℤ) - i, by linear_combination ei - ej⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one unit) with rfl | rfl <;>
    simp only [mul_one, mul_neg] at ei em <;> omega

private def sharp : Finset ℤ := {0, 1, 2, 3, 6}

-- k = 5, b = 2: |2A| = 11 = 3k−4. The containing progression has *exactly* k+b terms.
example : ∃ P : Set ℤ, P.IsAPOfLength 7 ∧ (sharp : Set ℤ) ⊆ P := by
  have size : (2 • sharp).card = 2 * sharp.card - 1 + 2 := by decide
  obtain ⟨P, l, upper, hP, sub⟩ := MetaMathlibExt.freiman_three_k_sub_four sharp
    (by decide) (by decide) (by simp [sharp]) (by simp [sharp]) 2 size (by decide)
  have lower := length_lower (m := 6) hP (sub (by decide)) (sub (by decide)) (sub (by decide))
  have k : sharp.card = 5 := by decide
  have eq : l = 7 := by omega
  subst l; exact ⟨P, hP, sub⟩

private def separated : Finset ℤ := {0, 1, 2, 3, 20}

-- One sum above the threshold the same conclusion fails: |2A| = 12 = 3k−3, but
-- every containing progression has at least 21 terms, not k+b = 8.
example : (2 • separated).card = 12 ∧
    ¬ ∃ (P : Set ℤ) (l : ℕ), l ≤ 8 ∧ P.IsAPOfLength l ∧ (separated : Set ℤ) ⊆ P := by
  refine ⟨by decide, ?_⟩
  rintro ⟨P, l, bound, hap, sub⟩
  have := length_lower (m := 20) hap (sub (by decide)) (sub (by decide)) (sub (by decide))
  omega

-- Projecting modulo the diameter can undercount: the projected double is invariant
-- under translation by five. There are six residues, but twelve distinct integer sums.
example :
    let A : Finset ℤ := {0, 1, 5, 6, 10}
    let U := (2 • A).image (Int.castAddHom (ZMod 10))
    (2 • A).card = 12 ∧ U.card = 6 ∧ U.image (5 + ·) = U := by
  decide

-- The smallest permitted k, with zero excess.
example : ∃ (P : Set ℤ) (l : ℕ), l ≤ 3 ∧ P.IsAPOfLength l ∧
    (({0, 1, 2} : Finset ℤ) : Set ℤ) ⊆ P := by
  let A : Finset ℤ := {0, 1, 2}
  have h := MetaMathlibExt.freiman_three_k_sub_four A (by decide) (by decide)
    (by simp [A]) (by simp [A]) 0 (by decide) (by decide)
  simpa [A] using h

end MathlibExtTest.SharpIntegerDoubling
