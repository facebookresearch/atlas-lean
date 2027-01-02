/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.ClosePairs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.NumberTheory.BoundedTernary

-- For n = 22 the roots with (a,b) = (7,6) and (9,7) are less than 1/10 apart.
example {T : ℕ} (hT : ∀ d : ℕ, d ≤ 40 * 22 ^ 2 → d.divisors.card ≤ T)
    {t : ℝ} (ht : 0 < t) (ht₂ : t ^ 2 = 22) (hi : Irrational t) :
    (Finset.univ : Finset Unit).card ≤ 4 * T ^ 2 * (2 * ⌊(2 * (2 : ℝ)) ^ 11⌋₊ + 1) ^ 4 *
      (Nat.log 2 71 + 1) * (2 * 22).divisors.card * 71 := by
  let p : RootDatum 22 := ⟨7, 6, 2, by decide, by decide, ⟨7, -4, by decide⟩⟩
  let q : RootDatum 22 := ⟨9, 7, 3, by decide, by decide, ⟨-3, 2, by decide⟩⟩
  have h₁ : 9 / 2 ≤ t := by nlinarith
  have h₂ : t ≤ 5 := by nlinarith
  apply RootDatum.card_close_pairs _ (fun _ => p) (fun _ => q)
    (fun _ _ _ _ _ => Subsingleton.elim _ _) ht (by simpa using ht₂) hi
    (R := 2) (ρ := 1/10) (D := 71) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by decide) hT
  intro i _
  norm_num [RootDatum.InBand, RootDatum.root, p, q, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
