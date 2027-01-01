/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.YangChenFour

open MetaMathlibExt

-- The middle gap is larger, but one copy of each middle term still gives equality.
example : ((generalizedHFoldSumset ![(-2 : ℤ), 0, 3, 5] ![2, 1, 1, 2] 3).card : ℤ) = 8 := by
  have he := (yangChen_card_generalizedHFoldSumset_eq_four ![(-2 : ℤ), 0, 3, 5]
    (Fin.strictMono_iff_lt_succ.mpr (by decide)) ![2, 1, 1, 2] (by decide) 3
    (by decide) (by decide)).1 rfl rfl
  exact (he.mpr (by decide)).trans (by decide)

-- With all capacities one and two terms chosen, unequal outer gaps rule out equality.
example : ((generalizedHFoldSumset ![(-2 : ℤ), 0, 3, 6] (fun _ => 1) 2).card : ℤ) ≠
    yangChenBound (fun _ : Fin 4 => 1) 2 := by
  intro hc
  have he := ((yangChen_card_generalizedHFoldSumset_eq_four _
    (Fin.strictMono_iff_lt_succ.mpr (by decide)) _ (by decide) 2 (by decide) (by decide)).1
    rfl rfl).mp hc
  exact (by decide : ¬ _) he

-- With a repeated first middle term, the five distinct pair sums certify a progression.
example : (Set.range (![-3, -1, 1, 3] : Fin 4 → ℤ)).IsAPOfLength 4 := by
  apply ((yangChen_card_generalizedHFoldSumset_eq_four _
    (Fin.strictMono_iff_lt_succ.mpr (by decide)) ![1, 2, 1, 1] (by decide) 2
    (by decide) (by decide)).2 (Or.inl (by decide))).mp
  rw [generalizedHFoldSumset_eq_image_coefficients]
  decide

-- Repeating only the second middle term excludes the first example, even with equal outer gaps.
example : ¬ (Set.range (![-2, 0, 3, 5] : Fin 4 → ℤ)).IsAPOfLength 4 := by
  intro hap
  have he := ((yangChen_card_generalizedHFoldSumset_eq_four _
    (Fin.strictMono_iff_lt_succ.mpr (by decide)) ![1, 1, 2, 1] (by decide) 3
    (by decide) (by decide)).2 (Or.inr (by decide))).mpr hap
  rw [generalizedHFoldSumset_eq_image_coefficients] at he
  exact (by decide : ¬ _) he
