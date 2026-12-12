/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SystematicIntervalQuota
import Mathlib.Tactic

open Finset InformationTheory

-- Let a schedule on five phase seeds round up exactly r seeds at each remainder r. If it
-- achieves all minimal pair discrepancies, exactly one seed rounds up precisely the
-- remainders greater than two.
example (T : Fin 5 → Finset (Fin 5)) (sz : ∀ r, (T r).card = r.val)
    (opt : ∀ i j : Fin 5, i ≤ j → (T i \ T j).card + (T j \ T i).card = j.val - i.val) :
    (univ.filter (fun s => ∀ r, s ∈ T r ↔ (2 : Fin 5) < r)).card = 1 := by
  exact (systematic_interval_quota 4 0 1 1 3).1 T sz opt 2

-- With one common uniform phase on five seeds, the rounded difference between 1/5 and 3/5 has
-- variance 6/25.
example : let X := fun s : Fin 5 =>
      (if s < 3 then (1 : ℤ) else 0) - (if s < 1 then (1 : ℤ) else 0)
    (∑ s, ((X s : ℝ) - 2 / 5)^2) / 5 = 6 / 25 := by
  intro X
  have h := (systematic_interval_quota 4 0 0 1 3).2.2.1
  norm_num [X] at h ⊢
  exact h
