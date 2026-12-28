/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.LowerIntervalSurjections
import Mathlib.Tactic.NormNum

/-! # A prescribed interior value, boundary drops, and the empty interval -/

open Set Function Real

namespace LowerIntervalSurjectionsTest

local notation "U" => Ioo (0 : ℝ) 1

-- A lower bijection can send 3/4 to 1/4 and move every other point by strictly less than 1/2.
example : let p : U := ⟨3 / 4, by norm_num, by norm_num⟩
          ∃ g : U → U, StrictMono g ∧ Surjective g ∧ (g p : ℝ) = 1 / 4 ∧
            (∀ x, g x < x) ∧ ∀ x ≠ p, (x : ℝ) - g x < 1 / 2 := by
  dsimp only
  let p : U := ⟨3 / 4, by norm_num, by norm_num⟩
  let v : U := ⟨1 / 4, by norm_num, by norm_num⟩
  have hv : v < id p := by change (1 / 4 : ℝ) < 3 / 4; norm_num
  obtain ⟨g, hm, ho, gp, hl, hu⟩ := exists_lower_surjection_with_unique_max_drop
    (f := id) strictMono_id surjective_id p v hv
  refine ⟨g, hm, ho, by rw [gp], hl, fun x hx ↦ ?_⟩
  have h := hu x hx
  norm_num [p, v] at h
  exact h

-- A drop close to the full length can be attained, not merely approached.
example : ∃ g : U → U, StrictMono g ∧ Surjective g ∧ (∀ x, g x < x) ∧
    IsGreatest (range (fun x : U ↦ (x : ℝ) - g x)) (99 / 100) := by
  apply (exists_lower_surjection_max_drop_iff (f := id) strictMono_id surjective_id).2
  norm_num

-- The full length of an open interval is excluded, as is a zero maximum.
example (D : ℝ) (hD : D = 0 ∨ D = 1) : ¬ ∃ g : U → U,
    StrictMono g ∧ Surjective g ∧ (∀ x, g x < x) ∧
      IsGreatest (range (fun x : U ↦ (x : ℝ) - g x)) D := by
  intro H
  have h := (exists_lower_surjection_max_drop_iff (f := (id : U → U))
    strictMono_id surjective_id).1 H
  rcases hD with rfl | rfl <;> norm_num at h

-- The exercise does not need an extra nonemptiness assumption for the empty identity map.
example : ∃ g : Ioo (2 : ℝ) 2 → Ioo (2 : ℝ) 2, StrictMono g ∧ Surjective g ∧ ∀ x, g x < x :=
  exists_lower_strictMono_surjection_Ioo (f := id) strictMono_id surjective_id

-- A lower surjection exists for the usual nonempty identity map, too.
example : ∃ g : U → U, StrictMono g ∧ Surjective g ∧ ∀ x, g x < x :=
  exists_lower_strictMono_surjection_Ioo (f := id) strictMono_id surjective_id

end LowerIntervalSurjectionsTest
