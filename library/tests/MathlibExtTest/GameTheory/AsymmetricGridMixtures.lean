/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AsymmetricGridMixtures
import Mathlib.Tactic

open MathlibExt.GameTheory.AsymmetricGridMixtures

-- A two-column table with payoffs $x$ and $1-x$: its security is $\min(x,1-x)$.
example : security (fun b : Bool => if b then (1 : ℝ) else 0) (fun b => if b then -1 else 1)
    (1 / 3) = 1 / 3 := by
  simp [security, Finset.inf'_eq_csInf_image]
  norm_num

-- The cell bound at a degenerate cell gives no loss.
example (a s : Bool → ℝ) (h : ∀ j, s j ∈ Set.Icc (-1 : ℝ) 1) :
    security a s 0 - max (security a s 0) (security a s 0) ≤ min (1 * (0 - 0)) (1 * (0 - 0)) :=
  (cell a s 0 0 0 1 1 ⟨le_rfl, le_rfl⟩ one_pos one_pos h).1

-- With the permitted set $\{0, 1\}$ and a best mixture between them, the best permitted
-- security is the larger endpoint security.
example (a s : Bool → ℝ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (best : ∀ x ∈ ({0, 1} : Set ℝ), security a s x ≤ security a s p) :
    IsGreatest (security a s '' {0, 1}) (max (security a s 0) (security a s 1)) :=
  bracket a s {0, 1} 0 p 1 hp.1 hp.2 (by simp) (by simp)
    (by rintro x (rfl | rfl) <;> norm_num) best

-- The extremal family at $u=2$, $d=4$ on $[0,1]$ attains $ud(R-L)/(u+d)=4/3$.
example : ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ a s : Bool → ℝ, s false = 2 ∧ s true = -4 ∧
    (∀ x, security a s x ≤ security a s p) ∧
    security a s p - max (security a s 0) (security a s 1) = 2 * 4 * (1 - 0) / (2 + 4) :=
  sharp 0 1 2 4 zero_le_one two_pos four_pos
