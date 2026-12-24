/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Kinetics.QuasipositiveReactionTerms
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Fin.Basic

/-!
# Boundary tests for quasipositive reaction terms
-/

open Domains.Chemistry.Kinetics.ReactionDiffusion

-- With one species, the origin is the only state to check.
example (f : (Fin 1 → ℝ) → Fin 1 → ℝ) : IsQuasipositive f ↔ 0 ≤ f 0 0 := by
  constructor
  · exact fun h => h 0 le_rfl 0 rfl
  · intro h u _ i hi
    have hu : u = 0 := funext fun j => (congrArg u (Subsingleton.elim j i)).trans hi
    rwa [hu, Fin.eq_zero i]

-- The rate can be negative when the species is present or another concentration is negative.
example {m : ℕ} [_hm : NeZero m] (j : Fin m) :
    IsQuasipositive (fun u i => u j - u i) := by
  intro u hu i hi
  exact sub_nonneg.mpr (hi.le.trans (hu j))

-- Vanishing at the origin does not suffice: at (1, 0) the second rate is negative.
example : ¬ IsQuasipositive (m := 2) (fun u _ => -u 0) := by
  intro h
  have hbad := h (Pi.single 0 1) (Pi.single_nonneg.mpr zero_le_one) 1 (by simp)
  simp only [Pi.single_eq_same] at hbad
  exact not_le_of_gt (neg_lt_zero.mpr zero_lt_one) hbad
