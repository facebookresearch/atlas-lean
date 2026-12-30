/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.LotkaVolterraWithFear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Domains.Biology.Dynamics.LotkaVolterraWithFear MathlibExt.Analysis.ODE Set

-- With no fear the polynomial may vanish identically. The entire open segment survives.
example (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
    let p : Rates := ⟨1, 1, 1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, one_pos, one_pos⟩
    field p 0 (1 - v, v) = 0 := by
  intro p
  refine (((equilibria_and_bistability p (k := 0) le_rfl).2.1 (1 - v) v).mpr ?_).2.2
  simpa [p] using hv

-- The rate bound alone does not guarantee a positive zero. At k = 0 the intercept is
-- outside the admissible interval, despite positive discriminant.
example : let p : Rates := ⟨3, 15, 1, 3, 1, 1, by norm_num, by norm_num, one_pos,
    by norm_num, one_pos, one_pos⟩
    ∀ u v, 0 < u → 0 < v → field p 0 (u, v) ≠ 0 := by
  intro p u v hu hv hf
  obtain ⟨hv', _, h⟩ := ((equilibria_and_bistability p (k := 0) le_rfl).2.1 u v).mp ⟨hu, hv, hf⟩
  norm_num [p, mem_Ioo] at hv' h
  linarith

-- With the same rates but k = 1 the roots are distinct and both admissible.
example : let p : Rates := ⟨3, 15, 1, 3, 1, 1, by norm_num, by norm_num, one_pos,
    by norm_num, one_pos, one_pos⟩
    field p 1 (2, 1) = 0 ∧ field p 1 (3 / 2, 3 / 2) = 0 ∧
    IsLocallyExponentiallyStable (field p 1) (2, 1) ∧
    IsLocallyExponentiallyStable (field p 1) (0, 5) := by
  intro p
  have h := (equilibria_and_bistability p (k := 1) zero_le_one).2.2
  norm_num [p, discrim, mem_Ioo] at h
  exact ⟨by norm_num [field, p, Prod.ext_iff], by norm_num [field, p, Prod.ext_iff], h.2⟩

#print axioms Rates
#print axioms field
#print axioms EquilibriumLaw
#print axioms MixedBistability
#print axioms equilibria_and_bistability
#print axioms exists_bistable_with_fear
