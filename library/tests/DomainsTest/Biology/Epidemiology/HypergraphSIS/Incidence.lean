/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HypergraphSIS.Incidence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! # Tests of the incidence matrix and the global decay criterion -/

open Matrix Filter Topology Set Domains.Biology.Epidemiology.HypergraphSIS.Incidence

namespace IncidenceTest

-- Two nodes and two singleton edges. The co-membership matrix retains its diagonal.
private abbrev I : Matrix (Fin 2) (Fin 2) ℝ := 1

private theorem binary (i h : Fin 2) : I i h = 0 ∨ I i h = 1 := by
  simp only [I, Matrix.one_apply]
  split <;> simp

private theorem largest : maxEig (W I) 1 := by
  rw [W, I, transpose_one, one_mul]
  refine ⟨⟨1, one_ne_zero, by simp⟩, ?_⟩
  rintro r ⟨v, hv, eq⟩
  rw [one_mulVec] at eq
  exact le_of_eq (smul_left_injective ℝ hv (eq.symm.trans (one_smul ℝ v).symm))

example : W I 0 0 = 1 ∧ W I 0 1 = 0 := by simp [I, W]

-- The negative half of abs is irrelevant: only the derivative from the right is used.
example (p : ℝ → State 2) (hp : path 1 2 (force I abs) p) : Tendsto p atTop (𝓝 0) := by
  have hr : response abs 1 := by
    refine ⟨abs_zero, fun x _ ↦ abs_nonneg x, ⟨1, zero_lt_one, ?_⟩, ?_⟩
    · exact contDiff_id.contDiffOn.congr fun _ hx ↦ abs_of_nonneg hx.1
    · exact (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun _ hx ↦ abs_of_nonneg hx) abs_zero
  have hc : ConcaveOn ℝ (Ici (0 : ℝ)) abs :=
    (concaveOn_id (convex_Ici _)).congr fun x hx ↦ (abs_of_nonneg (show 0 ≤ x from hx)).symm
  exact decay I 1 2 1 1 abs binary zero_lt_one zero_lt_two hr hc largest (by norm_num) p hp

-- A nonzero initial state and a zero-load edge give a concrete probability trajectory.
example : Tendsto (fun t : ℝ ↦ fun i : Fin 2 ↦ if i = 0 then Real.exp (-t) else 0)
    atTop (𝓝 0) := by
  have hr : response (fun _ ↦ 0) 0 :=
    ⟨rfl, fun _ _ ↦ le_rfl, ⟨1, zero_lt_one, contDiff_const.contDiffOn⟩,
      (hasDerivAt_const _ _).hasDerivWithinAt⟩
  apply decay I 1 1 0 1 _ binary zero_lt_one zero_lt_one hr (concaveOn_const _ (convex_Ici _))
    largest (by norm_num)
  intro t ht i
  have z (x : State 2) : force I (fun _ ↦ 0) x = 0 := Matrix.mulVec_zero I
  rw [z]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte, Pi.zero_apply, mul_zero, zero_mul, zero_sub, one_mul]
    refine ⟨⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩, ?_⟩
    simpa using! (hasDerivAt_id t).neg.exp.hasDerivWithinAt (s := Ici 0)
  · simpa [hi] using! (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Ici 0)

end IncidenceTest
