/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.DiscreteFrechetSimultaneous
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.NormNum

/-!
# Discrete Fréchet distance with simultaneous steps: tests

Compute small examples through the two public properties of the value: it is at most the leash
length of every walk, and some walk attains it.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

-- Two single points: every walk visits only the pair `(0, 0)`.
example : discreteFrechetSimultaneous (fun _ : Fin 1 => (2 : ℝ)) (fun _ : Fin 1 => 5) = 3 := by
  obtain ⟨K, w, -, -, -, hw⟩ :=
    exists_walk_leash_eq_discreteFrechetSimultaneous (fun _ : Fin 1 => (2 : ℝ)) (fun _ : Fin 1 => 5)
  rw [← hw]
  simp only [Finset.sup'_const]
  norm_num [Real.dist_eq]

-- Copy of the private `twoPoints` of `DiscreteFrechetTests.lean`.
private def twoPoints (x : ℝ) (i : Fin 2) : ℝ := if i = 0 then 0 else x

-- A diagonal step is legal, so two copies of `(0, 10)` are at distance `0`; the variant
-- `discreteFrechet`, whose steps advance exactly one index, gives `10` for the same input.
example : discreteFrechetSimultaneous (twoPoints 10) (twoPoints 10) = 0 := by
  apply le_antisymm
  · have h := discreteFrechetSimultaneous_le_leash (twoPoints 10) (twoPoints 10) (K := 1)
      (fun s : Fin 2 => (s, s)) (by decide) (by decide) (by decide)
    simpa [Finset.sup'_const] using h
  · obtain ⟨K, w, -, -, -, hw⟩ :=
      exists_walk_leash_eq_discreteFrechetSimultaneous (twoPoints 10) (twoPoints 10)
    rw [← hw]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ 0) dist_nonneg

-- Sequences of different lengths: every walk from `(0, 0)` to `(1, 0)` visits `(1, 0)`, so the
-- single point `0` is at distance `10` from `(0, 10)`.
example : discreteFrechetSimultaneous (twoPoints 10) (fun _ : Fin 1 => (0 : ℝ)) = 10 := by
  apply le_antisymm
  · have h := discreteFrechetSimultaneous_le_leash (twoPoints 10) (fun _ : Fin 1 => (0 : ℝ))
      (K := 1) (fun s : Fin 2 => (s, 0)) (by decide) (by decide) (by decide)
    refine h.trans (Finset.sup'_le _ _ fun t _ => ?_)
    simp only [twoPoints]
    split <;> norm_num [Real.dist_eq]
  · obtain ⟨K, w, -, hlast, -, hw⟩ :=
      exists_walk_leash_eq_discreteFrechetSimultaneous (twoPoints 10) (fun _ : Fin 1 => (0 : ℝ))
    have h1 : (w (Fin.last K)).1 = 1 := (congrArg Prod.fst hlast).trans rfl
    rw [← hw]
    refine Finset.le_sup'_of_le _ (Finset.mem_univ (Fin.last K)) ?_
    simp only [h1]
    norm_num [twoPoints, Real.dist_eq]

end Cslib.Algorithms.Lean.Geometry
