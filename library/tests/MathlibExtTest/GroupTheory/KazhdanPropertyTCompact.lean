/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.KazhdanPropertyTCompact
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.NormNum

/-!
# Property (T) for products of circles

The index set need not be countable. The unit-vector example uses an infinite-dimensional
complex Hilbert space.
-/

namespace MathlibExtTest.GroupTheory.KazhdanPropertyTCompact

open MathlibExt.GroupTheory.CompactFixed MathlibExt.GroupTheory.KazhdanPropertyTWanted

/-- An arbitrary product of circles has property (T), with the same explicit Kazhdan pair. -/
example (ι : Type) : HasPropertyT (ι → Circle) ∧
    IsKazhdanPair (Set.univ : Set (ι → Circle)) (1 / 2) :=
  ⟨(compactPair (ι → Circle)).1, (compactPair (ι → Circle)).2.1⟩

/-- For the trivial action of the circle on square-summable complex sequences, the first
coordinate vector is a unit witness for the displacement condition. -/
example : HasNonzeroInvariantVector (Representation.trivial ℂ Circle (lp (fun _ : ℕ => ℂ) 2)) := by
  let x : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 0 1
  refine (compactPair Circle).2.2 _ (Representation.trivial ℂ Circle _) (fun _ _ => rfl)
    (fun _ => continuous_const) x ?_ ?_
  · rw [show x = lp.single 2 0 (1 : ℂ) from rfl, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
    exact norm_one
  · intro g
    rw [Representation.trivial_apply, sub_self, norm_zero]
    exact one_half_pos

end MathlibExtTest.GroupTheory.KazhdanPropertyTCompact
