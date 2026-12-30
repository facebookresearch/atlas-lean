/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.HeavyFamilies

/-! # Cutoff at a square and a sample with no change -/

namespace MathlibExt.Geometry.MotionIncidences

example : cutoff 25 = 24 := by decide +kernel

example (T : Finset ℕ) (C : Set (Set ℕ)) :
    pairs T (fun x y => SparsePair C T x y ∧ ¬SparsePair C T x y) = ∅ := by
  simp [pairs]

example (T S : Finset ℕ) (h : T ⊆ S) :
    (pairs T (fun a b => SparsePair {Set.univ} S a b ∧ ¬SparsePair {Set.univ} T a b)).card ≤
      2 * T.card * cutoff S.card := by
  refine newly_heavy ?_ h
  intro U hu W hw hne
  simp only [Set.mem_singleton_iff] at hu hw
  exact (hne (hu.trans hw.symm)).elim

end MathlibExt.Geometry.MotionIncidences
