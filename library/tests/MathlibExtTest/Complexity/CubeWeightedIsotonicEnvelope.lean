/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeWeightedIsotonicEnvelope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f a b : Finset (Fin n) → ℝ) (pa : ∀ x,0<a x) (pb : ∀ x,0<b x)
    (x y : Finset (Fin n)) (xy : x⊆y) (bad : f y<f x) :
    ¬∃ g : Finset (Fin n) → ℝ,Monotone g ∧ ∀ z,g z∈Set.Icc (f z-0*a z) (f z+0*b z) := by
  obtain ⟨T,mx,mn,_⟩ := cube_weighted_isotonic_envelope f a b pa pb
  have positive : 0<T := (div_pos (sub_pos.mpr bad) (add_pos (pa x) (pb y))).trans_le
    (mx.2 ⟨x,y,xy,rfl⟩)
  rintro ⟨g,mon,fit⟩; exact positive.not_ge (mn.2 ⟨le_rfl,g,mon,fit⟩)
