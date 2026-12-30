/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.PoleIndex
import Mathlib.Tactic

open Matrix renaming vecCons → put
open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

-- At the midpoint the normal term drops out.
example (φ : Coord 3 → ℝ) (N T : Coord 3 → Coord 3) (x : Coord 3) :
    poleMap φ N T (put (1 / 2) x) = put (φ x) (T x) := by
  norm_num [poleMap]

-- Both poles count positively even if their tangent scalars have opposite signs.
example {φ : Coord 3 → ℝ} {N T : Coord 3 → Coord 3} {p q : Coord 3}
    (h : Poles φ N T p q) :
    jacSign (poleMap φ N T) (put (1 / 2) p) + jacSign (poleMap φ N T) (put (1 / 2) q) = 2 := by
  have H (z) (hz : z = p ∨ z = q) : jacSign (poleMap φ N T) (put (1 / 2) z) = 1 := by
    obtain ⟨h₁, h₂⟩ := (h.zeros z).mpr hz
    exact ite_eq_left (pole_positive h _ (by norm_num [poleMap, h₁, h₂]))
  rw [H p (.inl rfl), H q (.inr rfl)]
  norm_num
