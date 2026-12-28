/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ZigzagComponentLifting
import Mathlib.Tactic

namespace ZigzagComponentLiftingTest
open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap.CloudPaths

private def loops (V K : Type*) : RotationMap V K := ⟨id,fun _ ↦ rfl⟩
private def flip : RotationMap Bool Unit where
  rot p := (!p.1, p.2)
  rot_rot := by rintro ⟨b,u⟩; cases b <;> rfl

-- Connectedness of the inner graph is not enough: its two-step graph has singleton
-- components. The zig-zag product over one outer vertex never changes the starting port.
example : travel flip false [()] = true ∧
    ∀ w, travel ((loops Unit Bool).zigzag flip) ((),false) w = ((),false) := by
  refine ⟨rfl,?_⟩; intro w; induction w with
  | nil => rfl
  | cons p w ih => exact ih

-- A bipartite outer component without an odd closed walk can split when squared. Using
-- just one port removes any inner connectivity obstruction from this example.
example : travel flip false [()] = true ∧ ∀ w,
    (travel (flip.square.zigzag (loops (Unit × Unit) Unit)) (false,((),())) w).1 = false := by
  refine ⟨rfl,?_⟩; intro w; induction w with
  | nil => rfl
  | cons p w ih => exact ih

private def lazyFlip : RotationMap Bool Bool where
  rot p := (xor p.1 p.2,p.2)
  rot_rot := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl

-- A holding label restores inner-square connectivity, even if the outer graph itself is
-- disconnected. The length bound is independent of the number of outer vertices.
example {V : Type*} (G : RotationMap V Bool) (v : V) (a b : Bool) (s : List Bool) :
    ∃ w, w.length ≤ 3 * s.length + 2 ∧ travel (G.zigzag lazyFlip) (v,a) w = (travel G v s,b) := by
  apply lift G lazyFlip 1 _ v a b s
  intro x y; exact ⟨[(false,xor x y)], by simp, by cases x <;> cases y <;> rfl⟩

-- `within_cloud` needs no inner label: with `L = Empty` only the empty inner walk exists, and
-- it lifts to the empty product walk.
example {V K : Type*} (G : RotationMap V K) (H : RotationMap K Empty) (v : V) (i : K)
    (s : List (Empty × Empty)) : ∃ w : List (Empty × Empty), w.length = 2 * s.length ∧
      travel (G.zigzag H) (v,i) w = (v,travel H.square i s) :=
  within_cloud G H v i s

end ZigzagComponentLiftingTest
