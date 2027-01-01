/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Mesh
import Mathlib.Tactic.NormNum

/-!
# Routes for signed links

For signed counts of absolute value at most two, use a straight segment, one bend, or
two bends in the same sense. Each walk includes the initial left turn at its index
vertex. Reversing the link reverses its segments, with the new initial left turn
supplied by the adjacent square.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open scoped Fin.CommRing
open StatMech.Onsager

/-- Route data with reserved labels for the two possible bends. -/
structure Course where
  /-- Starting vertex. -/
  u : ℕ
  /-- Final vertex. -/
  v : ℕ
  /-- First bend label. -/
  b : ℕ
  /-- Second bend label. -/
  c : ℕ
  /-- Direction of departure. -/
  i : Fin 4
  /-- Signed number of bends. -/
  t : ℤ

namespace Course

/-- End heading computed in quarter turns. -/
def last (r : Course) : Fin 4 := r.i + (r.t : Fin 4)

/-- Steps starting with a left turn. The list has one segment for zero, two for absolute
count one, and three otherwise. For `|r.t| ≤ 2` it realizes the specified turns. -/
def walk (r : Course) : List Step :=
  if r.t = 0 then [⟨r.i - 1, r.u, r.i, r.v⟩] else
    ⟨r.i - 1, r.u, r.i, r.b⟩ ::
      if |r.t| = 1 then [⟨r.i, r.b, r.last, r.v⟩] else
        let j := r.i + if r.t < 0 then 3 else 1
        [⟨r.i, r.b, j, r.c⟩, ⟨j, r.c, r.last, r.v⟩]

/-- Exchange endpoints and negate the signed count, swapping the reserved
bend labels exactly when `|r.t| = 2`. For `|r.t| ≤ 2`, this reverses the
order and orientation of the route's segments. -/
def back (r : Course) : Course :=
  ⟨r.v, r.u, if |r.t| = 2 then r.c else r.b, if |r.t| = 2 then r.b else r.c,
    r.last + 2, -r.t⟩

/-- Active bend labels, in order. -/
def bends (r : Course) : List ℕ :=
  if r.t = 0 then [] else if |r.t| = 1 then [r.b] else [r.b, r.c]

/-- The starting vertices are the initial vertex followed by all bends. -/
theorem bases_walk (r : Course) : bases r.walk = r.u :: r.bends := by
  unfold walk bends
  split_ifs <;> rfl

/-- A bound of two bends leaves five cases for the signed count. -/
theorem cases_of_small {t : ℤ} (h : |t| ≤ 2) :
    t = 0 ∨ t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2 := by
  rw [abs_le] at h
  omega

variable {r : Course}

/-- If `|r.t| ≤ 2`, the walk goes from `(r.u, r.i - 1)` to `(r.v, r.last)` without
reversals and its total quarter turn is `1 + r.t`. -/
theorem turns (hr : |r.t| ≤ 2) :
    Trace r.walk (r.u, r.i - 1) (r.v, r.last) ∧ rotation r.walk = 1 + r.t := by
  rcases r with ⟨u, v, b, c, i, t⟩
  change |t| ≤ 2 at hr
  rcases cases_of_small hr with rfl | rfl | rfl | rfl | rfl <;>
    revert i <;> norm_num [walk, rotation, Trace, Step.start, Step.finish,
      Step.turn, last] <;>
    decide

/-- The opposite route ends opposite to the given departure. -/
theorem back_last (r : Course) : r.back.last = r.i + 2 := by
  simp [last, back]
  abel

/-- List of directed segments along a route. -/
def chain (r : Course) : List Dart := r.walk.map Step.edge

/-- When `|r.t| ≤ 2`, the opposite route lists the same segments in reverse order and
orientation. -/
theorem back_chain (hr : |r.t| ≤ 2) : r.back.chain = r.chain.reverse.map Dart.rev := by
  rcases r with ⟨u, v, b, c, i, t⟩
  change |t| ≤ 2 at hr
  rcases cases_of_small hr with rfl | rfl | rfl | rfl | rfl <;>
    revert i <;> norm_num [back, chain, walk, last, Dart.rev] <;> decide

/-- For `|r.t| ≤ 2`, reversing the route preserves its multiset of active bends. -/
theorem back_bends (hr : |r.t| ≤ 2) :
    (r.back.bends : Multiset ℕ) = ↑r.bends := by
  rcases r with ⟨u, v, b, c, i, t⟩
  change |t| ≤ 2 at hr
  rcases cases_of_small hr with rfl | rfl | rfl | rfl | rfl <;>
    simp [back, bends, List.Perm.swap]

end Course

/-- Labels for index vertices, disjoint from all reserved bend labels. -/
def node (xy : ℕ × ℕ) : ℕ :=
  Encodable.encode (Sum.inl xy : (ℕ × ℕ) ⊕ (Link × Bool))

/-- Reserved private labels on a mesh link. -/
def joint (e : Link) (b : Bool) : ℕ :=
  Encodable.encode (Sum.inr (e, b) : (ℕ × ℕ) ⊕ (Link × Bool))

/-- Equality of index vertex labels is precisely equality of coordinate pairs. -/
@[simp] theorem node_eq {x y : ℕ × ℕ} : node x = node y ↔ x = y := by
  simp [node]

/-- Primary labels do not coincide with reserved labels. -/
@[simp] theorem node_ne_joint {x : ℕ × ℕ} {e : Link} {b : Bool} :
    node x ≠ joint e b := by
  simp [node, joint]
  omega

/-- A joint determines both the link and the local address. -/
@[simp] theorem joint_eq {e d : Link} {b c : Bool} :
    joint e b = joint d c ↔ e = d ∧ b = c := by
  simp [joint]

/-- Assign private bends and an initial heading using the offset at
the link's starting vertex. -/
def route (q : Link → ℤ) (e : Link) : Course :=
  ⟨node e.1, node (tip e), joint e false, joint e true,
    Mesh.offset q e.1 + if e.2 then 1 else 0, q e⟩

/-- The active joints of a link form a list without repetitions. -/
theorem route_nodup (q : Link → ℤ) (e : Link) : ((route q e).bends).Nodup := by
  unfold Course.bends
  split_ifs <;> simp [route]

/-- Every active bend of a link uses one of its two private labels. -/
theorem route_mem {q : Link → ℤ} {e : Link} {x : ℕ} (h : x ∈ (route q e).bends) :
    ∃ b, x = joint e b := by
  unfold Course.bends at h
  split_ifs at h <;> simp [route] at h <;> grind

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
