/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Pruning
import Mathlib.Tactic.Group

/-!
# Bigons and twisted squares

The same group of twists maps to both types of corners. Assume a compatible action
and cyclically closed square readings. The two images of the twists then act alike
on colors. Each side of a square carries a twist, entering its first corner on the
right and its next corner inversely on the left. This allows absorption of a
bigon. For two inverse squares with equal twists at a common side the resulting
hexagon separates into three bigons.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open MulOpposite

variable {G H C L : Type*} [Group G] [Group H] {j : Bool → H →* G}
  {S : Bool → G → G → G → G → Prop} {i : Bool} {x y z r : G} {l : List G}

/-- A corner of type `i` with incoming twist `a`, bare label `x` and outgoing twist `b`. -/
def twist (j : Bool → H →* G) (i : Bool) (a : H) (x : G) (b : H) : G :=
  (j i a)⁻¹ * x * j i b

/-- The allowed bare square readings are closed under a one-corner rotation. -/
def Rotates (S : Bool → G → G → G → G → Prop) : Prop :=
  ∀ ⦃i x y z r⦄, S i x y z r → S (!i) y z r x

/-- The two kinds of ordinary face, specified by starting type, first
turn and remaining list of turns. -/
inductive Tile (j : Bool → H →* G) (S : Bool → G → G → G → G → Prop) :
    Bool → G → List G → Prop where
  /-- A bigon identifies the two images of the same group element. -/
  | two (i : Bool) (a : H) : Tile j S i (j i a) [(j (!i) a)⁻¹]
  /-- A square reads a bare relation with an arbitrary twist on each side. -/
  | four {i : Bool} {x y z r : G} (h : S i x y z r) (a b c d : H) :
      Tile j S i (twist j i d x a)
        [twist j (!i) a y b, twist j i b z c, twist j (!i) c r d]

/-- Every tile has at least two corners. -/
theorem Tile.nonempty (h : Tile j S i x l) : l ≠ [] := by cases h <;> simp

/-- With cyclically closed square readings, an ordinary tile can be read
from the next corner. -/
theorem Tile.turn (rot : Rotates S) (h : Tile j S i x (y :: l)) :
    Tile j S (!i) y (l ++ [x]) := by
  cases h with
  | two a => simpa using Tile.two (j := j) (S := S) (!i) a⁻¹
  | four h a b c d => simpa using Tile.four (j := j) (rot h) b c d a

/-- Right multiplication by a twist at the first corner and inverse
left multiplication at the second preserve the tile condition. -/
theorem Tile.retwist (h : Tile j S i x (y :: l)) (g : H) :
    Tile j S i (x * j i g) ((j (!i) g)⁻¹ * y :: l) := by
  cases h with
  | two a => simpa using Tile.two (j := j) (S := S) i (a * g)
  | four h a b c d =>
    simpa [twist, mul_assoc] using Tile.four (j := j) h (a * g) b c d

variable [MulAction Gᵐᵒᵖ C] {v : Bool → C → L}

/-- Compatibility of a right action on colors and a value rule with the
two twist maps and with the allowed bare square readings. -/
structure Compatible (j : Bool → H →* G) (S : Bool → G → G → G → G → Prop)
    (v : Bool → C → L) : Prop where
  /-- A twist acts on colors independently of the chosen type. -/
  agree : ∀ i a (q : C), op (j i a) • q = op (j (!i) a) • q
  /-- Twist actions preserve the value at their own type. -/
  stable : ∀ i a q, v i (op (j i a) • q) = v i q
  /-- The first letter of any allowed reading preserves values of its type. -/
  bare : ∀ ⦃i x y z r⦄, S i x y z r → ∀ q, v i (op x • q) = v i q
  /-- At a color fixed by a nonidentity twist the values for the two types agree. -/
  bridge : ∀ i a, a ≠ 1 → ∀ q, op (j i a) • q = q → v i q = v (!i) q

private theorem preserves_inv (f : C → L) (h : ∀ q, f (op x • q) = f q) (q : C) :
    f (op x⁻¹ • q) = f q := by
  simpa using (h (op x⁻¹ • q)).symm

/-- For a compatible action, insert a twisted retracing of a value-preserving
letter into a mosaic starting with the net twist between the outer sides. Gluing a
bigon produces the new mosaic. -/
theorem Compatible.peel (h : Compatible j S v) (hx : ∀ q, v i (op x • q) = v i q)
    {a b c d : H} (m : Mosaic (Tile j S) v i (j i (a⁻¹ * d)) l) :
    Mosaic (Tile j S) v i (twist j i a x b)
      (j (!i) (b⁻¹ * c) :: twist j i c x⁻¹ d :: l) := by
  let y := j i (c⁻¹ * b)
  let z := twist j i a x c
  let u := twist j i c x⁻¹ d
  have first : Mosaic (Tile j S) v i (1 * y) [j (!i) (b⁻¹ * c)] := by
    apply Mosaic.tile
    simpa [y] using Tile.two (j := j) (S := S) i (c⁻¹ * b)
  have second : Mosaic (Tile j S) v i (z * u) l := by
    have e : z * u = j i (a⁻¹ * d) := by
      simp only [z, u, twist, map_mul, map_inv]
      group
    rwa [e]
  have e : twist j i a x b = z * y := by simp [z, y, twist, mul_assoc]
  rw [e, show twist j i c x⁻¹ d = 1 * u by simp [u]]
  refine Mosaic.glue rfl ?_ (h.stable i _) ?_ first second
  · intro q
    simp only [one_mul, List.prod_singleton, op_mul, mul_smul, h.agree i]
    rw [← mul_smul, ← op_mul, ← map_mul]
    simp
  intro q
  change v i (op (twist j i c x⁻¹ d) • q) = _
  rw [twist, op_mul, op_mul, mul_smul, mul_smul, h.stable,
    preserves_inv (v i) hx, ← map_inv, h.stable]

/-- For a compatible action, the six-turn reading with matching middle twist is a
mosaic if its two bare letters preserve values at their respective types. -/
theorem Compatible.hexagon (h : Compatible j S v)
    (hz : ∀ q, v i (op z • q) = v i q) (hr : ∀ q, v (!i) (op r • q) = v (!i) q)
    (a b c d e f : H) :
    Mosaic (Tile j S) v (!i) (j (!i) (f⁻¹ * a))
      [twist j i a z b, twist j (!i) b r c, j i (c⁻¹ * d),
       twist j (!i) d r⁻¹ e, twist j i e z⁻¹ f] := by
  have m : Mosaic (Tile j S) v i (j i (e⁻¹ * b)) [j (!i) (b⁻¹ * e)] := by
    apply Mosaic.tile
    simpa using Tile.two (j := j) (S := S) i (e⁻¹ * b)
  have k := h.peel (preserves_inv (v i) hz) (b := f) (c := a) m
  have u : Mosaic (Tile j S) v (!i) (j (!i) (b⁻¹ * e))
      [twist j i e z⁻¹ f, j (!i) (f⁻¹ * a), twist j i a z b] := by
    apply Mosaic.turn
    simpa using k
  have out := h.peel hr (b := c) (c := d) u
  apply Mosaic.turn
  simp only [Bool.not_not, List.cons_append, List.nil_append]
  apply Mosaic.turn
  simpa using out

/-- For a compatible action and cyclically closed readings, take an allowed square
and read its tail and the reverse tail after deleting their common side. Equal
twists on that side let both pairs of adjacent inverse turns cancel, leaving a
hexagon divisible into bigons. -/
theorem Compatible.cancel (h : Compatible j S v) (rot : Rotates S) (sq : S i x y z r)
    (g a b c d e f : H) :
    Mosaic (Tile j S) v (!i) (twist j (!i) f y⁻¹ g * twist j (!i) g y a)
      [twist j i a z b, twist j (!i) b r c, twist j i c x g * twist j i g x⁻¹ d,
       twist j (!i) d r⁻¹ e, twist j i e z⁻¹ f] := by
  have hz : S i z r x y := by simpa using rot (rot sq)
  have hr := rot hz
  have p : twist j (!i) f y⁻¹ g * twist j (!i) g y a = j (!i) (f⁻¹ * a) := by
    simp only [twist, map_mul, map_inv]
    group
  have q : twist j i c x g * twist j i g x⁻¹ d = j i (c⁻¹ * d) := by
    simp only [twist, map_mul, map_inv]
    group
  rw [p, q]
  exact h.hexagon (h.bare hz) (h.bare hr) a b c d e f

end MathlibExt.GroupTheory.PeriodicStabilizer
