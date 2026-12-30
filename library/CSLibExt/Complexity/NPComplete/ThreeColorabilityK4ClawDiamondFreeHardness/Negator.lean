/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.ColorCorrect

/-!
# A negated signal carried by a pair of colors

Two equal colors stand for false. The five boundary vertices consist of two ordered
pairs and a spare vertex. The spare receives the missing color of the unequal pair.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit

open Cslib.Complexity.Karp

/-- The three colors, numbered from zero to two. -/
abbrev Color := Fin 3
/-- An assignment of one of three colors to each natural-number vertex label. -/
abbrev Paint := ℕ → Color
/-- A list of edges given by pairs of natural-number vertex labels. -/
abbrev Edges := List (ℕ × ℕ)

/-- The Boolean value that is true exactly when the two colors differ. -/
def bit (a b : Color) : Bool := decide (a ≠ b)

/-- The bit at port `i`, true when vertices `2 * i` and `2 * i + 1` have different colors. -/
def signal (f : Paint) (i : ℕ) : Bool := bit (f (2 * i)) (f (2 * i + 1))

/-- The three consecutive pairs around `a`, `b`, `c`, with the smaller label first in each
pair. -/
def tri (a b c : ℕ) : Edges :=
  [(min a b, max a b), (min b c, max b c), (min c a, max c a)]

/-- The seven triangles of the negation gadget, with boundary pairs `(a, b)` and `(c, d)`, spare
vertex `e`, and internal labels from `i` through `i + 7`. -/
def neg (a b c d e i : ℕ) : Edges :=
  tri a i (i + 6) ++ tri c i (i + 7) ++ tri d (i + 1) (i + 4) ++
  tri e (i + 2) (i + 5) ++ tri b (i + 1) (i + 3) ++
  tri (i + 2) (i + 4) (i + 6) ++ tri (i + 3) (i + 5) (i + 7)

/-- The three given colors are pairwise distinct. -/
def Rainbow (a b c : Color) : Prop := a ≠ b ∧ b ≠ c ∧ c ≠ a

/-- One of the pairs `(a, b)` and `(c, d)` has equal colors, and the other pair together with `e`
has three distinct colors. -/
def Inverts (a b c d e : Color) : Prop :=
  (a = b ∧ Rainbow c d e) ∨ (c = d ∧ Rainbow a b e)

/-- A coloring is proper on the concatenation of two edge lists if and only if it is proper on
both lists. This is `List.forall_mem_append` for `ColProper`. -/
theorem proper_append (f : Paint) (l r : Edges) :
    ColProper f (l ++ r) ↔ ColProper f l ∧ ColProper f r :=
  List.forall_mem_append

/-- A coloring is proper on `tri a b c` exactly when the colors of `a`, `b`, and `c` are pairwise
distinct. -/
theorem proper_tri (f : Paint) (a b c : ℕ) :
    ColProper f (tri a b c) ↔ Rainbow (f a) (f b) (f c) := by
  have ord (i j : ℕ) : f (min i j) ≠ f (max i j) ↔ f i ≠ f j := by
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, ne_comm]
  simp [ColProper, tri, ord, Rainbow]

private def third (x y : Color) : Color := ⟨(6 - x.val - y.val) % 3, Nat.mod_lt _ (by decide)⟩

private def Triple (a b c d e x y z w t u v h : Color) : Prop :=
  Rainbow a x v ∧ Rainbow c x h ∧ Rainbow d y t ∧ Rainbow e z u ∧ Rainbow b y w ∧
    Rainbow z t v ∧ Rainbow w u h

private def Fits (a b c d e x y z : Color) : Prop :=
  Triple a b c d e x y z (third b y) (third d y) (third e z) (third a x) (third c x)

set_option maxHeartbeats 2000000 in
-- The table tests 27 possible triples at each of 243 assignments of the boundary colors.
private theorem table : ∀ a b c d e : Color,
    (∃ x y z, Fits a b c d e x y z) ↔ Inverts a b c d e := by
  unfold Fits Triple Inverts Rainbow
  decide +kernel

/-- In a proper coloring of the negation gadget, one boundary pair has equal colors and the other
forms a rainbow triple with the spare vertex. -/
theorem neg_sound (f : Paint) (a b c d e i : ℕ) (h : ColProper f (neg a b c d e i)) :
    Inverts (f a) (f b) (f c) (f d) (f e) := by
  have forced : ∀ x y z : Color, Rainbow x y z → third x y = z := by
    unfold Rainbow
    decide
  simp only [neg, proper_append, proper_tri, and_assoc] at h
  obtain ⟨av, ch, dt, eu, bw, zv, wh⟩ := h
  apply (table ..).mp
  refine ⟨f i, f (i + 1), f (i + 2), ?_⟩
  unfold Fits
  rw [forced _ _ _ bw, forced _ _ _ dt, forced _ _ _ eu, forced _ _ _ av, forced _ _ _ ch]
  exact ⟨av, ch, dt, eu, bw, zv, wh⟩

/-- If the five boundary labels are below `i` and their colors satisfy `Inverts`, there is a
proper coloring of the negation gadget that preserves every color below `i`. -/
theorem neg_complete (f : Paint) (a b c d e i : ℕ)
    (h : Inverts (f a) (f b) (f c) (f d) (f e))
    (ha : a < i) (hb : b < i) (hc : c < i) (hd : d < i) (he : e < i) :
    ∃ g : Paint, (∀ j < i, g j = f j) ∧ ColProper g (neg a b c d e i) := by
  obtain ⟨x, y, z, hf⟩ := (table ..).mpr h
  let l := [x, y, z, third (f b) y, third (f d) y, third (f e) z, third (f a) x, third (f c) x]
  let g : Paint := fun j => if j < i then f j else l.getD (j - i) 0
  have old (j) (hj : j < i) : g j = f j := by simp [g, hj]
  have new (j) : g (i + j) = l.getD j 0 := by simp [g]
  refine ⟨g, old, ?_⟩
  simp only [neg, proper_append, proper_tri, and_assoc, old _ ha, old _ hb, old _ hc,
    old _ hd, old _ he, new, show g i = x from new 0]
  exact hf

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit
