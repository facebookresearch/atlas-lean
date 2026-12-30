/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.TelescopeCut.Motion
import Mathlib.Tactic

/-!
# The retained strips with their own telescope topology
-/

@[expose] public noncomputable section
open ContinuousMap
open scoped unitInterval
namespace Topology.StripDiagram.Cut
variable {ι : Type*} {D : StripDiagram ι} (c : Cut D)

abbrev restricted : StripDiagram {i // c.depth i = 0} where
  space i := D.space i.val
  next i := ⟨D.next i.val, c.closed i.val i.property⟩
  active i := D.active i.val
  bond i h := D.bond i.val h

def inclusion : C(c.restricted.Telescope, D.Telescope) :=
  c.restricted.desc (fun i => D.vertex i.val) (fun i h => D.strip i.val h)
    (fun i h x => D.strip_zero i.val h x) (fun i h x => D.strip_one i.val h x)

private def fold (i : ι) : C(D.space i, c.restricted.Telescope) :=
  if h : c.depth i = 0 then c.restricted.vertex ⟨i, h⟩ else
    (fold (D.next i)).comp (D.bond i (c.active i h))
termination_by c.depth i
decreasing_by exact c.decreases i h

private def foldStrip (i) (h : D.active i) : C(I × D.space i, c.restricted.Telescope) :=
  if he : c.depth i = 0 then c.restricted.strip ⟨i, he⟩ h else
    ((c.fold (D.next i)).comp (D.bond i h)).comp .snd

/-- **Collapsing the discarded strips gives a retraction to the independently glued tail.**
Every retained vertex has a retained successor, even if it has no outgoing strip. Each
discarded vertex reaches the retained diagram after finitely many steps along active strips.
Collapse each discarded strip through the bonding maps until reaching the retained diagram;
the retained strips keep their interval and space coordinates.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 1, printed p. 320, for the two telescope retractions. The diagram form and
coordinate formulas are derived here. -/
@[no_expose] def collapse : C(D.Telescope, c.restricted.Telescope) :=
  D.desc c.fold c.foldStrip (by
    intro i h x; by_cases he : c.depth i = 0
    · rw [foldStrip, dite_eq_left he, fold, dite_eq_left he]; exact c.restricted.strip_zero ..
    · rw [foldStrip, dite_eq_right he]; conv_rhs => rw [fold, dite_eq_right he]
      rfl) (by
    intro i h x; by_cases he : c.depth i = 0
    · rw [foldStrip, dite_eq_left he, fold, dite_eq_left (c.closed i he)]
      exact c.restricted.strip_one ..
    · rw [foldStrip, dite_eq_right he]; rfl)

lemma collapse_vertex (i) (he : c.depth i = 0) (x : D.space i) :
    c.collapse (D.vertex i x) = c.restricted.vertex ⟨i, he⟩ x := by
  change c.fold i x = _; rw [fold, dite_eq_left he]
lemma collapse_strip (i) (he : c.depth i = 0) (h : D.active i) (t x) :
    c.collapse (D.strip i h (t, x)) = c.restricted.strip ⟨i, he⟩ h (t, x) := by
  change c.foldStrip i h (t, x) = _; rw [foldStrip, dite_eq_left he]
lemma collapse_step (i) (he : c.depth i ≠ 0) (h : D.active i) (t x) :
    c.collapse (D.strip i h (t, x)) = c.collapse (D.vertex (D.next i) (D.bond i h x)) := by
  change c.foldStrip i h (t, x) = _; rw [foldStrip, dite_eq_right he]; rfl

lemma leftInverse : Function.LeftInverse c.collapse c.inclusion := by
  intro z; apply c.restricted.induction (P := fun z => c.collapse (c.inclusion z) = z) _ _ z
  · intro i x; exact c.collapse_vertex i.val i.property x
  · intro i h t x; exact c.collapse_strip i.val i.property h t x

lemma range_inclusion : Set.range c.inclusion = c.kept := by
  ext z; constructor
  · rintro ⟨y, rfl⟩; apply c.restricted.induction (P := fun y => c.inclusion y ∈ c.kept) _ _ y
    · intro i x; exact Or.inl ⟨i.val, i.property, x, rfl⟩
    · intro i h t x; exact Or.inr ⟨i.val, i.property, h, t, x, rfl⟩
  · rintro (⟨i, he, x, rfl⟩ | ⟨i, he, h, t, x, rfl⟩)
    · exact ⟨c.restricted.vertex ⟨i, he⟩ x, rfl⟩
    · exact ⟨c.restricted.strip ⟨i, he⟩ h (t, x), rfl⟩

private lemma end_vertex (i) (x : D.space i) :
    c.motion (1, D.vertex i x) = c.inclusion (c.collapse (D.vertex i x)) := by
  by_cases he : c.depth i = 0
  · rw [collapse_vertex c i he]; exact c.motion_fixed _ (Or.inl ⟨i, he, x, rfl⟩) _
  · rw [c.final_vertex_step i he, end_vertex (D.next i)]
    change _ = c.inclusion (c.fold i x); conv_rhs => rw [fold, dite_eq_right he]
    rfl
termination_by c.depth i
decreasing_by exact c.decreases i he

lemma end_eq (z : D.Telescope) : c.motion (1, z) = c.inclusion (c.collapse z) := by
  apply D.induction (P := fun z => c.motion (1, z) = c.inclusion (c.collapse z)) c.end_vertex _ z
  intro i h t x; by_cases he : c.depth i = 0
  · rw [collapse_strip c i he]; exact c.motion_fixed _ (Or.inr ⟨i, he, h, t, x, rfl⟩) _
  · rw [c.final_strip_step i h he, c.collapse_step i he, c.end_vertex]

/-- **The retained telescope embeds and its whole image is fixed throughout the deformation.**
Assume the retained indices are closed under the specified successor, including at vertices
with no outgoing strip, and each discarded index reaches them along finitely many active strips.
The independently glued retained diagram has a strict continuous left inverse to its inclusion.
There is a homotopy from the identity on the original telescope to inclusion after collapse,
relative to the union of the retained vertices and strips.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 1, printed p. 320, for the reverse and double telescopes. The general cut and
its agreement with the subspace topology are derived here. -/
theorem strong_retraction : IsEmbedding c.inclusion ∧ Function.LeftInverse c.collapse c.inclusion ∧
    (ContinuousMap.id D.Telescope).HomotopicRel (c.inclusion.comp c.collapse) c.kept := by
  exact ⟨c.leftInverse.isEmbedding c.collapse.continuous c.inclusion.continuous, c.leftInverse,
    ⟨{ toContinuousMap := c.motion, map_zero_left := c.motion_initial, map_one_left := c.end_eq,
       prop' := fun t z hz => c.motion_fixed z hz t }⟩⟩

end Topology.StripDiagram.Cut
