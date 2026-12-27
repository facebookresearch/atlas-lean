/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.PolygonalDrawing
public import MathlibExt.Topology.Knot.RegularProjection

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Crossing signs and writhe of oriented link diagrams

The crossing set and the over/under preimages come from the regular projection of an actual
parametrized smooth link. The signed local data also make sense on their own: switching over
and under exchanges the tangents, and changing a strand's orientation negates its tangent.
Smooth diagrams use their projected crossing frames for the sign counts and writhe. For dart
diagrams, a local reference frame represents the cyclic order at each crossing and gives the
same invariants as the computable dart formulas. We construct the oriented dart diagram of a
regular projection by joining successive visits on each component, and prove that its signs,
counts and writhe agree with the smooth ones. This does not realize arbitrary dart diagrams
in the plane. These operations concern crossing data, not ambient isotopy.

## References

- [L. H. Kauffman, *State models and the Jones polynomial* (§2, p. 399, Fig. 3 and
  Proposition 2.7)][kauffman1987statemodels].
-/

public section

open scoped BigOperators
open MathlibExt.Topology.Knot.Euclidean MathlibExt.Topology.Knot.RegularProjection

namespace MathlibExt.Topology.Knot

open SimpleGraph.PolygonalDrawing.Drawing (cross2)

private lemma cross2_swap (u w : R2) : cross2 w u = -cross2 u w := by
  unfold cross2
  ring

private lemma cross2_neg_left (u w : R2) : cross2 (-u) w = -cross2 u w := by
  simp only [cross2, PiLp.neg_apply]
  ring

private lemma cross2_neg_right (u w : R2) : cross2 u (-w) = -cross2 u w := by
  simp only [cross2, PiLp.neg_apply]
  ring

private lemma cross2_ne_zero_of_independent {u w : R2}
    (h : LinearIndependent ℝ ![u, w]) : cross2 u w ≠ 0 := by
  intro hd
  have hz (i : Fin 2) : u i = 0 := by
    have hz : w i • u + (-u i) • w = 0 := by
      apply PiLp.ext
      intro k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      have he : u 0 * w 1 = u 1 * w 0 := sub_eq_zero.mp hd
      fin_cases i <;> fin_cases k
      · change w 0 * u 0 + -u 0 * w 0 = 0
        ring
      · change w 0 * u 1 + -u 0 * w 1 = 0
        linear_combination -he
      · change w 1 * u 0 + -u 1 * w 0 = 0
        linear_combination he
      · change w 1 * u 1 + -u 1 * w 1 = 0
        ring
    exact neg_eq_zero.mp (h.eq_zero_of_pair hz).2
  have hu : u = 0 := PiLp.ext fun i => by simpa only [PiLp.zero_apply] using hz i
  exact h.ne_zero 0 (by simp [hu])

/-- **Oriented crossing data.** The projected tangent of the over-strand comes first and that
of the under-strand second. Their determinant must be nonzero.

Source: derived here from the sign convention of
[L. H. Kauffman, *State models and the Jones polynomial* (§2, p. 399, Fig. 3)]
[kauffman1987statemodels]. -/
structure CrossingFrame where
  /-- Projected oriented over-strand velocity. -/
  over : R2
  /-- Projected oriented under-strand velocity. -/
  under : R2
  /-- Transversality of the two velocities. -/
  transverse : cross2 over under ≠ 0

namespace CrossingFrame

variable {ι κ : Type*}

/-- **Crossing sign.** The sign of the determinant of the over-strand tangent followed by the
under-strand tangent: $+1$ for a positive determinant and $-1$ for a negative determinant.

Source: [L. H. Kauffman, *State models and the Jones polynomial* (§2, p. 399, Fig. 3)]
[kauffman1987statemodels]. -/
@[expose] noncomputable def sign (X : CrossingFrame) : ℤ :=
  if 0 < cross2 X.over X.under then 1 else -1

/-- **Two crossing signs.** A transverse oriented crossing has sign $+1$ or $-1$.

Source: derived here. -/
theorem sign_cases (X : CrossingFrame) : X.sign = 1 ∨ X.sign = -1 := by
  unfold sign
  split <;> simp

/-- **Switch a crossing.** Exchange the over-strand and under-strand without changing either
projected tangent. This is the local effect of reflecting through the projection plane.

Source: [L. H. Kauffman, *State models and the Jones polynomial* (§2, p. 399, Proposition 2.7)]
[kauffman1987statemodels]. -/
def switch (X : CrossingFrame) : CrossingFrame :=
  ⟨X.under, X.over, by rw [cross2_swap]; exact neg_ne_zero.mpr X.transverse⟩

/-- **Reverse the over-strand.** Negate the projected over-strand tangent and leave the other
one unchanged.

Source: derived here. -/
def reverseOver (X : CrossingFrame) : CrossingFrame :=
  ⟨-X.over, X.under, by rw [cross2_neg_left]; exact neg_ne_zero.mpr X.transverse⟩

/-- **Reverse the under-strand.** Negate the projected under-strand tangent and leave the other
one unchanged.

Source: derived here. -/
def reverseUnder (X : CrossingFrame) : CrossingFrame :=
  ⟨X.over, -X.under, by rw [cross2_neg_right]; exact neg_ne_zero.mpr X.transverse⟩

private lemma sign_neg_of_det_neg (X Y : CrossingFrame)
    (h : cross2 Y.over Y.under = -cross2 X.over X.under) : Y.sign = -X.sign := by
  unfold sign
  rw [h]
  rcases lt_or_gt_of_ne X.transverse with hlt | hgt
  · simp [hlt, not_lt_of_ge hlt.le]
  · simp [hgt, not_lt_of_ge hgt.le]

/-- **Sign of a switched crossing.** Switching over and under negates the crossing sign.

Source: derived here. -/
@[simp] theorem sign_switch (X : CrossingFrame) : X.switch.sign = -X.sign :=
  sign_neg_of_det_neg X X.switch (cross2_swap _ _)

/-- **Sign after reversing the over-strand.** Reversing the orientation of just the over-strand
negates the crossing sign.

Source: derived here. -/
@[simp] theorem sign_reverseOver (X : CrossingFrame) : X.reverseOver.sign = -X.sign :=
  sign_neg_of_det_neg X X.reverseOver (cross2_neg_left _ _)

/-- **Sign after reversing the under-strand.** Reversing the orientation of just the under-strand
negates the crossing sign.

Source: derived here. -/
@[simp] theorem sign_reverseUnder (X : CrossingFrame) : X.reverseUnder.sign = -X.sign :=
  sign_neg_of_det_neg X X.reverseUnder (cross2_neg_right _ _)

/-- **Sign after reversing both strands.** Reversing both orientations leaves the crossing sign
unchanged.

Source: derived here. -/
theorem sign_reverseBoth (X : CrossingFrame) :
    X.reverseOver.reverseUnder.sign = X.sign := by
  simp

/-- **Writhe of a finite crossing family.** Sum the signs of all its oriented crossing frames.

Source: [L. H. Kauffman, *State models and the Jones polynomial* (§2, p. 399)]
[kauffman1987statemodels]. -/
@[expose] noncomputable def writhe [Fintype ι] (X : ι → CrossingFrame) : ℤ := ∑ i, (X i).sign

/-- **Writhe after switching all crossings.** For a finite family of oriented crossing frames,
exchanging the over-strand and the under-strand at every crossing negates the writhe of the
family.

Source: [L. H. Kauffman, *State models and the Jones polynomial* (§2, p. 399,
proof of Proposition 2.7)][kauffman1987statemodels]. -/
theorem writhe_switch [Fintype ι] (X : ι → CrossingFrame) :
    writhe (fun i => (X i).switch) = -writhe X := by
  simp [writhe, Finset.sum_neg_distrib]

/-- **Writhe after reversing all orientations.** For a finite family of oriented crossing
frames, negating both tangents at every crossing preserves the writhe of the family.

Source: derived here. -/
theorem writhe_reverseBoth [Fintype ι] (X : ι → CrossingFrame) :
    writhe (fun i => (X i).reverseOver.reverseUnder) = writhe X := by
  simp [writhe]

/-- **Writhe of a disjoint crossing sum.** When two finite crossing families are put together
with no additional crossings, their combined writhe is the sum of the two writhes.

Source: derived here. -/
theorem writhe_sum [Fintype ι] [Fintype κ] (X : ι → CrossingFrame) (Y : κ → CrossingFrame) :
    writhe (Sum.elim X Y) = writhe X + writhe Y := by
  simp [writhe, Fintype.sum_sum_type]

/-- **Count crossings of one sign in a finite family.** Count the crossing frames whose
sign equals the specified integer.

Source: derived here. -/
noncomputable def countSign [Fintype ι] (X : ι → CrossingFrame) (s : ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => (X i).sign = s).card

/-- **Switching exchanges the two sign counts.** For a finite family of crossings, the number
of crossings of sign $s$ after switching equals the number of crossings of sign $-s$ before
switching. Taking $s=1$ and $s=-1$ gives the two mirror count identities.

Source: derived here. -/
theorem countSign_switch [Fintype ι] (X : ι → CrossingFrame) (s : ℤ) :
    countSign (fun i => (X i).switch) s = countSign X (-s) := by
  classical
  unfold countSign
  simp only [sign_switch, neg_eq_iff_eq_neg]

private theorem countSign_add_countSign_neg_one [Fintype ι] (X : ι → CrossingFrame) :
    countSign X 1 + countSign X (-1) = Fintype.card ι := by
  classical
  have h (i : ι) : (¬ (X i).sign = 1) ↔ (X i).sign = -1 := by
    rcases (X i).sign_cases with hp | hn
    · simp [hp]
    · simp [hn]
  simpa only [countSign, h, Finset.card_univ] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : ι => (X i).sign = 1))

private theorem writhe_eq_counts [Fintype ι] (X : ι → CrossingFrame) :
    writhe X = (countSign X 1 : ℤ) - (countSign X (-1) : ℤ) := by
  classical
  let pos : ι → Prop := fun i => (X i).sign = 1
  have hn (i : ι) : ¬ pos i ↔ (X i).sign = -1 := by
    change (¬ (X i).sign = 1) ↔ (X i).sign = -1
    rcases (X i).sign_cases with hp | hn
    · simp [hp]
    · simp [hn]
  have hpSum : (∑ i ∈ Finset.univ.filter pos, (X i).sign) = countSign X 1 := by
    calc
      _ = ∑ _i ∈ Finset.univ.filter pos, (1 : ℤ) :=
        Finset.sum_congr rfl fun _ hi => (Finset.mem_filter.mp hi).2
      _ = _ := by simp [countSign, pos]
  have hnSum : (∑ i ∈ Finset.univ.filter (fun i => ¬ pos i), (X i).sign) =
      -(countSign X (-1) : ℤ) := by
    calc
      _ = ∑ _i ∈ Finset.univ.filter (fun i => ¬ pos i), (-1 : ℤ) :=
        Finset.sum_congr rfl fun i hi => (hn i).mp (Finset.mem_filter.mp hi).2
      _ = _ := by simp [countSign, hn]
  rw [writhe, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) pos,
    hpSum, hnSum, sub_eq_add_neg]

end CrossingFrame

/-- **Oriented link diagram.** An oriented labeled smooth link with $n$ components and regular
standard projection to the plane. Its finite crossing set is the set of double points of this
projection; at each crossing the projected derivatives inherit the component orientations, and
height orders the two preimages as over and under.

Source: derived here using the diagram convention of
[L. H. Kauffman, *State models and the Jones polynomial* (§2, p. 396)]
[kauffman1987statemodels]. -/
structure OrientedLinkDiagram (n : ℕ) where
  /-- The parametrized smooth link. -/
  link : ParametrizedLink n
  /-- Regularity of its standard projection. -/
  regular : link.IsRegularProjection

namespace OrientedLinkDiagram

variable {n : ℕ}

/-- **Diagram crossing frame.** At a double point of the regular projection, take the actual
projected derivatives of the over-strand and under-strand in that order.

Source: derived here. -/
noncomputable def frame (D : OrientedLinkDiagram n) (v : D.link.Crossing) : CrossingFrame where
  over := D.link.tangent (D.link.overPoint D.regular v)
  under := D.link.tangent (D.link.underPoint D.regular v)
  transverse := cross2_ne_zero_of_independent (D.regular.transverse _ _
    (D.link.underPoint_ne_overPoint D.regular v).symm
    ((D.link.projPoint_overPoint D.regular v).trans
      (D.link.projPoint_underPoint D.regular v).symm))

/-- **Sign of a crossing of an oriented link diagram.** Take the sign of the determinant whose
first vector is the actual projected tangent on the over-strand and second is the tangent on
the under-strand, both oriented by their parametrizations.

Source: [L. H. Kauffman, *State models and the Jones polynomial* (§2, p. 399, Fig. 3)]
[kauffman1987statemodels]. -/
noncomputable def crossingSign (D : OrientedLinkDiagram n) (v : D.link.Crossing) : ℤ :=
  (D.frame v).sign

/-- **Crossing sign range for a regular projection.** Each crossing has sign $+1$ or $-1$.

Source: derived here. -/
theorem crossingSign_cases (D : OrientedLinkDiagram n) (v : D.link.Crossing) :
    D.crossingSign v = 1 ∨ D.crossingSign v = -1 :=
  (D.frame v).sign_cases

/-- **Positive crossing count.** Count the double points whose crossing sign is $+1$.

Source: derived here. -/
noncomputable def positiveCount (D : OrientedLinkDiagram n) : ℕ :=
  let _ := D.regular.finiteDouble.fintype
  CrossingFrame.countSign D.frame 1

/-- **Negative crossing count.** Count the double points whose crossing sign is $-1$.

Source: derived here. -/
noncomputable def negativeCount (D : OrientedLinkDiagram n) : ℕ :=
  let _ := D.regular.finiteDouble.fintype
  CrossingFrame.countSign D.frame (-1)

/-- **Writhe of an oriented link diagram.** Sum the crossing signs at the double points of its
regular projection. This is a diagram quantity, not an ambient-isotopy invariant of links.

Source: [L. H. Kauffman, *State models and the Jones polynomial* (§2, p. 399)]
[kauffman1987statemodels]. -/
noncomputable def writhe (D : OrientedLinkDiagram n) : ℤ :=
  let _ := D.regular.finiteDouble.fintype
  CrossingFrame.writhe D.frame

/-- **Crossing signs partition the double points.** The number of positive crossings plus the
number of negative crossings is the crossing count of the regular projection.

Source: derived here. -/
theorem positiveCount_add_negativeCount (D : OrientedLinkDiagram n) :
    D.positiveCount + D.negativeCount = D.link.crossingCount D.regular := by
  let _ := D.regular.finiteDouble.fintype
  exact (CrossingFrame.countSign_add_countSign_neg_one D.frame).trans
    (Nat.card_eq_fintype_card (α := D.link.Crossing)).symm

/-- **Writhe as a signed crossing count.** Writhe is the number of positive crossings minus
the number of negative crossings, as an integer.

Source: derived here. -/
theorem writhe_eq_counts (D : OrientedLinkDiagram n) :
    D.writhe = (D.positiveCount : ℤ) - (D.negativeCount : ℤ) := by
  let _ := D.regular.finiteDouble.fintype
  exact CrossingFrame.writhe_eq_counts D.frame

/-- **Crossingless link diagrams.** If a diagram has no projected double points, its positive
and negative crossing counts and its writhe are all zero.

Source: derived here. -/
theorem counts_eq_zero_of_crossingless (D : OrientedLinkDiagram n)
    (h : D.link.doublePointSet = ∅) : D.positiveCount = 0 ∧ D.negativeCount = 0 ∧ D.writhe = 0 := by
  have hc := D.link.crossingCount_eq_zero_of_doublePointSet_eq_empty D.regular h
  have hsum := D.positiveCount_add_negativeCount.trans hc
  have hp : D.positiveCount = 0 := by omega
  have hn : D.negativeCount = 0 := by omega
  exact ⟨hp, hn, by simp [D.writhe_eq_counts, hp, hn]⟩

end OrientedLinkDiagram

/-- **Orientation of a dart diagram.** Mark each dart as outgoing or incoming. The marking
changes across the paired ends of an edge and across the two ends of a strand at a crossing.
Thus traversing the strand from an outgoing dart leads to an outgoing dart at the next crossing.
Isolated components have no darts and do not affect signs. This adds orientation, not planarity.

Source: derived here. -/
structure DartOrientation (D : DartDiagram) where
  /-- The darts pointing away from each crossing. -/
  outgoing : D.Dart → Bool
  /-- The two ends of an edge point in opposite senses. -/
  oppositeAlongEdge : ∀ d, outgoing (D.pair d) = !(outgoing d)
  /-- A strand has an incoming and an outgoing dart at a crossing. -/
  oppositeAlongStrand : ∀ d, outgoing (D.opposite d) = !(outgoing d)

namespace DartOrientation

variable {D : DartDiagram}

/-- **Dart crossing sign.** In the counterclockwise dart labelling, darts 0 and 1 lie on the
first over and first under rays. The sign is positive when these two rays are both outgoing
or both incoming, and negative otherwise.

Source: derived here from
[L. H. Kauffman, *State models and the Jones polynomial* (§2, p. 399, Fig. 3)]
[kauffman1987statemodels]. -/
@[expose] def crossingSign (O : DartOrientation D) (v : D.Vertex) : ℤ :=
  if O.outgoing (v, 0) = O.outgoing (v, 1) then 1 else -1

/-- **Agreement of dart and tangent signs.** Let $O$ be an orientation of a dart diagram, $v$
one of its crossings, and $X$ an oriented crossing frame with positive determinant (as for
the outward tangents of darts 0 and 1 in the counterclockwise labelling). Then the dart sign
of $O$ at $v$ is the sign of the frame obtained from $X$ by negating its over tangent if dart
0 at $v$ is incoming and its under tangent if dart 1 at $v$ is incoming.

Source: derived here. -/
theorem crossingSign_eq_frame_sign (O : DartOrientation D) (v : D.Vertex)
    (X : CrossingFrame) (hX : 0 < cross2 X.over X.under) :
    O.crossingSign v = (if O.outgoing (v, 1) then
      (if O.outgoing (v, 0) then X else X.reverseOver)
      else (if O.outgoing (v, 0) then X else X.reverseOver).reverseUnder).sign := by
  have h : X.sign = 1 := by simp [CrossingFrame.sign, hX]
  cases ho : O.outgoing (v, 0) <;> cases hu : O.outgoing (v, 1) <;>
    simp [crossingSign, ho, hu, h]

-- Use a fixed positively oriented basis at each crossing. This is a representative of
-- the local sign, rather than a tangent frame extracted from a planar drawing.
private noncomputable def positiveFrame : CrossingFrame :=
  ⟨WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), 1], by norm_num [cross2]⟩

private theorem sign_positiveFrame : positiveFrame.sign = 1 := by
  norm_num [CrossingFrame.sign, positiveFrame, cross2]

private noncomputable def frame (O : DartOrientation D) (v : D.Vertex) : CrossingFrame :=
  if O.crossingSign v = 1 then positiveFrame else positiveFrame.switch

private theorem crossingSign_cases (O : DartOrientation D) (v : D.Vertex) :
    O.crossingSign v = 1 ∨ O.crossingSign v = -1 := by
  unfold crossingSign
  split <;> simp

private theorem frame_sign (O : DartOrientation D) (v : D.Vertex) :
    (O.frame v).sign = O.crossingSign v := by
  rcases O.crossingSign_cases v with h | h <;> simp [frame, h, sign_positiveFrame]

/-- **Reverse an entire dart orientation.** Exchange incoming and outgoing at all darts. The
underlying crossing and edge-pairing data do not change.

Source: derived here. -/
def reverse (O : DartOrientation D) : DartOrientation D where
  outgoing d := !(O.outgoing d)
  oppositeAlongEdge d := by rw [O.oppositeAlongEdge]
  oppositeAlongStrand d := by rw [O.oppositeAlongStrand]

/-- **Dart signs after reversing all orientations.** Exchanging incoming and outgoing at
all darts preserves the sign at every crossing.

Source: derived here. -/
@[simp] theorem crossingSign_reverse (O : DartOrientation D) (v : D.Vertex) :
    O.reverse.crossingSign v = O.crossingSign v := by
  cases ho : O.outgoing (v, 0) <;> cases hu : O.outgoing (v, 1) <;>
    simp [crossingSign, reverse, ho, hu]

private theorem frame_reverse (O : DartOrientation D) (v : D.Vertex) :
    O.reverse.frame v = O.frame v := by
  simp [frame]

/-- **Count crossings of one sign in an oriented dart diagram.** Count the crossing vertices
with the given sign, computed from the incoming and outgoing dart markings.

Source: introduced here. -/
@[expose] def countSign (O : DartOrientation D) (s : ℤ) : ℕ :=
  let _ := D.vertexFintype
  (Finset.univ.filter fun v : D.Vertex => O.crossingSign v = s).card

private theorem countSign_eq_frames (O : DartOrientation D) (s : ℤ) :
    let _ := D.vertexFintype
    O.countSign s = CrossingFrame.countSign O.frame s := by
  classical
  let _ := D.vertexFintype
  simp only [countSign, CrossingFrame.countSign, frame_sign]

/-- **Positive crossing count of an oriented dart diagram.** Count the vertices where the
first over dart and first under dart are both incoming or both outgoing.

Source: introduced here. -/
@[expose] def positiveCount (O : DartOrientation D) : ℕ := O.countSign 1

/-- **Negative crossing count of an oriented dart diagram.** Count the vertices where exactly
one of the first over and first under darts is outgoing.

Source: introduced here. -/
@[expose] def negativeCount (O : DartOrientation D) : ℕ := O.countSign (-1)

/-- **Dart crossing counts partition the vertices.** The positive and negative crossing counts
sum to the number of crossing vertices; isolated components add no crossings.

Source: derived here. -/
theorem positiveCount_add_negativeCount (O : DartOrientation D) :
    O.positiveCount + O.negativeCount = D.crossingCount := by
  let _ := D.vertexFintype
  rw [positiveCount, negativeCount, O.countSign_eq_frames, O.countSign_eq_frames]
  exact CrossingFrame.countSign_add_countSign_neg_one O.frame

/-- **Dart crossing counts after reversing all orientations.** Reversing every incoming and
outgoing marking preserves both sign counts.

Source: derived here. -/
theorem counts_reverse (O : DartOrientation D) :
    O.reverse.positiveCount = O.positiveCount ∧ O.reverse.negativeCount = O.negativeCount := by
  let _ := D.vertexFintype
  have h (s : ℤ) : O.reverse.countSign s = O.countSign s := by
    rw [O.reverse.countSign_eq_frames, O.countSign_eq_frames]
    rw [show O.reverse.frame = O.frame from funext O.frame_reverse]
  exact ⟨h 1, h (-1)⟩

/-- **Writhe of an oriented dart diagram.** Sum the signs of the finitely many crossings.

Source: [L. H. Kauffman, *State models and the Jones polynomial* (§2, p. 399)]
[kauffman1987statemodels]. -/
@[expose] def writhe (O : DartOrientation D) : ℤ :=
  let := D.vertexFintype
  ∑ v : D.Vertex, O.crossingSign v

private theorem writhe_eq_frames (O : DartOrientation D) :
    let _ := D.vertexFintype
    O.writhe = CrossingFrame.writhe O.frame := by
  let _ := D.vertexFintype
  simp only [writhe, CrossingFrame.writhe, frame_sign]

/-- **Dart writhe as the difference of the crossing counts.** Subtract the negative crossing
count from the positive crossing count, using integer subtraction.

Source: derived here. -/
theorem writhe_eq_counts (O : DartOrientation D) :
    O.writhe = (O.positiveCount : ℤ) - (O.negativeCount : ℤ) := by
  let _ := D.vertexFintype
  rw [O.writhe_eq_frames, positiveCount, negativeCount, O.countSign_eq_frames,
    O.countSign_eq_frames]
  exact CrossingFrame.writhe_eq_counts O.frame

/-- **Dart writhe after reversing all orientations.** Reversing the orientation of all
strands preserves the total writhe of the dart diagram.

Source: derived here. -/
@[simp] theorem writhe_reverse (O : DartOrientation D) : O.reverse.writhe = O.writhe := by
  simp [writhe]

/-- **Switch all crossings of a dart diagram.** Relabel each old dart $i$ by $i-1$ modulo
four, transporting edge-pairing with the labels. This keeps the cyclic order and interchanges
which strand is over. Crossings and isolated components are unchanged.

Source: derived here from
[L. H. Kauffman, *State models and the Jones polynomial* (§2, p. 399, Proposition 2.7)]
[kauffman1987statemodels]. -/
@[expose] def switchedDiagram (D : DartDiagram) : DartDiagram where
  Vertex := D.Vertex
  vertexFintype := D.vertexFintype
  vertexDecidableEq := D.vertexDecidableEq
  pair d := let e := D.pair (d.1, d.2 + 1); (e.1, e.2 - 1)
  pair_involutive := by
    rintro ⟨v, i⟩
    simp only [sub_add_cancel, Prod.eta, D.pair_involutive, add_sub_cancel_right]
  pair_ne_self := by
    rintro ⟨v, i⟩ h
    have he := congrArg (fun e : D.Dart => (e.1, e.2 + 1)) h
    apply D.pair_ne_self (v, i + 1)
    simpa only [sub_add_cancel, Prod.eta] using he
  isolated := D.isolated

/-- **Mirror of an oriented dart diagram.** Switch the over/under marking at each crossing;
transport the strand orientations without reversing the oriented components.

Source: derived here. -/
@[expose] def switch (O : DartOrientation D) : DartOrientation (switchedDiagram D) where
  outgoing d := O.outgoing (d.1, d.2 + 1)
  oppositeAlongEdge := by
    rintro ⟨v, i⟩
    change O.outgoing ((D.pair (v, i + 1)).1, (D.pair (v, i + 1)).2 - 1 + 1) = _
    simpa only [sub_add_cancel, Prod.eta] using O.oppositeAlongEdge (v, i + 1)
  oppositeAlongStrand := by
    rintro ⟨v, i⟩
    rw [DartDiagram.opposite_eq]
    change O.outgoing (v, i + 2 + 1) = !(O.outgoing (v, i + 1))
    rw [add_right_comm]
    simpa only [DartDiagram.opposite_eq] using O.oppositeAlongStrand (v, i + 1)

/-- **Dart signs of the mirror.** Switching the over/under marking at each crossing negates
its sign, without reversing the oriented components.

Source: derived here. -/
@[simp] theorem crossingSign_switch (O : DartOrientation D) (v : D.Vertex) :
    O.switch.crossingSign v = -O.crossingSign v := by
  have h : O.outgoing (v, 2) = !(O.outgoing (v, 0)) := by
    simpa only [DartDiagram.opposite_eq, zero_add] using O.oppositeAlongStrand (v, 0)
  unfold crossingSign
  change (if O.outgoing (v, 1) = O.outgoing (v, 2) then (1 : ℤ) else -1) = _
  rw [h]
  cases O.outgoing (v, 0) <;> cases O.outgoing (v, 1) <;> decide

private theorem frame_switch (O : DartOrientation D) (v : D.Vertex) :
    O.switch.frame v = (O.frame v).switch := by
  have hss : positiveFrame.switch.switch = positiveFrame := by
    cases positiveFrame
    rfl
  rcases O.crossingSign_cases v with h | h <;>
    simp [frame, crossingSign_switch (D := D) O, h, hss]

private theorem countSign_switch (O : DartOrientation D) (s : ℤ) :
    O.switch.countSign s = O.countSign (-s) := by
  let _ := D.vertexFintype
  rw [O.switch.countSign_eq_frames, O.countSign_eq_frames]
  change CrossingFrame.countSign (fun v : D.Vertex => O.switch.frame v) s = _
  rw [show (fun v : D.Vertex => O.switch.frame v) = (fun v => (O.frame v).switch) from
    funext O.frame_switch]
  exact CrossingFrame.countSign_switch O.frame s

/-- **Mirror crossing counts of an oriented dart diagram.** Switching all over/under markings
exchanges the positive and negative crossing counts.

Source: derived here. -/
theorem counts_switch (O : DartOrientation D) :
    O.switch.positiveCount = O.negativeCount ∧ O.switch.negativeCount = O.positiveCount :=
  ⟨O.countSign_switch 1, by simpa [positiveCount, negativeCount] using O.countSign_switch (-1)⟩

/-- **Writhe of the mirror dart diagram.** Switching all crossings negates the writhe.

Source: [L. H. Kauffman, *State models and the Jones polynomial* (§2, p. 399,
proof of Proposition 2.7)][kauffman1987statemodels]. -/
@[simp] theorem writhe_switch (O : DartOrientation D) : O.switch.writhe = -O.writhe := by
  let _ := D.vertexFintype
  rw [O.switch.writhe_eq_frames, O.writhe_eq_frames]
  change CrossingFrame.writhe (fun v : D.Vertex => O.switch.frame v) = _
  rw [show (fun v : D.Vertex => O.switch.frame v) = (fun v => (O.frame v).switch) from
    funext O.frame_switch]
  exact CrossingFrame.writhe_switch O.frame

/-- **Orientation along a strand cycle.** In an oriented dart diagram the outgoing marking
is constant on each cycle of the strand traversal permutation.

Source: derived here. -/
theorem outgoing_eq_of_sameCycle (O : DartOrientation D) {d e : D.Dart}
    (h : D.nextPerm.SameCycle d e) : O.outgoing d = O.outgoing e := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, DartDiagram.nextPerm_apply, DartDiagram.next,
      O.oppositeAlongStrand, O.oppositeAlongEdge, Bool.not_not, ← ih]

end DartOrientation

namespace OrientedLinkDiagram

variable {n : ℕ} (D : OrientedLinkDiagram n)

/-- **Visit to a crossing.** In a regular oriented link diagram, a crossing together with a
Boolean specifies its over preimage for `true` and its under preimage for `false`, even when
both visits occur on the same component.

Source: derived here. -/
@[expose] noncomputable def visitPoint (x : D.link.Crossing × Bool) : ParamPoint n :=
  if x.2 then D.link.overPoint D.regular x.1 else D.link.underPoint D.regular x.1

private theorem visitPoint_injective : Function.Injective D.visitPoint := by
  have proj (x : D.link.Crossing × Bool) : D.link.projPoint (D.visitPoint x) = x.1.val := by
    unfold visitPoint
    split
    · exact D.link.projPoint_overPoint D.regular _
    · exact D.link.projPoint_underPoint D.regular _
  rintro ⟨v, b⟩ ⟨w, c⟩ h
  have hvw : v = w := Subtype.ext <| (proj (v, b)).symm.trans
    ((congrArg D.link.projPoint h).trans (proj (w, c)))
  subst w
  cases b <;> cases c
  · rfl
  · exact absurd h (D.link.underPoint_ne_overPoint D.regular v)
  · exact absurd h (D.link.underPoint_ne_overPoint D.regular v).symm
  · rfl

@[instance_reducible] private noncomputable def visitOrder (i : Fin n) :
    LinearOrder {x // (D.visitPoint x).comp = i} :=
  LinearOrder.lift' (fun x => (D.visitPoint x.val).t) <| by
    intro x y ht
    exact Subtype.ext (D.visitPoint_injective (ParamPoint.ext (x.prop.trans y.prop.symm) ht))

-- Sort each component's visits by parameter and rotate their ranks by one. Rotation also
-- works on empty fibres and takes a lone visit back to itself.
private noncomputable def nextVisit : Equiv.Perm (D.link.Crossing × Bool) := by
  letI := D.regular.finiteDouble.fintype
  let comp := fun x => (D.visitPoint x).comp
  refine (Equiv.sigmaFiberEquiv comp).permCongr (Equiv.sigmaCongrRight fun i => ?_)
  letI := D.visitOrder i
  exact (Fintype.orderIsoFinOfCardEq {x // comp x = i} rfl).toEquiv.permCongr (finRotate _)

private theorem no_point_between_rotate {α : Type} [LinearOrder α] {k : ℕ}
    (e : Fin k ≃o α) (a c : α) :
    let b := e.toEquiv.permCongr (finRotate k) a
    ¬ (if a < b then a < c ∧ c < b else a < c ∨ c < b) := by
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨c, rfl⟩ := e.surjective c
  cases k with
  | zero => exact Fin.elim0 a
  | succ k =>
    have he : e.toEquiv.symm (e a) = a := e.symm_apply_apply a
    simp only [Equiv.permCongr_apply, he, OrderIso.coe_toEquiv, OrderIso.lt_iff_lt,
      Fin.lt_def, coe_finRotate, Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega

private theorem nextVisit_spec (x : D.link.Crossing × Bool) :
    let a := D.visitPoint x
    let b := D.visitPoint (D.nextVisit x)
    a.comp = b.comp ∧ ∀ y, (D.visitPoint y).comp = a.comp → ¬ inOpenArc a b (D.visitPoint y) := by
  let _ := D.regular.finiteDouble.fintype
  let _ := D.visitOrder (D.visitPoint x).comp
  let V := {y // (D.visitPoint y).comp = (D.visitPoint x).comp}
  let e := Fintype.orderIsoFinOfCardEq V rfl
  let u : V := ⟨x, rfl⟩
  exact ⟨(e.toEquiv.permCongr (finRotate _) u).prop.symm,
    fun y hy => no_point_between_rotate e u ⟨y, hy⟩⟩

-- Local counterclockwise label ↔ (over, outgoing). Anchor label 0 on the outgoing over ray.
private def localDart (positive : Bool) : Fin 4 ≃ Bool × Bool where
  toFun := ![(true, true), (false, positive), (true, false), (false, !positive)]
  invFun p := if p.1 then (if p.2 then 0 else 2) else (if p.2 = positive then 1 else 3)
  left_inv := by intro i; cases positive <;> fin_cases i <;> rfl
  right_inv := by rintro ⟨b, c⟩; cases positive <;> cases b <;> cases c <;> rfl

private noncomputable def dartLabels :
    D.link.Crossing × Fin 4 ≃ (D.link.Crossing × Bool) × Bool :=
  (Equiv.prodCongrRight fun v => localDart (decide (D.crossingSign v = 1))).trans
    (Equiv.prodAssoc _ _ _).symm

/-- **Edge pairing from a regular projection.** Label the outgoing over ray 0 and count
counterclockwise. From an outgoing dart follow the oriented component to the incoming dart
of its next visit, and from an incoming dart follow the component backwards instead.

Source: derived here. -/
noncomputable def dartPair (d : D.link.Crossing × Fin 4) : D.link.Crossing × Fin 4 :=
  let p := D.dartLabels d
  D.dartLabels.symm ((if p.2 then D.nextVisit p.1 else D.nextVisit.symm p.1), !p.2)

private theorem dartLabels_pair (d : D.link.Crossing × Fin 4) :
    D.dartLabels (D.dartPair d) =
      ((if (D.dartLabels d).2 then D.nextVisit (D.dartLabels d).1
        else D.nextVisit.symm (D.dartLabels d).1), !(D.dartLabels d).2) :=
  D.dartLabels.apply_symm_apply _

/-- **Dart diagram of a regular oriented projection.** Use the double points as vertices.
Label the outgoing over ray 0 and number the remaining rays counterclockwise, so the outgoing
under ray is 1 at a positive crossing and 3 at a negative one. Pair each outgoing ray with the
incoming ray at the next crossing visit in increasing cyclic parameter order on its component.
Count components with no visits separately.

Source: [L. H. Kauffman, *State models and the Jones polynomial*
(§2, p. 399, Fig. 3) (not read; unverified)][kauffman1987statemodels] for the sign convention only.
The dart construction is derived here. -/
@[expose] noncomputable def dartDiagram : DartDiagram where
  Vertex := D.link.Crossing
  vertexFintype := D.regular.finiteDouble.fintype
  vertexDecidableEq := Classical.decEq _
  pair := D.dartPair
  pair_involutive d := by
    apply D.dartLabels.injective
    rw [D.dartLabels_pair, D.dartLabels_pair]
    rcases D.dartLabels d with ⟨x, b⟩
    cases b <;> simp
  pair_ne_self d := by
    intro he
    have h := congrArg Prod.snd (D.dartLabels_pair d)
    rw [he] at h
    exact (Bool.eq_not_self _).mp h
  isolated := Nat.card {i : Fin n // ∀ x, (D.visitPoint x).comp ≠ i}

/-- **Dart orientation induced by a regular projection.** At each crossing of an oriented
link diagram mark the rays pointing along the two projected velocities as outgoing.

Source: derived here. -/
noncomputable def dartOrientation : DartOrientation D.dartDiagram where
  outgoing d := (D.dartLabels d).2
  oppositeAlongEdge d := congrArg Prod.snd (D.dartLabels_pair d)
  oppositeAlongStrand := by
    rintro ⟨v, i⟩
    rw [DartDiagram.opposite_eq]
    change (localDart (decide (D.crossingSign v = 1)) (i + 2)).2 =
      !(localDart (decide (D.crossingSign v = 1)) i).2
    cases decide (D.crossingSign v = 1) <;> fin_cases i <;> rfl

/-- **An edge joins consecutive visits.** In the dart diagram of an oriented regular projection,
let a dart be outgoing. Its visit and that of its paired dart are on the same component, and
no crossing preimage on that component lies in the open forward parameter arc between them.
For a single visit, this arc is the whole parameter circle except that visit.

Source: derived here. -/
theorem dartPair_consecutive (d : D.dartDiagram.Dart) (h : D.dartOrientation.outgoing d) :
    let e := D.dartDiagram.pair d
    let a := D.visitPoint (d.1, D.dartDiagram.isOver d)
    let b := D.visitPoint (e.1, D.dartDiagram.isOver e)
    a.comp = b.comp ∧ ∀ c, D.link.IsCrossingPreimage c → c.comp = a.comp → ¬ inOpenArc a b c := by
  have decode (u : D.dartDiagram.Dart) :
      ((u.1, D.dartDiagram.isOver u) : D.link.Crossing × Bool) = (D.dartLabels u).1 := by
    rcases u with ⟨v, i⟩
    fin_cases i <;> rfl
  change (D.dartLabels d).2 = true at h
  dsimp only
  rw [decode, decode, show D.dartDiagram.pair d = D.dartPair d from rfl, D.dartLabels_pair d]
  simp only [h, ↓reduceIte]
  obtain ⟨hc, harc⟩ := D.nextVisit_spec (D.dartLabels d).1
  refine ⟨hc, fun c hpre => ?_⟩
  let v : D.link.Crossing := ⟨D.link.projPoint c, hpre⟩
  rcases D.link.eq_overPoint_or_eq_underPoint_of_projPoint_eq D.regular v c rfl with ho | hu
  · rw [ho]
    exact harc (v, true)
  · rw [hu]
    exact harc (v, false)

/-- **Agreement of the two crossing signs.** The sign computed from the induced dart
orientation at each double point is the determinant sign of the projected tangents.

Source: derived here. -/
theorem dartOrientation_crossingSign (v : D.link.Crossing) :
    D.dartOrientation.crossingSign v = D.crossingSign v := by
  change (if true = decide (D.crossingSign v = 1) then (1 : ℤ) else -1) = _
  rcases D.crossingSign_cases v with h | h <;> simp [h]

/-- **Agreement of crossing counts and writhe.** For an oriented link diagram the induced
dart orientation has the same positive count, negative count and writhe as its regular
projection, including when there are no crossings.

Source: derived here. -/
theorem dartOrientation_counts_writhe :
    D.dartOrientation.positiveCount = D.positiveCount ∧
    D.dartOrientation.negativeCount = D.negativeCount ∧ D.dartOrientation.writhe = D.writhe := by
  let _ := D.regular.finiteDouble.fintype
  have counts (s : ℤ) : D.dartOrientation.countSign s = CrossingFrame.countSign D.frame s := by
    have he : D.dartOrientation.crossingSign = D.crossingSign :=
      funext D.dartOrientation_crossingSign
    unfold DartOrientation.countSign CrossingFrame.countSign
    rw [he]
    rfl
  have hp : D.dartOrientation.positiveCount = D.positiveCount := counts 1
  have hn : D.dartOrientation.negativeCount = D.negativeCount := counts (-1)
  exact ⟨hp, hn, by rw [D.dartOrientation.writhe_eq_counts, hp, hn, D.writhe_eq_counts]⟩

end OrientedLinkDiagram

end MathlibExt.Topology.Knot
