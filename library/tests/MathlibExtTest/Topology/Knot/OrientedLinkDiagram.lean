/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Topology.Knot.OrientedLinkDiagram
import Mathlib.Tactic.NormNum

open MathlibExt.Topology.Knot MathlibExt.Topology.Knot.RegularProjection
open MathlibExt.Topology.Knot.Euclidean
open SimpleGraph.PolygonalDrawing.Drawing (cross2)

namespace MathlibExtTest.Topology.Knot.OrientedLinkDiagram

-- The two oriented diagonals from the page's local convention, in an x-right, y-up plane.
private noncomputable def rising : R2 := WithLp.toLp 2 ![(1 : ℝ), 1]
private noncomputable def leftRising : R2 := WithLp.toLp 2 ![(-1 : ℝ), 1]
private noncomputable def rightFalling : R2 := WithLp.toLp 2 ![(1 : ℝ), -1]

private noncomputable def positive : CrossingFrame :=
  ⟨rising, leftRising, by norm_num [cross2, rising, leftRising]⟩

private noncomputable def negative : CrossingFrame :=
  ⟨rising, rightFalling, by norm_num [cross2, rising, rightFalling]⟩

example : positive.sign = 1 := by
  norm_num [CrossingFrame.sign, positive, cross2, rising, leftRising]

example : negative.sign = -1 := by
  norm_num [CrossingFrame.sign, negative, cross2, rising, rightFalling]

-- Local crossing-frame data of a three-crossing positive trefoil diagram. No smooth
-- parametrization or knot-type recognition for these three frames is asserted.
private noncomputable def trefoilFrames (_ : Fin 3) : CrossingFrame := positive

private lemma trefoil_writhe : CrossingFrame.writhe trefoilFrames = 3 := by
  norm_num [CrossingFrame.writhe, CrossingFrame.sign, trefoilFrames, positive, cross2,
    rising, leftRising]

example : CrossingFrame.writhe trefoilFrames = 3 := trefoil_writhe

example : CrossingFrame.writhe (fun i => (trefoilFrames i).switch) = -3 := by
  rw [CrossingFrame.writhe_switch, trefoil_writhe]

-- The empty smooth link has a regular projection with no crossings.
private def emptyLink : ParametrizedLink 0 where
  component i := Fin.elim0 i
  pairwiseDisjoint := by
    intro i
    exact Fin.elim0 i

private lemma emptyDouble : emptyLink.doublePointSet = ∅ := by
  ext p
  constructor
  · rintro ⟨a, _, _, _, _⟩
    exact Fin.elim0 a.comp
  · simp

private def emptyDiagram : MathlibExt.Topology.Knot.OrientedLinkDiagram 0 where
  link := emptyLink
  regular := {
    cuspFree := fun a => Fin.elim0 a.comp
    finiteDouble := emptyDouble ▸ Set.finite_empty
    noTriple := fun a => Fin.elim0 a.comp
    transverse := fun a => Fin.elim0 a.comp }

example : emptyDiagram.positiveCount = 0 ∧ emptyDiagram.negativeCount = 0 ∧
    emptyDiagram.writhe = 0 :=
  emptyDiagram.counts_eq_zero_of_crossingless emptyDouble

-- Crossingless components have no darts but must not disappear from the representation.
example {n : ℕ} (D : MathlibExt.Topology.Knot.OrientedLinkDiagram n)
    (h : D.link.doublePointSet = ∅) : D.dartDiagram.isolated = n := by
  have : IsEmpty D.link.Crossing := Set.isEmpty_coe_sort.mpr h
  simp [OrientedLinkDiagram.dartDiagram]

example : emptyDiagram.dartOrientation.writhe = 0 :=
  emptyDiagram.dartOrientation_counts_writhe.2.2.trans
    (emptyDiagram.counts_eq_zero_of_crossingless emptyDouble).2.2

-- Test the local labels in both cyclic orders, not just their contribution to the sum.
example {n : ℕ} (D : MathlibExt.Topology.Knot.OrientedLinkDiagram n) (v : D.link.Crossing) :
    D.dartOrientation.outgoing (v, 0) = true ∧
    D.dartOrientation.outgoing (v, 2) = false ∧
    D.dartOrientation.outgoing (v, 1) = decide (D.crossingSign v = 1) ∧
    D.dartOrientation.outgoing (v, 3) = decide (D.crossingSign v = -1) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change (!decide (D.crossingSign v = 1)) = _
  rcases D.crossingSign_cases v with h | h <;> simp [h]

-- Transport the reversal and mirror laws back to the smooth diagram's invariants.
example {n : ℕ} (D : MathlibExt.Topology.Knot.OrientedLinkDiagram n) (v : D.link.Crossing) :
    D.dartOrientation.reverse.crossingSign v = D.crossingSign v ∧
    D.dartOrientation.reverse.writhe = D.writhe ∧
    D.dartOrientation.switch.crossingSign v = -D.crossingSign v ∧
    D.dartOrientation.switch.positiveCount = D.negativeCount ∧
    D.dartOrientation.switch.negativeCount = D.positiveCount ∧
    D.dartOrientation.switch.writhe = -D.writhe := by
  obtain ⟨hp, hn, hw⟩ := D.dartOrientation_counts_writhe
  obtain ⟨hp', hn'⟩ := D.dartOrientation.counts_switch
  rw [D.dartOrientation.crossingSign_reverse v, D.dartOrientation.writhe_reverse,
    D.dartOrientation.crossingSign_switch v, D.dartOrientation_crossingSign v,
    D.dartOrientation.writhe_switch, hp', hn', hp, hn, hw]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Normalized darts of the alternating three-crossing trefoil shadow (Kauffman §2, Fig. 4).
-- From either outgoing dart at vertex i, the next crossing is i+1 on the opposite strand.
private def trefoilPair (d : Fin 3 × Fin 4) : Fin 3 × Fin 4 :=
  (if d.2.val < 2 then d.1 + 1 else d.1 - 1, 3 - d.2)

private def trefoilDarts : DartDiagram where
  Vertex := Fin 3
  pair := trefoilPair
  pair_involutive := by decide
  pair_ne_self := by decide
  isolated := 0

private def trefoilOrientation : DartOrientation trefoilDarts where
  outgoing d := decide (d.2.val < 2)
  oppositeAlongEdge := by decide
  oppositeAlongStrand := by decide

example : trefoilDarts.crossingCount = 3 := by decide

example : trefoilDarts.IsAlternating := by decide

-- All six outgoing darts are on one traversal, not three independent crossing frames.
example : List.Nodup ((List.finRange 6).map fun k =>
    (trefoilDarts.nextPerm ^ k.val) ((0 : Fin 3), 0)) := by decide

example : trefoilOrientation.writhe = 3 := by decide

example : trefoilOrientation.reverse.writhe = 3 := by
  rw [DartOrientation.writhe_reverse]
  decide

example : trefoilOrientation.switch.writhe = -3 := by decide

example : trefoilOrientation.positiveCount = 3 ∧ trefoilOrientation.negativeCount = 0 := by
  decide

example : trefoilOrientation.switch.positiveCount = 0 ∧
    trefoilOrientation.switch.negativeCount = 3 := by
  obtain ⟨hp, hn⟩ := trefoilOrientation.counts_switch
  rw [hp, hn]
  decide

example : trefoilOrientation.reverse.positiveCount = 3 ∧
    trefoilOrientation.reverse.negativeCount = 0 := by
  obtain ⟨hp, hn⟩ := trefoilOrientation.counts_reverse
  rw [hp, hn]
  decide

private noncomputable def mixedFrames (i : Fin 3) : CrossingFrame :=
  if i = 0 then negative else positive

private theorem mixedFrames_negative : CrossingFrame.countSign mixedFrames (-1) = 1 := by
  simp only [CrossingFrame.countSign, Finset.card_filter, Fin.sum_univ_succ]
  norm_num [mixedFrames, CrossingFrame.sign, positive, negative, cross2,
    rising, leftRising, rightFalling]

example : CrossingFrame.countSign (fun i => (mixedFrames i).switch) 1 = 1 := by
  rw [CrossingFrame.countSign_switch]
  exact mixedFrames_negative

end MathlibExtTest.Topology.Knot.OrientedLinkDiagram
