/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.PreferentialAttachment
import Mathlib.Tactic.NormNum

/-!
# Tests of the LCD preferential-attachment law

With two initial loops and two new edges, the ordered histories old–new and new–old
have different masses even though they give the same unordered multigraph.
-/

namespace PreferentialAttachmentTest

open MathlibExt.GraphTheory.BarabasiAlbertWanted Finset

private def initial : PASnapshot 2 1 := (fun _ ↦ 0, fun _ ↦ 0)
private def old : Fin 2 := paVertEmbed (t := 0) 0
private def newV : Fin 2 := Fin.last 1
private abbrev h₀ : Fin 0 → Fin 2 := Fin.elim0
private def first (u : Fin 2) : Fin 1 → Fin 2 := Fin.snoc h₀ u
private def choices (u v : Fin 2) : Fin 2 → Fin 2 := Fin.snoc (first u) v
private def graph (u v : Fin 2) : PASnapshot 2 2 :=
  (fun e ↦ if e.val < 2 then old else newV,
   fun e ↦ if e.val < 2 then old else if e.val = 2 then u else v)

private theorem start_degree : paDegree initial 0 = 4 := by
  simp [paDegree, EndpointMapMultigraph.degreeWithin, initial]

private theorem graph_mass (u v : Fin 2) :
    (barabasiAlbert 2 (by decide)).val 1 (graph u v) = paTargetHistory initial 2 (choices u v) := by
  have extn : IsExtension (m := 2) (t := 0) initial (graph u v) := by
    intro i; have h : i.val < 2 := i.isLt
    change (if i.val < 2 then old else newV) = old ∧ (if i.val < 2 then old else _) = old
    simp only [ite_eq_left h, and_self]
  have dir : NewEdgesOriented (m := 2) (t := 0) (graph u v) := by
    intro k
    change (if 2 + k.val < 2 then old else newV) = newV
    rw [ite_eq_right (by omega)]
  have targets : (fun r : Fin 2 ↦ (graph u v).2 (paNewEdge (t := 0) r)) = choices u v := by
    funext r; refine Fin.cases ?_ (fun r ↦ ?_) r
    · rfl
    · obtain rfl : r = 0 := Subsingleton.elim _ _; rfl
  have h := (paTargetHistory_transition (by decide : 1 ≤ 2) initial).2 _ extn dir
  change (barabasiAlbert 2 _).val 1 (graph u v) = _ at h
  rw [h, targets, (barabasiAlbert 2 (by decide)).property.1]; simp [initial]

private theorem two_edges (u v : Fin 2) :
    ((barabasiAlbert 2 (by decide)).val 1 (graph u v)).toReal =
      (paNextTarget initial h₀ u).toReal * (paNextTarget initial (first u) v).toReal := by
  have h := (paTargetHistory_transition (by decide : 1 ≤ 2) initial).1
  have zero : paTargetHistory initial 0 h₀ = 1 := by
    have eq := (paTargetHistory initial 0).tsum_coe
    rw [tsum_eq_single h₀ (fun y ne ↦ (ne (Subsingleton.elim y h₀)).elim)] at eq
    exact eq
  rw [graph_mass, choices, h, first, h, zero, one_mul, ENNReal.toReal_mul]

-- The two probabilities with one old and one new target differ by a factor of two.
example : ((barabasiAlbert 2 (by decide)).val 1 (graph old newV)).toReal = 8 / 35 ∧
    ((barabasiAlbert 2 (by decide)).val 1 (graph newV old)).toReal = 4 / 35 ∧
    ((barabasiAlbert 2 (by decide)).val 1 (graph old old)).toReal = 4 / 7 ∧
    ((barabasiAlbert 2 (by decide)).val 1 (graph newV newV)).toReal = 3 / 35 := by
  have initOld := (paNextTarget_weights initial h₀).1 0
  have initNew := (paNextTarget_weights initial h₀).2
  have nextOld (u : Fin 2) := (paNextTarget_weights initial (first u)).1 0
  have nextNew (u : Fin 2) := (paNextTarget_weights initial (first u)).2
  simp only [two_edges, old, newV, initOld, initNew, nextOld, nextNew, start_degree,
    ENNReal.toReal_div, ENNReal.toReal_natCast]
  norm_num [first, h₀, Fin.snoc, Finset.card_filter, paVertEmbed, Fin.sum_univ_one]
  rw [ite_eq_left (by decide)]; norm_num

-- The finite expectation after both new edges is 4(1+1/5)(1+1/7), not 4+2(4/5).
example : (∑ a : Fin 2 → Fin 2, (paTargetHistory initial 2 a).toReal *
      ((paDegree initial 0 : ℝ) + (univ.filter (fun i ↦ a i = old)).card)) = 192 / 35 := by
  unfold old; rw [paTargetHistory_mean_old_degree initial 0 2, start_degree]
  norm_num [prod_range_succ]

-- Neither a backwards new edge nor redirecting an old edge to the newborn is allowed.
example : (barabasiAlbert 2 (by decide)).val 1 ((fun _ ↦ old), fun _ ↦ old) = 0 := by
  apply (barabasiAlbert 2 (by decide)).property.2.2 0; right
  intro yes; have h := congrArg Fin.val (yes 0); contradiction

example : (barabasiAlbert 2 (by decide)).val 1 ((fun _ ↦ newV), fun _ ↦ old) = 0 := by
  apply (barabasiAlbert 2 (by decide)).property.2.2 0; left
  rintro ⟨s, extn⟩; have h := congrArg Fin.val (extn 0).1
  change 1 = (s.1 0).val at h; have := (s.1 0).isLt; omega

-- With one edge per new vertex the exact graph-law mean after two arrivals is 16/5.
example : ((barabasiAlbert 1 (by decide)).val 2).expect (fun s ↦ (paDegree s 0 : ℝ)) = 16 / 5 := by
  rw [barabasiAlbert_mean_seed_degree]; norm_num [prod_range_succ]

-- An isolated old vertex has no attraction without previous hits, unlike the newborn.
example (s : PASnapshot 1 2) (v : Fin 2) (isolated : paDegree s v = 0) :
    paNextTarget s (Fin.elim0 : Fin 0 → Fin 3) (paVertEmbed v) = 0 := by
  rw [(paNextTarget_weights s _).1 v]; simp [isolated]

end PreferentialAttachmentTest
