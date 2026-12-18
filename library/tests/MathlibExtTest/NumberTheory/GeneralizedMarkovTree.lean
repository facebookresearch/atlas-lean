/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GeneralizedMarkovTreeComputation
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovTree

open MetaMathlibExt

-- The first two moves from (1, 2, 1) both make 5, but retain opposite endpoints.
private theorem classical_right : genMarkovTree 0 [true] = (2, 5, 1) := by
  rw [show [true] = [] ++ [true] by rfl, genMarkovTree_append_singleton, genMarkovTree_nil,
    genMarkovVieta_true]
  norm_num

example : genMarkovTree 1 [false] = (1, 13, 3) := by
  rw [show [false] = [] ++ [false] by rfl, genMarkovTree_append_singleton, genMarkovTree_nil,
    genMarkovVieta_false]
  norm_num

-- Check the equation and positivity independently of the tree theorem.
private theorem classical_root_markov : IsGenMarkovTriple 0 1 2 1 := by
  rw [isGenMarkovTriple_iff]
  norm_num

example : IsGenMarkovTriple 0 (genMarkovTree 0 []).1 (genMarkovTree 0 []).2.1
    (genMarkovTree 0 []).2.2 := by
  rw [genMarkovTree_nil]
  exact classical_root_markov

example : IsGenMarkovTriple 0 (genMarkovTree 0 [false]).1 (genMarkovTree 0 [false]).2.1
    (genMarkovTree 0 [false]).2.2 := by
  have hleft : genMarkovTree 0 [false] = (1, 5, 2) := by
    rw [show [false] = [] ++ [false] by rfl, genMarkovTree_append_singleton, genMarkovTree_nil,
      genMarkovVieta_false]
    norm_num
  rw [hleft, isGenMarkovTriple_iff]
  norm_num

example : IsGenMarkovTriple 0 (genMarkovTree 0 [true]).1 (genMarkovTree 0 [true]).2.1
    (genMarkovTree 0 [true]).2.2 := by
  rw [classical_right, isGenMarkovTriple_iff]
  norm_num

-- In the classical tree a jump divides a sum of squares by an endpoint smaller than the middle.
private theorem lt_classical_jump {a b c : ℕ} (hc : 0 < c) (hcb : c < b) :
    b < (a ^ 2 + b ^ 2) / c := by
  apply (Nat.le_div_iff_mul_le hc).2
  nlinarith only [Nat.mul_le_mul_left b (Nat.succ_le_of_lt hcb), hcb, Nat.zero_le (a ^ 2)]

-- This uses only the public computation equations, not validity or uniqueness of tree vertices.
private theorem classical_middle_bound (w : List Bool) :
    let t := genMarkovTree 0 w
    (0 < t.1 ∧ t.1 < t.2.1) ∧ (0 < t.2.2 ∧ t.2.2 < t.2.1) := by
  induction w using List.reverseRecOn with
  | nil => rw [genMarkovTree_nil]; decide
  | append_singleton w dir ih =>
    rw [genMarkovTree_append_singleton]
    generalize genMarkovTree 0 w = t at ih ⊢
    obtain ⟨a, b, c⟩ := t
    obtain ⟨⟨ha, hab⟩, ⟨hc, hcb⟩⟩ := ih
    have hb := ha.trans hab
    cases dir with
    | false =>
      rw [genMarkovVieta_false]
      have h := lt_classical_jump (a := a) hc hcb
      simpa using And.intro (And.intro ha (hab.trans h)) (And.intro hb h)
    | true =>
      rw [genMarkovVieta_true]
      have h := lt_classical_jump (a := c) ha hab
      simpa [add_comm] using And.intro (And.intro hb h) (And.intro hc (hcb.trans h))

-- The root has exactly one path, independently of the theorem under test.
private theorem classical_root_unique : ∃! w, genMarkovTree 0 w = (1, 2, 1) := by
  refine ⟨[], genMarkovTree_nil 0, ?_⟩
  intro w hw
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w dir _ =>
    rw [genMarkovTree_append_singleton] at hw
    have h := classical_middle_bound w
    generalize genMarkovTree 0 w = t at h hw
    obtain ⟨a, b, c⟩ := t
    cases dir with
    | false =>
      rw [genMarkovVieta_false] at hw
      simp only [Prod.mk.injEq] at hw
      exact ((Nat.ne_of_lt h.1.2) (hw.1.trans hw.2.2.symm)).elim
    | true =>
      rw [genMarkovVieta_true] at hw
      simp only [Prod.mk.injEq] at hw
      exact ((Nat.ne_of_lt h.2.2) (hw.2.2.trans hw.1.symm)).elim

-- A client can recover the path of a certified triple without supplying a path witness.
example : ∃! w, genMarkovTree 0 w = (2, 5, 1) := by
  have h : IsGenMarkovTriple 0 2 5 1 := by
    rw [isGenMarkovTriple_iff]
    norm_num
  exact (genMarkovTree_isGenMarkovTriple_and_once 0).2 2 5 1 h (by decide) (by decide)

-- Compute the wide branches directly from the root and the Vieta steps.
private theorem classical_wide_child (d : Bool) : wideGenMarkovTree 0 [d] = (1, 2, 1) := by
  rw [show [d] = [] ++ [d] by rfl, wideGenMarkovTree_append_singleton, wideGenMarkovTree_nil]
  cases d
  · rw [genMarkovVieta_false]
    decide
  · rw [genMarkovVieta_true]
    decide

private theorem classical_wide_grandchild (d : Bool) :
    wideGenMarkovTree 0 [d, false] = (1, 5, 2) := by
  rw [show [d, false] = [d] ++ [false] by rfl, wideGenMarkovTree_append_singleton,
    classical_wide_child, genMarkovVieta_false]
  decide

example : IsGenMarkovTriple 0 (wideGenMarkovTree 0 []).1 (wideGenMarkovTree 0 []).2.1
    (wideGenMarkovTree 0 []).2.2 := by
  rw [wideGenMarkovTree_nil, isGenMarkovTriple_iff]
  decide

example (d : Bool) : IsGenMarkovTriple 0 (wideGenMarkovTree 0 [d, false]).1
    (wideGenMarkovTree 0 [d, false]).2.1 (wideGenMarkovTree 0 [d, false]).2.2 := by
  rw [classical_wide_grandchild, isGenMarkovTriple_iff]
  decide

-- The independent narrow-root check also excludes all other paths in either wide branch.
example (d : Bool) : ∃! w, wideGenMarkovTree 0 (d :: w) = (1, 2, 1) := by
  refine ⟨[], classical_wide_child d, ?_⟩
  obtain ⟨v, _, hv⟩ := classical_root_unique
  intro w hw
  rw [wideGenMarkovTree_cons] at hw
  exact (hv w hw).trans (hv [] (genMarkovTree_nil 0)).symm

-- The wide-tree theorem certifies the computed suffix on both sides of the root.
example (u v : List Bool) (hu : wideGenMarkovTree 0 (false :: u) = (1, 5, 2))
    (hv : wideGenMarkovTree 0 (true :: v) = (1, 5, 2)) : u = [false] ∧ v = [false] := by
  have ht : IsGenMarkovTriple 0 1 5 2 := by
    rw [isGenMarkovTriple_iff]
    decide
  obtain ⟨⟨l, _, hl⟩, ⟨r, _, hr⟩⟩ :=
    (wideGenMarkovTree_isGenMarkovTriple_and_twice 0).2 1 5 2 ht (by decide) (by decide)
  exact ⟨(hl u hu).trans (hl [false] (classical_wide_grandchild false)).symm,
    (hr v hv).trans (hr [false] (classical_wide_grandchild true)).symm⟩

end MathlibExtTest.NumberTheory.GeneralizedMarkovTree
