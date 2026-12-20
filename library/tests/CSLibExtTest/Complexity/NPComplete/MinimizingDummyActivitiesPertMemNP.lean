/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimizingDummyActivitiesPertMemNP

/-!
# Sparse PERT instances

With no precedence arcs the task count can be arbitrarily large compared with the arc list.
The verifier must admit a short witness even then, and reject a repeated precedence.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimizingDummyActivitiesPertMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimizingDummyActivitiesPert
open Relation

private def isolated (n : ℕ) : MinimizingDummyActivitiesInstance := (n, [], 1)

private theorem isolated_yes {n : ℕ} (hn : 0 < n) :
    minimizingDummyActivitiesDec (bitEncode (isolated n)) = true := by
  simp only [minimizingDummyActivitiesDec, bitDecode_bitEncode, decide_eq_true_eq]
  have noPath (u v) (p : TransGen (Graph (isolated n)).Adj u v) : False := by
    obtain ⟨w, e, -⟩ := TransGen.head'_iff.mp p
    exact List.not_mem_nil e
  let l (u : Fin n) := Fin.castAdd n u
  let r (u : Fin n) := Fin.natAdd n u
  let A := Finset.univ.image (fun u => (l u, r u))
  have edge (x y) (e : (x, y) ∈ A) : x.val < n ∧ n ≤ y.val := by
    obtain ⟨u, -, eq⟩ := Finset.mem_image.mp e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨u.isLt, Nat.le_add_right _ _⟩
  have path (x y) (p : TransGen (fun a b => (a, b) ∈ A) x y) : x.val < n ∧ n ≤ y.val := by
    obtain ⟨a, e, -⟩ := TransGen.head'_iff.mp p
    obtain ⟨b, -, f⟩ := TransGen.tail'_iff.mp p
    exact ⟨(edge _ _ e).1, (edge _ _ f).2⟩
  refine ⟨⟨List.nodup_nil, fun _ e => (List.not_mem_nil e).elim, fun v => noPath v v,
    Nat.one_pos, hn⟩, n + n, l, r, A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine Fin.addCases (fun u => ⟨u, Or.inl rfl⟩) (fun u => ⟨u, Or.inr rfl⟩) x
  · exact fun u => Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
  · exact fun _ _ h => Fin.ext (congrArg (@Fin.val (n + n)) (Prod.mk.inj h).1)
  · exact Finset.card_image_le.trans (by simp [isolated])
  · intro x p
    exact (not_lt.mpr (path _ _ p).2) (path _ _ p).1
  · intro u v
    refine iff_of_false (fun p => ?_) (noPath _ _)
    have h : n ≤ (r u).val := Nat.le_add_right _ _
    rcases reflTransGen_iff_eq_or_transGen.mp p with eq | q
    · rw [← eq] at h
      exact (not_lt.mpr h) v.isLt
    · exact (not_lt.mpr h) (path _ _ q).1

private def repeated : MinimizingDummyActivitiesInstance := (2, [(0, 1), (0, 1)], 1)

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∀ n > 0, ∃ w : List Bool, w.length ≤ p.eval (bitEncode (isolated n)).length ∧
      v (bitEncode (isolated n), w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode repeated).length ∧
      v (bitEncode repeated, w) = true := by
  obtain ⟨p, v, hv, spec⟩ := minimizingDummyActivities_mem_NP
  refine ⟨p, v, hv, fun _ hn => (spec _).1 (isolated_yes hn), ?_⟩
  rw [← spec]
  have h : ¬ WellFormed repeated := fun hw => (by decide : ¬ repeated.2.1.Nodup) hw.1
  simp [minimizingDummyActivitiesDec, bitDecode_bitEncode, h]

end CSLibExtTest.Complexity.NPComplete.MinimizingDummyActivitiesPertMemNP
