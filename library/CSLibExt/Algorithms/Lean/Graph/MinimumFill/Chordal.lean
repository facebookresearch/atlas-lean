/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MinimumFill

/-!
# Chordal competitors need not supply the solver's order

A chordal augmentation has some perfect ordering in the existing `SimpleGraph` API. Read
that equivalence as an original-ID list and use it as a competitor. This yields a lower
bound on the number of added edges for any chordal completion whatsoever, not just the
greedy closure of the selected list. Zero optimum recovers ordinary chordal recognition.
-/

public section
namespace Cslib.Algorithms.Lean.MinimumFill
open Finset MetaMathlibExt.Complexity.NPComplete.MinimumFillIn
variable {n : ℕ}

/-- **Every existing chordal graph has a full original-ID list satisfying the later
neighbor clique test.** This direction takes an arbitrary perfect ordering, not an
ordering extracted from the subset table.

Source: repository `SimpleGraph.isPerfectEliminationOrder_iff` and enumeration by `List.ofFn`. -/
theorem order_of_chordal {G : SimpleGraph (Fin n)} (h : G.IsChordal) :
    ∃ l : List (Fin n), l.Perm (List.finRange n) ∧ Perfect G.Adj l := by
  obtain ⟨d,e,perfect⟩ := SimpleGraph.isChordal_iff_exists_perfectEliminationOrder.mp h
  let l := List.ofFn e
  have nd : l.Nodup := List.nodup_ofFn_ofInjective e.injective
  have all : l.toFinset = univ := by ext x; simp [l,List.mem_ofFn,e.surjective x]
  refine ⟨l,lists_univ.mp ⟨nd,all⟩,(perfect_iff G.Adj l nd).mpr ?_⟩
  have idx (x : Fin d) : l.idxOf (e x) = x.val := by
    let k : Fin l.length := ⟨x.val,by simp [l]⟩
    have out : l.get k = e x := by simp [l,k]
    rw [← out]; exact List.get_idxOf nd k
  rintro v _ a _ b _ diff va vb
  obtain ⟨x,rfl⟩ := e.surjective v; obtain ⟨y,rfl⟩ := e.surjective a
  obtain ⟨z,rfl⟩ := e.surjective b
  rw [idx,idx] at va vb; exact SimpleGraph.isPerfectEliminationOrder_iff.mp perfect va vb
    (fun eq => diff (congrArg e eq))

/-- **The solver's count is a global lower bound for every chordal augmentation,**
including those produced by methods unrelated to elimination ordering.

Source: perfect-order characterization of chordality and unrestricted DP optimality. -/
theorem le_any_chordal (i : MinimumFillInInstance) (D : List (ℕ × ℕ))
    (h : (GraphAug i D).IsChordal) :
    (solve i).1 ≤ D.length := by
  obtain ⟨q,qp,ok⟩ := order_of_chordal h; exact (solve_spec i).2.2.2.2.2.2 D q qp ok

/-- **Minimum fill is zero iff the original unaugmented graph is chordal.** A positive
minimum is therefore not merely evidence that one proposed vertex ordering failed.

Source: global lower bound and attainment in the unchanged `SimpleGraph.IsChordal` predicate. -/
theorem zero_iff (i : MinimumFillInInstance) : (solve i).1 = 0 ↔ (GraphAug i []).IsChordal := by
  obtain ⟨_,_,len,_,_,chord,_⟩ := solve_spec i; constructor
  · intro zero; have empty := List.length_eq_zero_iff.mp (len.trans zero); rwa [empty] at chord
  · intro ready; exact Nat.eq_zero_of_le_zero (le_any_chordal i [] ready)

end Cslib.Algorithms.Lean.MinimumFill
