/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-! # Confluence of predetermined batches of writes -/

@[expose] public section
namespace BatchWrites

/-- **Return the last value assigned to an address by a fixed chronological batch.**
Earlier writes to the same cell are irrelevant once a later value is present. No result
means this batch leaves that address untouched.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, machine configurations and cell writes, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This extracts the
effect on one tape cell for a prescribed sequence of writes. -/
def lastAt {I A : Type*} [DecidableEq I] (i : I) : List (I × A) → Option A
  | [] => none | (j,a)::rest => (lastAt i rest).or (if j=i then some a else none)

/-- **Run batches in order on the initial tape, retaining every batch's internal order.**
The observer may choose any address. The start value for that address survives exactly
when no batch writes to it; intermediate tape states are not compared.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, machine configurations and cell writes, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This models only
the write portion of tape behavior for fixed batch schedules. -/
def run {I A : Type*} [DecidableEq I] (s : List (List (I × A))) (tape : I → A) (i : I) :=
  s.foldl (fun old b => (lastAt i b).getD old) (tape i)

/-- **All batch orders agree exactly when final writes agree at every shared address.**
The criterion involves only last writes within each batch, so different intermediate
values in a batch need not agree with anything. In the necessity argument, placing one
chosen batch last exposes its value regardless of what all other batches did earlier.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, machine configurations and cell writes, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
cell assignment semantics. This permutation criterion is for externally fixed writes, not for
rescheduling arbitrary adaptive machine steps. -/
theorem confluence {I A : Type*} [DecidableEq I]
    (s : List (List (I × A))) (tape : I → A) :
    (∀ p, p.Perm s → run p tape=run s tape) ↔
    ∀ b ∈ s, ∀ c ∈ s, ∀ i x y, lastAt i b=some x → lastAt i c=some y → x=y := by
  classical
  have final (b) (m : b ∈ s) : (s.erase b++[b]).Perm s := by
    exact (List.perm_append_singleton ..).trans (List.perm_cons_erase m).symm
  constructor
  · intro ord b hb c hc i x y ex ey
    have eq := congrFun ((ord _ (final b hb)).trans (ord _ (final c hc)).symm) i
    simpa [run,List.foldl_append,ex,ey] using eq
  · intro consistent p perm; funext i
    by_cases touched : ∃ b ∈ s, ∃ v, lastAt i b=some v
    · obtain ⟨b,hb,v,ev⟩ := touched
      have law (l : List (List (I × A))) (sub : l ⊆ s) (z : A) :
          l.foldl (fun old t => (lastAt i t).getD old) z=
            if l.any (fun t => (lastAt i t).isSome) then v else z := by
        induction l generalizing z with
        | nil => simp
        | cons c l ih => have cs := sub List.mem_cons_self; have subset := List.cons_subset.mp sub
                         cases ec : lastAt i c with
                         | none => simp [ih subset.2,ec]
                         | some w => have eq := consistent b hb c cs i v w ev ec
                                     subst w; simp [ih subset.2,ec]
      have hp : p.any (fun t => (lastAt i t).isSome) := List.any_eq_true.mpr
        ⟨b,perm.mem_iff.mpr hb,by simp [ev]⟩
      have hs : s.any (fun t => (lastAt i t).isSome) := List.any_eq_true.mpr ⟨b,hb,by simp [ev]⟩
      simp [run,law _ perm.subset,law _ (show s ⊆ s from fun _ h => h),hp,hs]
    · have unchanged (l : List (List (I × A))) (sub : l ⊆ s) (z : A) :
          l.foldl (fun old t => (lastAt i t).getD old) z=z := by
        induction l generalizing z with
        | nil => rfl
        | cons b l ih => have out : lastAt i b=none := by
                           cases e : lastAt i b <;> simp_all
                         simp [out,ih (List.cons_subset.mp sub).2]
      simp [run,unchanged _ perm.subset,unchanged _ (show s ⊆ s from fun _ h => h)]

end BatchWrites
