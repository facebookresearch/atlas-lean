/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! # Optimal reuse of one verifying witness on contiguous input batches -/

@[expose] public section
namespace WitnessRuns

/-- **A batch admits one witness common to every menu in its ordered input interval.**
Each menu is an explicit finite set of acceptable certificates.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.1, certificates, pp. 40–41, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The book describes certificate verification. Defined here. -/
def Common {A : Type*} (s : List (Finset A)) := ∃ a,∀ M ∈ s,a ∈ M

/-- **A cover is a concatenation of nonempty contiguous batches admitting shared witnesses.**
The empty stream has a zero-batch cover. Counting batches is equivalent to minimizing
constant witness runs: consecutive batches using the same witness can be joined.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.1, certificates, pp. 40–41, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source gives the certificate setting. Defined here. -/
inductive Cover {A : Type*} : List (Finset A) → Nat → Prop where
  | nil : Cover [] 0
  | cons {s t k} (ne : s≠[]) (w : Common s) (c : Cover t k) : Cover (s++t) (k+1)

/-- **The first batch length is the longest initial interval with a common witness.**
For an empty stream it is zero. On a nonempty stream with nonempty menus it is positive.
The computation concerns supplied menus; it does not find NP witnesses efficiently.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.1, certificates, pp. 40–41, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The text defines verifying certificates. Defined here. -/
noncomputable def span {A : Type*} (s : List (Finset A)) : Nat := by
  classical
  exact Nat.findGreatest (fun j => Common (s.take j)) s.length

/-- **Every longest feasible prefix can be the first batch of a minimum cover.**
For nonempty menus an optimum exists. On nonempty input its cost is one plus the minimum
for the suffix left by the longest feasible prefix. Any common witness of that prefix
can be used: it imposes no condition on later batches. The result includes an explicit
lower bound against every competing cover, not just locally maximal splits.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.1, certificates, pp. 40–41, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source describes certificates for inputs. Proved here. -/
theorem optimal {A : Type*} (s : List (Finset A)) (alive : ∀ M ∈ s, M.Nonempty) :
    ∃ k,Cover s k ∧ (∀ j,Cover s j → k≤j) ∧
      (s=[] → k=0) ∧ (s≠[] → 0<span s ∧ Common (s.take (span s)) ∧
        ∃ j,Cover (s.drop (span s)) j ∧ k=j+1 ∧ ∀ h,Cover (s.drop (span s)) h → j≤h) := by
  classical
  have suffix {x : List (Finset A)} {k : Nat} (c : Cover x k) (n : Nat) :
      ∃ j≤k,Cover (x.drop n) j := by
    induction c generalizing n with
    | nil => exact ⟨0,le_rfl,by simpa only [List.drop_nil] using (Cover.nil (A:=A))⟩
    | @cons u v k ne ok rest ih =>
      by_cases cut : n<u.length
      · have keep : u.drop n≠[] := by intro e; have := congrArg List.length e; simp at this; omega
        obtain ⟨a,ha⟩ := ok
        have valid : Common (u.drop n) := ⟨a,fun M h => ha M (List.mem_of_mem_drop h)⟩
        refine ⟨k+1,le_rfl,?_⟩; rw [List.drop_append_of_le_length (by omega)]
        exact .cons keep valid rest
      · obtain ⟨j,le,h⟩ := ih (n-u.length)
        refine ⟨j,by omega,?_⟩
        simpa [List.drop_append,List.drop_eq_nil_of_le (show u.length≤n by omega)] using h
  have step {x : List (Finset A)} (non : x≠[]) (valid : ∀ M ∈ x,M.Nonempty) :
      0<span x ∧ Common (x.take (span x)) := by
    obtain ⟨M,t,rfl⟩ := List.exists_cons_of_ne_nil non; obtain ⟨a,ha⟩ := valid M (by simp)
    have h : Common ((M::t).take 1) := ⟨a,by simpa using ha⟩
    have len : 1≤(M::t).length := by simp
    unfold span
    exact ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_findGreatest len h),
      Nat.findGreatest_spec (P:=fun j => Common ((M::t).take j)) len h⟩
  have solve (n : Nat) (x : List (Finset A)) (eq : x.length=n) (valid : ∀ M ∈ x,M.Nonempty) :
      ∃ k,Cover x k ∧ (∀ j,Cover x j → k≤j) ∧ (x=[] → k=0) ∧
        (x≠[] → 0<span x ∧ Common (x.take (span x)) ∧ ∃ j,Cover (x.drop (span x)) j ∧
          k=j+1 ∧ ∀ h,Cover (x.drop (span x)) h → j≤h) := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases empty : x=[]
      · subst x; exact ⟨0,.nil,by simp,by simp,by simp⟩
      · obtain ⟨pos,common⟩ := step empty valid
        have positive : 0<x.length := List.length_pos_iff.mpr empty
        let m := span x; obtain ⟨j,take,low,_,_⟩ := ih (x.drop m).length (by simp; dsimp [m]; omega)
          (x.drop m) rfl (fun M h => valid M (List.mem_of_mem_drop h))
        have legal : x.take m≠[] := by
          intro e; have := congrArg List.length e; simp at this; dsimp [m] at *; grind
        have build := Cover.cons legal common take; rw [List.take_append_drop] at build
        refine ⟨j+1,build,?_,by grind,fun _ => ⟨pos,common,j,take,rfl,low⟩⟩
        intro h cover; cases cover with
        | nil => contradiction
        | @cons u v k ne cu cv =>
          have bound : u.length≤span (u++v) := Nat.le_findGreatest (by simp) (by simpa using cu)
          obtain ⟨z,le,cz⟩ := suffix cv (span (u++v)-u.length)
          have vv : (u++v).drop (span (u++v))=v.drop (span (u++v)-u.length) := by
            simp [List.drop_append,List.drop_eq_nil_of_le bound]
          exact Nat.succ_le_succ ((low _ (vv ▸ cz)).trans le)
  exact solve s.length s rfl alive

end WitnessRuns
