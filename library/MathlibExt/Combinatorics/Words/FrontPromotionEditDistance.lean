/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-! # Minimum front promotions with repeated letter occurrences -/

@[expose] public section
namespace FrontPromotion

/-- **A promotion selects one occurrence in a word and moves it to the front.**
Other occurrences keep their relative order, even if their symbols coincide.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences and word positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
finite words. This unit-cost occurrence edit is local. Defined here. -/
inductive Move {I : Type*} : List I → List I → Prop
  | pick (p : List I) (a : I) (q : List I) : Move (p++a::q) (a::(p++q))

/-- **A budget permits idling or extending a shorter script by a single promotion.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences and word positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
word positions. The edit budget is local. Defined here. -/
inductive Within {I : Type*} (u : List I) : Nat → List I → Prop
  | start : Within u 0 u
  | wait {k v} : Within u k v → Within u (k+1) v
  | more {k v w} : Within u k v → Move v w → Within u (k+1) w

/-- **The unpromoted suffix gives the sharp front-edit distance for words with repetitions.**
A budget is sufficient exactly when the letter multisets agree and the target suffix
after that budget is a subsequence of the source. Thus the minimum is the number of
letters before a longest embeddable target suffix. For construction, reserve that
suffix and promote the remaining target occurrences in reverse prefix order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences and word positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
subsequences. The exact reachability criterion is local. Proved here. -/
theorem budget {I : Type*} (u v : List I) (k : Nat) :
    Within u k v ↔ u.Perm v ∧ (v.drop k).Sublist u := by
  classical
  have skipOne (p : List I) (a : I) (q) : (p++q).Sublist (p++a::q) := by
    induction p with
    | nil => exact (List.Sublist.refl _).cons _
    | cons x p ih => exact ih.cons_cons x
  have lower {u v : List I} {n} (s : Within u n v) : u.Perm v ∧ (v.drop n).Sublist u := by
    induction s with
    | start => exact ⟨.refl _,by simp⟩
    | @wait k w _ ih =>
      have h : (w.drop (k+1)).Sublist (w.drop k) := by
        simpa only [List.drop_drop] using List.drop_sublist 1 (w.drop k)
      exact ⟨ih.1,h.trans ih.2⟩
    | @more k w t _ mv ih => cases mv with
      | pick p a q => exact ⟨ih.1.trans List.perm_middle,((skipOne p a q).drop k).trans ih.2⟩
  have outside {t w : List I} (a : I) (sub : t.Sublist w) (spare : t.count a<w.count a) :
      ∃ p q,w=p++a::q ∧ t.Sublist (p++q) := by
    induction sub with
    | slnil => simp at spare
    | @cons l r x h ih => by_cases eq : x=a
                          · subst x; exact ⟨[],r,rfl,h⟩
                          · obtain ⟨p,q,e,m⟩ := ih (by simpa [List.count_cons,eq] using spare)
                            exact ⟨x::p,q,by simp [e],m.cons _⟩
    | @cons_cons l r x h ih =>
      obtain ⟨p,q,e,m⟩ := ih (by simpa only [List.count_cons,Nat.add_lt_add_iff_right] using spare)
      exact ⟨x::p,q,by simp [e],m.cons_cons _⟩
  have pad {u v : List I} {a b} (s : Within u a v) (le : a ≤ b) : Within u b v := by
    induction b with
    | zero => have e : a=0 := by omega
              exact e ▸ s
    | succ b ih => by_cases eq : a=b+1; · exact eq ▸ s
                   exact (ih (by omega)).wait
  have prependStep {u v : List I} {n} (h : Within u n v) {x} (m : Move x u) : Within x (n+1) v := by
    induction h with
    | start => exact Within.more Within.start m
    | wait _ ih => exact ih.wait
    | more _ step ih => exact ih.more step
  have build (p t w : List I) (eq : w.Perm (p++t)) (keep : t.Sublist w) :
      Within w p.length (p++t) := by
    induction p using List.reverseRecOn generalizing t w with
    | nil =>
      have q := keep.eq_of_length (by simpa using eq.length_eq.symm)
      simpa [q] using (Within.start (u:=w))
    | append_singleton p a ih =>
      have cnt := eq.count_eq a
      simp only [List.count_append,List.count_singleton,beq_self_eq_true,ite_true] at cnt
      obtain ⟨l,r,er,sub⟩ := outside a keep (by omega); subst w
      have move := Move.pick l a r; have ep := (lower (Within.more Within.start move)).1
      have same : (a::(l++r)).Perm (p++a::t) := by simpa [List.append_assoc] using ep.symm.trans eq
      have next := ih (a::t) (a::(l++r)) same (sub.cons_cons a)
      simpa [List.append_assoc] using prependStep next move
  refine ⟨lower,?_⟩; rintro ⟨p,m⟩
  have eq : u.Perm (v.take k++v.drop k) := by simpa using p
  simpa using pad (build (v.take k) (v.drop k) u eq m) (show (v.take k).length ≤ k by simp)

end FrontPromotion
