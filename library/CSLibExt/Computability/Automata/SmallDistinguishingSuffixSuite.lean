/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # One collection of continuations distinguishing a set of states -/

@[expose] public section
namespace SuffixSuite

/-- **Read the accept/reject vector from running all suffix probes at the same starting state.**
Each probe starts afresh; the tests are not composed into a single run. Equal vectors mean
that none of the suffixes in the suite distinguishes the two states under comparison.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§§3.8–3.9, pp. 13–19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This collects
individual distinguishing suffix tests into a common experiment. -/
def signature {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] (ws : List (List A))
    (q : Q) := ws.map (fun w => decide (M.evalFrom q w ∈ M.accept))

/-- **Pairwise distinguishable states admit a common suite of at most
$\max(0,m-1)$ suffixes, where $m$ is the number of candidates.**
Over a finite candidate set, add states one by one. A new state can collide with at most
one of the already distinct vectors, so at most one new probe is needed. Conversely, if
each suffix is accepted from at most one candidate, every separating suite has length at
least $m-1$. The bound charges one unit per query, irrespective of its word length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§§3.8–3.9, pp. 13–19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text uses one
suffix per distinguished pair. The shared experiment bound and the sparse-response lower bound
are derived here. -/
theorem bounds {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)]
    (S : Finset Q) (sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∃ w,
      decide (M.evalFrom p w ∈ M.accept) ≠ decide (M.evalFrom q w ∈ M.accept)) :
    (∃ ws : List (List A), ws.length ≤ S.card-1 ∧ Set.InjOn (signature M ws) (S : Set Q)) ∧
    ((∀ w, (S.filter (fun q => M.evalFrom q w ∈ M.accept)).card ≤ 1) →
      ∀ ws, Set.InjOn (signature M ws) (S : Set Q) → S.card-1 ≤ ws.length) := by
  classical
  constructor
  · induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp⟩
    | @insert p T hp ih =>
      have inside := Finset.subset_insert p T
      obtain ⟨ws,len,inj⟩ := ih (fun x hx y hy => sep x (inside hx) y (inside hy))
      by_cases collision : ∃ q ∈ T, signature M ws p=signature M ws q
      · obtain ⟨q,hq,e⟩ := collision
        obtain ⟨w,diff⟩ := sep p (Finset.mem_insert_self ..) q (inside hq) (by grind)
        have pos := Finset.card_pos.mpr (show T.Nonempty from ⟨q,hq⟩)
        refine ⟨w::ws,by simp [hp]; omega,?_⟩
        intro a ha b hb eq; change _::_ = _::_ at eq; obtain ⟨head,tail⟩ := List.cons.inj eq
        have mema := Finset.mem_insert.mp ha; have memb := Finset.mem_insert.mp hb
        rcases mema with rfl|haT <;> rcases memb with rfl|hbT
        · rfl
        · have same := inj hq hbT (e.symm.trans tail); subst b; contradiction
        · have same := inj haT hq (tail.trans e); subst a; exact False.elim (diff head.symm)
        · exact inj haT hbT tail
      · refine ⟨ws,by simp [hp]; omega,?_⟩; intro a ha b hb eq
        rcases Finset.mem_insert.mp ha with rfl|haT <;> rcases Finset.mem_insert.mp hb with rfl|hbT
        · rfl
        · exact False.elim (collision ⟨_,hbT,eq⟩)
        · exact False.elim (collision ⟨_,haT,eq.symm⟩)
        · exact inj haT hbT eq
  · intro sparse ws inj
    let silent (u : List (List A)) := S.filter (fun q => ∀ w ∈ u, M.evalFrom q w ∉ M.accept)
    have drop (u : List (List A)) : S.card ≤ (silent u).card+u.length := by
      induction u with
      | nil => simp [silent]
      | cons w u ih =>
        let hit := (silent u).filter (fun q => M.evalFrom q w ∈ M.accept)
        have small : hit.card ≤ 1 := (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.filter_subset ..))).trans (sparse w)
        have split := Finset.card_filter_add_card_filter_not (s:=silent u)
          (fun q => M.evalFrom q w ∈ M.accept)
        have rest : (silent u).filter (fun q => M.evalFrom q w ∉ M.accept)=silent (w::u) := by
          ext q; simp [silent]; tauto
        rw [rest] at split; change hit.card+_= _ at split; simp only [List.length_cons]; omega
    have last : (silent ws).card ≤ 1 := Finset.card_le_one.mpr (by
      intro p hp q hq; obtain ⟨a,b⟩ := Finset.mem_filter.mp hp
      obtain ⟨c,d⟩ := Finset.mem_filter.mp hq; apply inj a c
      exact List.map_congr_left (fun w m => by simp [b w m,d w m]))
    have := drop ws; omega

end SuffixSuite
