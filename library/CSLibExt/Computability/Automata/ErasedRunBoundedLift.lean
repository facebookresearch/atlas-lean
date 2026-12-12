/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # Short lifts through hidden-letter gaps of a deterministic run -/

@[expose] public section
namespace ErasedLift

/-- **A checkpoint script lists the hidden gap before each visible letter and the final gap.**
A gap contains only hidden letters and may be empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4; Lecture 4, §4.5, pp. 5–6,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lectures
describe word runs over a specified alphabet. Defined here. -/
inductive Script (H A : Type*) where
  | stop (gap : List H) | next (gap : List H) (a : A) (s : Script H A)

/-- **Spelling the script places its hidden and visible letters in their input order.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4; Lecture 4, §4.5, pp. 5–6,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
word evaluation. Defined here. -/
def word {H A : Type*} : Script H A → List (H ⊕ A)
  | .stop g => g.map Sum.inl
  | .next g a s => g.map Sum.inl++Sum.inr a::word s

/-- **Run observations give the states on both sides of every visible letter.**
The initial state is supplied separately. Hidden gaps are run by the same transition
function restricted to hidden letters.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4; Lecture 4, §4.5, pp. 5–6,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions on letters. Defined here. -/
def observe {H A Q : Type*} (M : DFA (H ⊕ A) Q) : Script H A → Q → List (A × Q × Q) × Q
  | .stop g,q => ([],M.evalFrom q (g.map Sum.inl))
  | .next g a s,q => let v := M.evalFrom q (g.map Sum.inl); let u := M.step v (.inr a)
                      let t := observe M s u; ((a,v,u)::t.1,t.2)

/-- **`Short N` means that every hidden gap has length less than `N`.**
Only the theorem `shorten` takes `N` to be the number of states.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4; Lecture 4, §4.5, pp. 5–6,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
finite states. Defined here. -/
def Short {H A : Type*} (N : Nat) : Script H A → Prop
  | .stop g => g.length<N
  | .next g _ s => g.length<N ∧ Short N s

/-- **Deleting only hidden letters yields a bounded witness with every visible checkpoint intact.**
For $N$ states and $k$ visible letters the retained word has length at most
$k+(k+1)(N-1)$. The entire visible stream, states immediately before and after each
visible letter and the final state are unchanged. This includes runs containing no
visible letter. The state set need not be reachable from the designated start.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4; Lecture 4, §4.5, pp. 5–6,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lectures
describe deterministic finite runs. Proved here. -/
theorem shorten {H A Q : Type*} [Fintype Q] (M : DFA (H ⊕ A) Q) (w : List (H ⊕ A)) (q : Q) :
    ∃ src dst : Script H A,word src=w ∧ (word dst).Sublist w ∧ observe M dst q=observe M src q ∧
      M.evalFrom q (word dst)=M.evalFrom q w ∧ Short (Fintype.card Q) dst ∧
      (word dst).length≤(observe M src q).1.length+
        ((observe M src q).1.length+1)*(Fintype.card Q-1) := by
  let D : DFA H Q := ⟨fun p h => M.step p (.inl h),M.start,M.accept⟩
  have lift (p) (g : List H) : M.evalFrom p (g.map Sum.inl)=D.evalFrom p g := by
    induction g generalizing p <;> simp_all [D,DFA.evalFrom_cons]
  have brief (g : List H) (p : Q) : ∃ k,k.Sublist g ∧ k.length<Fintype.card Q ∧
      D.evalFrom p k=D.evalFrom p g := by
    generalize hlen : g.length=n at *
    induction n using Nat.strong_induction_on generalizing g p with
    | ind n ih =>
      by_cases lt : g.length<Fintype.card Q; · exact ⟨g,List.Sublist.refl _,lt,rfl⟩
      obtain ⟨v,a,b,c,e,_,nz,va,_,vc⟩ := D.evalFrom_split (Nat.le_of_not_gt lt)
        (show D.evalFrom p g=D.evalFrom p g from rfl)
      have len := congrArg List.length e; simp only [List.length_append] at len
      have pos := List.length_pos_iff.mpr nz
      obtain ⟨k,sub,small,eq⟩ := ih (a++c).length (by simp; omega) (a++c) p rfl
      refine ⟨k,sub.trans (e ▸ ?_),small,?_⟩
      · exact (List.sublist_append_left a b).append (List.Sublist.refl c)
      · rw [eq,DFA.evalFrom_of_append,va,vc]
  have parse (v : List (H ⊕ A)) : ∃ s : Script H A,word s=v := by
    induction v with
    | nil => exact ⟨.stop [],rfl⟩
    | cons a v ih => obtain ⟨s,rfl⟩ := ih; cases a with
      | inr a => exact ⟨.next [] a s,rfl⟩
      | inl h => cases s with
        | stop g => exact ⟨.stop (h::g),rfl⟩
        | next g a s => exact ⟨.next (h::g) a s,rfl⟩
  have last (s : Script H A) (p) : (observe M s p).2=M.evalFrom p (word s) := by
    induction s generalizing p <;> simp_all [observe,word,DFA.evalFrom_of_append,DFA.evalFrom_cons]
  have cut (s : Script H A) (p) : ∃ t,(word t).Sublist (word s) ∧ observe M t p=observe M s p ∧
      Short (Fintype.card Q) t := by
    induction s generalizing p with
    | stop g => obtain ⟨k,sub,lt,eq⟩ := brief g p
                exact ⟨.stop k,sub.map _,by simp [observe,lift,eq],lt⟩
    | next g a s ih =>
      obtain ⟨k,sub,lt,eq⟩ := brief g p
      obtain ⟨t,sub',same,ok⟩ := ih (M.step (D.evalFrom p g) (.inr a))
      exact ⟨.next k a t,(sub.map _).append (sub'.cons_cons _),
        by simp [observe,lift,eq,same],lt,ok⟩
  have bound (t : Script H A) (p) (h : Short (Fintype.card Q) t) :
      (word t).length≤(observe M t p).1.length+((observe M t p).1.length+1)*(Fintype.card Q-1) := by
    induction t generalizing p with
    | stop g => change g.length<_ at h; simp [word,observe]; omega
    | next g a s ih => have z := ih (M.step (M.evalFrom p (g.map Sum.inl)) (.inr a)) h.2
                       obtain ⟨small,_⟩ := h; simp [word,observe,Nat.add_mul] at *; omega
  obtain ⟨src,rfl⟩ := parse w; obtain ⟨dst,sub,e,ok⟩ := cut src q
  exact ⟨src,dst,rfl,sub,e,by rw [←last,←last,e],ok,by simpa only [e] using bound dst q ok⟩

end ErasedLift
