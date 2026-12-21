/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # A shuffle schedule with the fewest source changes -/

@[expose] public section
namespace ShuffleTurns

/-- **Take the next target letter from exactly one of the two source streams.**
False selects the first stream and true the second. The move fails if that source is
empty or if its head differs from the requested output letter.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 25, p. 15, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This is the individual peeling step in the recursive shuffle definition. -/
def move {A : Type*} [DecidableEq A] (q : List A × List A) (a : A) (b : Bool) :=
  if b then q.2.head?.filter (·==a) |>.map (fun _ => (q.1,q.2.tail))
  else q.1.head?.filter (·==a) |>.map (fun _ => (q.1.tail,q.2))

/-- **Check a tagged output and record the number of changes from the previous source.**
The absent initial tag contributes no cost. If the lengths do not match, the target cannot
be followed, or a source is not exhausted, there is no cost because the schedule is invalid.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 25, p. 15, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise defines shuffles only; it does not define a switch count or its minimization.
This attaches a switch count to each legal shuffle witness. -/
def check {A : Type*} [DecidableEq A] (prev : Option Bool) (q : List A × List A) :
    List A → List Bool → Option Nat
  | [],[] => if q=([],[]) then some 0 else none
  | a::w,b::s => (move q a b).bind (fun r => (check (some b) r w s).map
      (fun n => n+(prev.isSome && prev != some b).toNat))
  | _,_ => none

private def better : Option (Nat × List Bool) → Option (Nat × List Bool) → Option (Nat × List Bool)
  | none,r => r | l,none => l | some l,some r => if l.1≤r.1 then some l else some r

/-- **Return the cheaper of the two feasible first-source continuations with an attaining trace.**
The recursion stores the previous tag and adds its switch charge when prepending a choice.
On a tie it keeps the choice of the first source (`false`); `optimum` shows that the returned
cost is least.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 25, p. 15, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise defines shuffles only; it does not define a switch count or its minimization.
This refines membership in a shuffle to optimization over its source choices. -/
@[no_expose] def best {A : Type*} [DecidableEq A] (prev : Option Bool) (q : List A × List A) :
    List A → Option (Nat × List Bool)
  | [] => if q=([],[]) then some (0,[]) else none
  | a::w => let branch b := (move q a b).bind (fun r => (best (some b) r w).map
                (fun (n,s) => (n+(prev.isSome && prev != some b).toNat,b::s)))
            better (branch false) (branch true)

/-- **A returned trace really attains the least switch cost; failure excludes all traces.**
Both directions quantify over all tag schedules. This specifies optimality without making a
runtime claim for evaluation of the recursion.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 25, p. 15, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise defines interleavings. The previous-source cost, optimal choice and returned
witness are derived here for a prescribed target word. -/
theorem optimum {A : Type*} [DecidableEq A] (prev : Option Bool) (q : List A × List A)
    (w : List A) :
    match best prev q w with
    | none => ∀ s, check prev q w s=none
    | some (n,s) => check prev q w s=some n ∧ ∀ u k, check prev q w u=some k → n≤k := by
  induction w generalizing q prev with
  | nil =>
    by_cases e : q=([],[])
    · simp [best,e,check]
    · simp only [best,ite_eq_right e]; intro s; cases s <;> simp [check,e]
  | cons a w ih =>
    let branch (b : Bool) := (move q a b).bind (fun r => (best (some b) r w).map
      (fun (n,s) => (n+(prev.isSome && prev != some b).toNat,b::s)))
    have valid (b : Bool) : match branch b with
      | none => ∀ s, check prev q (a::w) (b::s)=none
      | some (n,s) => check prev q (a::w) s=some n ∧
          ∀ u k, check prev q (a::w) (b::u)=some k → n≤k := by
      cases m : move q a b with
      | none => simp [branch,check,m]
      | some r => have h := ih (some b) r; cases e : best (some b) r w with
        | none => simp [branch,check,m,e] at h ⊢; simp [h]
        | some v => obtain ⟨n,s⟩ := v
                    simp only [e,m,Option.bind_some,Option.map_some,check,Option.map_eq_some_iff,
                      Nat.add_right_cancel_iff,exists_eq_right,forall_exists_index,and_imp,
                      forall_apply_eq_imp_iff₂,add_le_add_iff_right,branch] at h ⊢
                    constructor
                    · rw [h.1]
                    · intro u k d; have := h.2 u _ d; omega
    have l := valid false; have r := valid true
    rw [show best prev q (a::w)=better (branch false) (branch true) from rfl]
    have nilFail : check prev q (a::w) []=none := rfl
    cases e : branch false with
    | none => rw [e] at l; cases f : branch true with
      | none => rw [f] at r; intro s; cases s with
                | nil => rfl
                | cons b s => cases b <;> first | exact l s | exact r s
      | some p => rcases p with ⟨k,s⟩; rw [f] at r; refine ⟨r.1,?_⟩
                  intro u n d; cases u with
                  | nil => simp [nilFail] at d
                  | cons b u => cases b <;> grind
    | some p => rcases p with ⟨k,s⟩; rw [e] at l; cases f : branch true with
      | none => rw [f] at r; refine ⟨l.1,?_⟩; intro u n d; cases u with
                | nil => simp [nilFail] at d
                | cons b u => cases b <;> grind
      | some p => rcases p with ⟨j,t⟩; rw [f] at r; unfold better; by_cases le : k≤j
                  · simp only [le,ite_true]; refine ⟨l.1,?_⟩; intro u n d; cases u with
                    | nil => simp [nilFail] at d
                    | cons b u => cases b <;> grind
                  · simp only [le,ite_false]; refine ⟨r.1,?_⟩; intro u n d; cases u with
                    | nil => simp [nilFail] at d
                    | cons b u => cases b <;> grind

end ShuffleTurns
