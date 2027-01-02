/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # State verdicts with only adjacent acceptance counts -/

@[expose] public section
namespace EdgeVerdict

/-- **An adjacent reading counts marked endpoints, including both visits on a loop.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
marked states and transitions. This reading is local. Defined here. -/
def reading {Q A : Type*} (d : Q → A → Q) (f : Q → Bool) (x : Q) (a : A) :=
  (f x).toNat+(f (d x a)).toNat

/-- **On a reachable machine every consistent marking is fixed by its bit at the start.**
A distinct marking with the same readings exists exactly when every observed sum is
one. In that case complementing all verdicts gives the only other marking. The claim
also covers an empty alphabet on a reachable one-state machine.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic runs. The two-reading inverse is local. Proved here. -/
theorem identify {Q A : Type*} (d : Q → A → Q) (o : Q)
    (reach : ∀ x, ∃ w : List A, w.foldl d o = x) (f : Q → Bool) :
    let allOne := ∀ x a,reading d f x a=1
    let flip := fun x => !(f x)
    (∀ g,reading d g=reading d f ↔ g=f ∨ (allOne ∧ g=flip)) ∧
      ((∃ g,g≠f ∧ reading d g=reading d f) ↔ allOne) := by
  intro allOne flip
  have classify g : reading d g=reading d f ↔ g=f ∨ (allOne ∧ g=flip) := by
    constructor
    · intro reports
      have edge x a := congrFun (congrFun reports x) a
      have step x a : (g x=f x) ↔ (g (d x a)=f (d x a)) := by
        have h := edge x a; dsimp [reading] at h
        cases l : g x <;> cases r : f x <;> cases i : g (d x a) <;> cases j : f (d x a) <;>
          simp_all
      have walk (w : List A) x : (g x=f x) ↔ (g (w.foldl d x)=f (w.foldl d x)) := by
        induction w generalizing x with
        | nil => rfl
        | cons a w ih => exact (step x a).trans (ih _)
      have side x : (g o=f o) ↔ (g x=f x) := by obtain ⟨w,rfl⟩ := reach x; exact walk w o
      by_cases start : g o=f o
      · exact Or.inl (funext (fun x => (side x).1 start))
      · have neg x := mt (side x).2 start
        have e : g=flip := by
          funext x; have := neg x; dsimp [flip]; cases i : g x <;> cases j : f x <;> simp_all
        refine Or.inr ⟨?_,e⟩; intro x a; have h := edge x a; rw [e] at h
        dsimp [reading,flip] at h ⊢; cases i : f x <;> cases j : f (d x a) <;> simp_all
    · rintro (rfl|⟨one,rfl⟩); · rfl
      funext x a; have h := one x a; dsimp [reading,flip] at h ⊢
      cases i : f x <;> cases j : f (d x a) <;> simp_all
  refine ⟨classify,?_⟩; constructor
  · rintro ⟨g,ne,h⟩; exact ((classify _).1 h |>.resolve_left ne).1
  · intro h; refine ⟨flip,?_,(classify _).2 (Or.inr ⟨h,rfl⟩)⟩
    intro eq; have no := congrFun eq o; dsimp [flip] at no; cases v : f o <;> simp_all

end EdgeVerdict
