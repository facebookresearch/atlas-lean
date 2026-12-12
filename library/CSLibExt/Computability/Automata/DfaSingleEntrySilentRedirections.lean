/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Unobservable permanent edits to a deterministic transition table -/

@[expose] public section
namespace SilentRow

/-- **A replacement redirects every use of one state-letter entry to the chosen target.**
The initial state and the accepting states do not change. The new target need not
be reachable in the original machine.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, state transitions and acceptance, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic transitions. Defined here. -/
def edit {A Q : Type*} [DecidableEq A] [DecidableEq Q] (M : DFA A Q) (q : Q) (a : A) (r : Q) :
    DFA A Q := ⟨fun x b => if x=q ∧ b=a then r else M.step x b,M.start,M.accept⟩

open scoped Classical in
/-- **A reachable row is silent exactly for targets with the original target's right language.**
At an unreachable source every replacement is silent. At a reachable source the
right languages are compared in the original machine, even if the new target can
lead back to the edited row. The count includes leaving the entry unchanged.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, state transitions and acceptance, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
state runs and acceptance. The permanent edit test is local. Proved here. -/
theorem classify {A Q : Type*} [DecidableEq A] [DecidableEq Q] [Fintype Q]
    (M : DFA A Q) (q : Q) (a : A) :
    let reach := ∃ u,M.eval u=q
    let safe := fun r => (edit M q a r).accepts=M.accepts
    (∀ r,safe r ↔ (reach → M.acceptsFrom r=M.acceptsFrom (M.step q a))) ∧
      (if _ : reach then Nat.card {r // safe r}=Nat.card {r // M.acceptsFrom r=
        M.acceptsFrom (M.step q a)} else Nat.card {r // safe r}=Fintype.card Q) := by
  classical
  intro reach safe
  have test (r) : safe r ↔ (reach → M.acceptsFrom r=M.acceptsFrom (M.step q a)) := by
    let E := edit M q a r
    let same (x : Q) := E.acceptsFrom x=M.acceptsFrom x
    have next (x b) (h : x≠q ∨ b≠a) : E.step x b=M.step x b := by simp [E,edit]; tauto
    have bridge (x) (w : List A) (hit : M.evalFrom x w=q) :
        ∃ u,M.evalFrom x u=q ∧ E.evalFrom x u=q := by
      induction w generalizing x with
      | nil => exact ⟨[],hit,hit⟩
      | cons b w ih =>
        by_cases xx : x=q
        · exact ⟨[],xx,xx⟩
        · obtain ⟨u,l,e⟩ := ih (M.step x b) hit
          exact ⟨b::u,l,by rw [DFA.evalFrom_cons,next _ _ (Or.inl xx)]; exact e⟩
    have fromQ (k : same q) (x) : same x := by
      ext w; change E.evalFrom x w ∈ M.accept ↔ M.evalFrom x w ∈ M.accept
      induction w generalizing x with
      | nil => rfl
      | cons b w ih =>
        by_cases xx : x=q
        · subst x; exact Set.ext_iff.mp k (b::w)
        · rw [DFA.evalFrom_cons,DFA.evalFrom_cons,next _ _ (Or.inl xx)]; exact ih _
    constructor
    · intro silent ⟨w,hit⟩; obtain ⟨u,mu,eu⟩ := bridge M.start w hit
      have sq : same q := by
        ext v; have z := Set.ext_iff.mp silent (u++v)
        change E.evalFrom M.start (u++v) ∈ M.accept ↔ M.evalFrom M.start (u++v) ∈ M.accept at z
        change E.evalFrom q v ∈ M.accept ↔ M.evalFrom q v ∈ M.accept
        simpa only [DFA.evalFrom_of_append,mu,eu] using z
      ext v; have z := Set.ext_iff.mp sq (a::v)
      change E.evalFrom q (a::v) ∈ M.accept ↔ M.evalFrom q (a::v) ∈ M.accept at z
      rw [DFA.evalFrom_cons,DFA.evalFrom_cons,show E.step q a=r by simp [E,edit]] at z
      exact (Set.ext_iff.mp (fromQ sq r) v).symm.trans z
    · intro local'; by_cases live : reach
      · have eq := local' live; suffices h : ∀ x,same x from h M.start
        intro x; ext w; change E.evalFrom x w ∈ M.accept ↔ M.evalFrom x w ∈ M.accept
        induction w generalizing x with
        | nil => rfl
        | cons b w ih =>
          rw [DFA.evalFrom_cons,DFA.evalFrom_cons]; by_cases ev : x=q ∧ b=a
          · obtain ⟨rfl,rfl⟩ := ev; rw [show E.step x b=r by simp [E,edit]]
            exact (ih r).trans (Set.ext_iff.mp eq w)
          · rw [next x b (by tauto)]; exact ih _
      · have stay (x) (never : ∀ u,M.evalFrom x u≠q) (w) : E.evalFrom x w=M.evalFrom x w := by
          induction w generalizing x with
          | nil => rfl
          | cons b w ih =>
            rw [DFA.evalFrom_cons,DFA.evalFrom_cons,next x b (Or.inl (show x≠q from never []))]
            exact ih _ (fun u => never (b::u))
        ext w; change E.evalFrom M.start w ∈ M.accept ↔ M.evalFrom M.start w ∈ M.accept
        rw [stay _ (fun u e => live ⟨u,e⟩)]
  refine ⟨test,?_⟩; split_ifs with h
  · exact Nat.card_congr (Equiv.subtypeEquivProp (funext (fun r => propext (by simp [test,h]))))
  · have all' : ∀ r,safe r := fun r => (test r).2 (fun e => (h e).elim)
    simpa using Nat.card_congr (Equiv.subtypeUnivEquiv all')

end SilentRow
