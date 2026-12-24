/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! # Detecting the first right move on a semi-infinite tape -/

@[expose] public section
namespace RightDeparture

/-- **Execute a single write-and-move instruction on a clamped tape.**
The arguments of the transition table are the current control and scanned symbol. A
present instruction supplies the new control, written symbol and direction (true is
right). Missing instructions freeze the configuration. Left at index zero stays there.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, Exercise 7(g), p. 19; Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This chooses the
clamped-left boundary convention named in the lecture. -/
def step {Q A : Type*} (δ : Q × A → Option (Q × A × Bool))
    (c : Q × Nat × (Nat → A)) : Q × Nat × (Nat → A) :=
  match δ (c.1,c.2.2 c.2.1) with
  | none => c
  | some (q,a,right) => (q,if right then c.2.1+1 else c.2.1-1,Function.update c.2.2 c.2.1 a)

/-- **Scan only the boundary control and symbol for the first outgoing right move.**
After a left transition the new symbol stays under the head. A missing instruction
cannot produce a later right move. Fuel counts tested transitions, not just updates.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, Exercise 7(g), p. 19; Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This finite
observer addresses the decision asked in the exercise. -/
def scan {Q A : Type*} (δ : Q × A → Option (Q × A × Bool)) : Nat → Q × A → Bool
  | 0,_ => false
  | n+1,s => match δ s with
    | none => false | some (q,a,r) => r || scan δ n (q,a)

/-- **A finite boundary scan decides whether the actual tape head ever moves right.**
Start at cell zero with any tape contents on a deterministic clamped-left machine with
finite control and alphabet. It suffices to test one transition for each possible pair
of a control state and a boundary symbol. If no right move occurs in this window, no
number of later transitions can make the head leave the boundary.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, Exercise 7(g), p. 19; Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks
about the first right move. This finite cutoff is proved for the specified tape convention; it
is not a decision procedure for unrestricted halting. -/
theorem cutoff {Q A : Type*} [Fintype Q] [Fintype A] (δ : Q × A → Option (Q × A × Bool))
    (q : Q) (tape : Nat → A) :
    scan δ (Fintype.card Q*Fintype.card A) (q,tape 0)=true ↔
      ∃ n, ((step δ)^[n] (q,0,tape)).2.1>0 := by
  classical
  let f (s : Q × A) := (δ s).elim s (fun (p,a,_) => (p,a))
  let hit (s : Q × A) := (δ s).elim false (fun p => p.2.2)
  have bounded (n : Nat) (s : Q × A) : scan δ n s=true ↔ ∃ i<n, hit (f^[i] s)=true := by
    induction n generalizing s with
    | zero => simp [scan]
    | succ n ih =>
      have part : (∃ i<n+1, hit (f^[i] s)=true) ↔ hit s=true ∨ ∃ i<n, hit (f^[i] (f s))=true := by
        constructor
        · rintro ⟨i,le,h⟩; cases i with
          | zero => exact Or.inl h
          | succ i => exact Or.inr ⟨i,by omega,by simpa [Function.iterate_succ_apply] using h⟩
        · rintro (h|⟨i,le,h⟩)
          · exact ⟨0,by omega,h⟩
          · exact ⟨i+1,by omega,by simpa [Function.iterate_succ_apply] using h⟩
      rw [part,←ih]; cases h : δ s with
      | some p => rcases p with ⟨p,a,b⟩; simp [scan,h,hit,f]
      | none =>
        have never (k : Nat) : scan δ k s=false := by cases k <;> simp [scan,h]
        simp [scan,h,hit,f,never]
  have actual (n : Nat) (s : Q) (t : Nat → A) : scan δ n (s,t 0)=true ↔
      ∃ i ≤ n, ((step δ)^[i] (s,0,t)).2.1>0 := by
    induction n generalizing s t with
    | zero => simp [scan]
    | succ n ih =>
      have shift : (∃ i ≤ n+1, ((step δ)^[i] (s,0,t)).2.1>0) ↔
          ∃ i ≤ n, ((step δ)^[i] (step δ (s,0,t))).2.1>0 := by
        constructor
        · rintro ⟨i,le,h⟩; cases i with
          | zero => simp at h
          | succ i => exact ⟨i,by omega,by simpa [Function.iterate_succ_apply] using h⟩
        · rintro ⟨i,le,h⟩; exact ⟨i+1,by omega,by simpa [Function.iterate_succ_apply] using h⟩
      rw [shift]; cases e : δ (s,t 0) with
      | none =>
        simpa [scan,step,e,←ih] using (show scan δ n (s,t 0)=false by cases n <;> simp [scan,e])
      | some r => rcases r with ⟨p,a,b⟩; cases b with
        | false => simpa [scan,step,e] using ih p (Function.update t 0 a)
        | true =>
          constructor
          · intro _; exact ⟨0,by omega,by simp [step,e]⟩
          · intro _; simp [scan,e]
  constructor
  · intro h; obtain ⟨i,_,z⟩ := (actual ..).1 h; exact ⟨i,z⟩
  · rintro ⟨n,h⟩; obtain ⟨k,_,hk⟩ := (bounded ..).1 ((actual n q tape).2 ⟨n,le_rfl,h⟩)
    let s := (q,tape 0); have ex : ∃ i, hit (f^[i] s)=true := ⟨k,hk⟩
    let j := Nat.find ex
    have inject : Function.Injective (fun i : Fin (j+1) => f^[i.val] s) := by
      intro a b eq; by_contra ne; wlog lt : a<b generalizing a b
      · exact this eq.symm (Ne.symm ne) (lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm ne))
      have z := congrArg (f^[j-b.val]) eq
      simp only [←Function.iterate_add_apply] at z
      have h₁ : j-b.val+b.val=j := by omega
      rw [h₁] at z
      have hx : hit (f^[j-b.val+a.val] s)=true := z ▸ Nat.find_spec ex
      have := Nat.find_min' ex hx; dsimp [j] at *; omega
    have bound := Fintype.card_le_of_injective _ inject
    simp only [Fintype.card_fin,Fintype.card_prod] at bound
    exact (bounded ..).2 ⟨j,by omega,Nat.find_spec ex⟩

end RightDeparture
