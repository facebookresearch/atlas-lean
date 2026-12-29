/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Truth-tagged witnesses for parity decisions -/

@[expose] public section
namespace SignedParity

/-- **Verify one tagged payload per component, rejecting arity mismatches.**
A true tag requests a positive certificate and a false tag a negative certificate. The
verifier is supplied as a function of the instance, tag and payload. No fixed witness
length or uniqueness of the payloads is assumed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 2 exercises, Exercise 21, p. 64 and §2.6.1, pp. 56–57,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the two-sided certificate check
used here for symmetric difference. -/
def check {X W : Type*} (verify : X → Bool → W → Bool) : List X → List (Bool × W) → Bool
  | [],[] => true
  | x::xs,(b,w)::ws => verify x b w && check verify xs ws
  | _,_ => false

/-- **Record the exclusive-or of a list of bits.**
The empty parity is false. With exactly two inputs the result is true precisely when one
component is positive and the other negative.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 2 exercises, Exercise 21, p. 64 and §2.6.1, pp. 56–57,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This aggregates the component verdicts
in the exercise. -/
def parity : List Bool → Bool
  | [] => false
  | b::bs => b ^^ parity bs

/-- **Checking a bounded transcript proves either value of the combined decision.**
Assume each component has bounded witnesses for its true tag and no passing witness for
its other tag. A passing list forces its entire sign sequence, even though several payloads
can justify the same sign. For either requested parity there exists a passing transcript
within the sum of the payload budgets exactly when the actual answers have that parity.
The budget charges payloads only; including one tag bit per component adds the list length.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 2 exercises, Exercise 21, p. 64 and §2.6.1, pp. 56–57,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks for closure of NP
intersect coNP under symmetric difference. The finite verifier and its size accounting are
proved here; no uniformity over arbitrary families or concrete Turing-machine time is
asserted. -/
theorem signed {X W : Type*} (truth : X → Bool) (verify : X → Bool → W → Bool)
    (size : W → Nat) (budget : X → Nat)
    (sound : ∀ x b w, verify x b w = true → b = truth x)
    (realize : ∀ x, ∃ w, verify x (truth x) w = true ∧ size w ≤ budget x)
    (xs : List X) (claim : Bool) :
    (∀ ws, check verify xs ws=true → ws.map Prod.fst=xs.map truth) ∧
    ((∃ ws, check verify xs ws=true ∧ parity (ws.map Prod.fst)=claim ∧
      (ws.map (fun p => size p.2)).sum ≤ (xs.map budget).sum) ↔ parity (xs.map truth)=claim) := by
  have forced (ys : List X) (ws) (h : check verify ys ws=true) :
      ws.map Prod.fst=ys.map truth := by
    induction ys generalizing ws with
    | nil => cases ws <;> simp_all [check]
    | cons x ys ih => cases ws with
      | nil => simp [check] at h
      | cons p ws => obtain ⟨b,w⟩ := p; obtain ⟨e,h'⟩ := Bool.and_eq_true_iff.mp h
                     simp [sound _ _ _ e,ih ws h']
  have build (ys : List X) : ∃ ws, check verify ys ws=true ∧
      (ws.map (fun p => size p.2)).sum ≤ (ys.map budget).sum := by
    induction ys with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons x ys ih => obtain ⟨w,e,b⟩ := realize x; obtain ⟨ws,h,le⟩ := ih
                      exact ⟨(truth x,w)::ws,by simp [check,e,h],by simpa using Nat.add_le_add b le⟩
  refine ⟨forced xs,?_,?_⟩
  · rintro ⟨ws,h,p,_⟩; simpa [forced xs ws h] using p
  · intro p; obtain ⟨ws,h,le⟩ := build xs; exact ⟨ws,h,by simpa [forced xs ws h] using p,le⟩

end SignedParity
