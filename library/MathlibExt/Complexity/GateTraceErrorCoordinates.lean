/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Local gate disagreement as independent coordinates of a trace -/

@[expose] public section
namespace GateDefects

/-- **Read a proposed gate trace and return the local disagreement bits in order.**
Each gate is a Boolean function of the previous proposed outputs (newest first), with
primary inputs already fixed. XOR the proposed output with the value the gate should
produce at that history. Incorrect trace length fails rather than truncating the list.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.7, Lemma 6.32, p. 112, <https://theory.cs.princeton.edu/complexity/book.pdf>. This
records the failed gate equalities in the cited encoding. -/
def errors : List (List Bool → Bool) → List Bool → List Bool → Option (List Bool)
  | [],_,[] => some []
  | g::gs,h,y::ys => (errors gs (y::h) ys).map ((y ^^ g h)::·)
  | _,_,_ => none

/-- **Reconstruct the proposed outputs from their local disagreement bits.**
Compute the gate on the reconstructed prefix and flip it exactly when requested. Hence
all later predictions see the reconstructed outputs, not an independently computed ideal
trace. Return none for a length mismatch in either direction.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.7, Lemma 6.32, p. 112, <https://theory.cs.princeton.edu/complexity/book.pdf>. This
inverse uses the acyclic gate order in the construction. -/
def replay : List (List Bool → Bool) → List Bool → List Bool → Option (List Bool)
  | [],_,[] => some []
  | g::gs,h,b::bs => let y := b ^^ g h; (replay gs (y::h) bs).map (y::·)
  | _,_,_ => none

/-- **List all proposed output traces of a given length.**
Each new gate contributes two alternatives, without imposing correctness yet.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.7, Lemma 6.32, p. 112, <https://theory.cs.princeton.edu/complexity/book.pdf>. This
is the ambient set of assignments to the gate variables, in list form. -/
def masks : Nat → List (List Bool)
  | 0 => [[]] | k+1 => (masks k).map (false::·) ++ (masks k).map (true::·)

/-- **A length-matched gate trace is uniquely specified by its failed local equations.**
Fix all gate functions and an initial history. Replaying a mask gives a trace exactly
when scoring that trace gives the mask. For $n$ gates there are $\binom nj$ traces with
exactly $j$ local failures. This is a census before requiring the designated output to
accept. A zero-error prefix and an arbitrary nonzero mask are treated by the same inverse.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.7, Lemma 6.32, p. 112, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
book constrains each output by its gate inputs. The bijection and layer counts below are
additional facts about local equations, not a count of output witnesses. -/
theorem census (gs : List (List Bool → Bool)) (h : List Bool) (j : Nat) :
    (∀ ys bs, replay gs h bs=some ys ↔ errors gs h ys=some bs) ∧
    ((masks gs.length).filter (fun ys => (errors gs h ys).any (fun bs => bs.count true=j))).length=
      gs.length.choose j := by
  have inv (G : List (List Bool → Bool)) (s ys bs : List Bool) :
      replay G s bs=some ys ↔ errors G s ys=some bs := by
    induction G generalizing s ys bs with
    | nil => cases ys <;> cases bs <;> simp [replay,errors]
    | cons g G ih =>
      cases ys with
      | nil => cases bs <;> simp [replay,errors]
      | cons y ys => cases bs with
        | nil => simp [replay,errors]
        | cons b bs => cases e : g s <;> cases y <;> cases b <;> simp [replay,errors,e,ih]
  have cnt (G : List (List Bool → Bool)) (s : List Bool) (k : Nat) :
      ((masks G.length).filter (fun ys => (errors G s ys).any (fun bs => bs.count true=k))).length=
        G.length.choose k := by
    induction G generalizing s k with
    | nil => cases k <;> simp [masks,errors]
    | cons g G ih =>
      have lift (a : Bool) (w : List Bool) : errors (g::G) s (a::w)=
          (errors G (a::s) w).map ((a ^^ g s)::·) := rfl
      cases e : g s <;> cases k <;>
        simp [masks,List.filter_map,Function.comp_def,lift,e,Option.any_map,ih,
          Nat.choose_succ_succ]; omega
  exact ⟨inv gs h,cnt ..⟩

end GateDefects
