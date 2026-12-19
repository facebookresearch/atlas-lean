/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.FischerLadnerClosureRules

/-!
# Tests for Fischer–Ladner closure rules

This file checks `Cslib.PDL.isLeast_fischerLadnerClosure` on seven concrete scenarios:
1. Degenerate empty atom and label types (`Atom = Empty`, `Label = Empty`) with `φ = ⊥`: the
   least closed set containing `⊥` is `{⊥}`.
2. Atomic formula `φ = p`: `FL(p)` contains `p` and is contained in `{p}`.
3. Implication rule on `p → q`: both `p` and `q` belong to `FL(p → q)`.
4. Choice rule on `[a ∪ c]p`: both `[a]p` and `[c]p`, and `p` via the box rule, belong to
   `FL([a ∪ c]p)`.
5. Sequence rule on `[a; c]p`: `[a][c]p`, `[c]p` and `p` belong to `FL([a; c]p)`.
6. Iteration rule and uniqueness on `[a*]p`: showing `{[a*]p, [a][a*]p, p}` is also a least closed
   set containing `[a*]p` gives `FL([a*]p) = {[a*]p, [a][a*]p, p}` via `IsLeast.unique`.
7. Test inside iteration on `[(q?)*]p`: `[(q?)*]p` unfolds to `[q?][(q?)*]p`, and the test and box
   rules yield `q` and `p`.
-/

set_option autoImplicit false

open Cslib.PDL

namespace CSLibExtTest.Logics.PDL.FischerLadnerClosureRules

-- 1. Degenerate empty atom and label types with `φ = ⊥`.
example [DecidableEq (Formula Empty Empty)] :
    ((fischerLadnerClosure (Atom := Empty) (Label := Empty)).1 .bot : Set (Formula Empty Empty)) =
      {.bot} := by
  have h := isLeast_fischerLadnerClosure (Atom := Empty) (Label := Empty) .bot
  refine Set.Subset.antisymm ?_ ?_
  · refine h.2 ⟨Set.mem_singleton _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro θ ψ hmem; cases hmem
    · intro α ψ hmem; cases hmem
    · intro α β ψ hmem; cases hmem
    · intro α β ψ hmem; cases hmem
    · intro α ψ hmem; cases hmem
    · intro θ ψ hmem; cases hmem
  · exact Set.singleton_subset_iff.mpr h.1.1

-- 2. Atomic formula `φ = p`.
example {Atom Label : Type*} [DecidableEq (Formula Atom Label)] (p : Atom) :
    Formula.atom p ∈
        ((fischerLadnerClosure (Atom := Atom) (Label := Label)).1 (.atom p) :
          Set (Formula Atom Label)) ∧
      ((fischerLadnerClosure (Atom := Atom) (Label := Label)).1 (.atom p) :
          Set (Formula Atom Label)) ⊆ {.atom p} := by
  have h := isLeast_fischerLadnerClosure (Atom := Atom) (Label := Label) (.atom p)
  refine ⟨h.1.1, h.2 ⟨Set.mem_singleton _, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro θ ψ hmem; cases hmem
  · intro α ψ hmem; cases hmem
  · intro α β ψ hmem; cases hmem
  · intro α β ψ hmem; cases hmem
  · intro α ψ hmem; cases hmem
  · intro θ ψ hmem; cases hmem

-- 3. Implication rule on `p → q`.
example {Atom Label : Type*} [DecidableEq (Formula Atom Label)] (p q : Atom) :
    Formula.atom p ∈
        ((fischerLadnerClosure (Atom := Atom) (Label := Label)).1 (.imp (.atom p) (.atom q)) :
          Set (Formula Atom Label)) ∧
      Formula.atom q ∈
        ((fischerLadnerClosure (Atom := Atom) (Label := Label)).1 (.imp (.atom p) (.atom q)) :
          Set (Formula Atom Label)) := by
  have h := isLeast_fischerLadnerClosure (Atom := Atom) (Label := Label) (.imp (.atom p) (.atom q))
  exact h.1.2.1 (.atom p) (.atom q) h.1.1

-- 4. Choice and box rules on `[a ∪ c]p`.
example {Atom Label : Type*} [DecidableEq (Formula Atom Label)] (a c : Label) (p : Atom) :
    let fl : Set (Formula Atom Label) :=
      (fischerLadnerClosure (Atom := Atom) (Label := Label)).1
        (.box (.choice (.atomic a) (.atomic c)) (.atom p))
    Formula.box (.atomic a) (.atom p) ∈ fl ∧
      Formula.box (.atomic c) (.atom p) ∈ fl ∧
      Formula.atom p ∈ fl := by
  have h := isLeast_fischerLadnerClosure (Atom := Atom) (Label := Label)
    (.box (.choice (.atomic a) (.atomic c)) (.atom p))
  obtain ⟨ha, hc⟩ := h.1.2.2.2.1 (.atomic a) (.atomic c) (.atom p) h.1.1
  exact ⟨ha, hc, h.1.2.2.1 _ _ h.1.1⟩

-- 5. Sequence and box rules on `[a; c]p`.
example {Atom Label : Type*} [DecidableEq (Formula Atom Label)] (a c : Label) (p : Atom) :
    let fl : Set (Formula Atom Label) :=
      (fischerLadnerClosure (Atom := Atom) (Label := Label)).1
        (.box (.seq (.atomic a) (.atomic c)) (.atom p))
    Formula.box (.atomic a) (.box (.atomic c) (.atom p)) ∈ fl ∧
      Formula.box (.atomic c) (.atom p) ∈ fl ∧
      Formula.atom p ∈ fl := by
  have h := isLeast_fischerLadnerClosure (Atom := Atom) (Label := Label)
    (.box (.seq (.atomic a) (.atomic c)) (.atom p))
  have hseq := h.1.2.2.2.2.1 (.atomic a) (.atomic c) (.atom p) h.1.1
  have hc := h.1.2.2.1 (.atomic a) (.box (.atomic c) (.atom p)) hseq
  have hp := h.1.2.2.1 (.atomic c) (.atom p) hc
  exact ⟨hseq, hc, hp⟩

-- 6. Iteration rule and uniqueness on `[a*]p`.
example {Atom Label : Type*} [DecidableEq (Formula Atom Label)] (a : Label) (p : Atom) :
    ((fischerLadnerClosure (Atom := Atom) (Label := Label)).1
        (.box (.star (.atomic a)) (.atom p)) : Set (Formula Atom Label)) =
      {.box (.star (.atomic a)) (.atom p),
        .box (.atomic a) (.box (.star (.atomic a)) (.atom p)),
        .atom p} := by
  have h := isLeast_fischerLadnerClosure (Atom := Atom) (Label := Label)
    (.box (.star (.atomic a)) (.atom p))
  refine h.unique ⟨⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro θ ψ hmem; simp at hmem
  · intro α ψ hmem
    rcases hmem with h1 | h2 | h3
    · cases h1; simp
    · cases h2; simp
    · cases h3
  · intro α β ψ hmem; simp at hmem
  · intro α β ψ hmem; simp at hmem
  · intro α ψ hmem
    rcases hmem with h1 | h2 | h3
    · cases h1; simp
    · cases h2
    · cases h3
  · intro θ ψ hmem; simp at hmem
  · rintro S ⟨h0, -, hbox, -, -, hstar, -⟩ χ hχ
    rcases hχ with rfl | rfl | rfl
    · exact h0
    · exact hstar (.atomic a) (.atom p) h0
    · exact hbox _ _ h0

-- 7. Interaction of iteration, box, and test rules on `[(q?)*]p`.
example {Atom Label : Type*} [DecidableEq (Formula Atom Label)] (p q : Atom) :
    let fl : Set (Formula Atom Label) :=
      (fischerLadnerClosure (Atom := Atom) (Label := Label)).1
        (.box (.star (.test (.atom q))) (.atom p))
    Formula.box (.test (.atom q)) (.box (.star (.test (.atom q))) (.atom p)) ∈ fl ∧
      Formula.atom q ∈ fl ∧
      Formula.atom p ∈ fl := by
  have h := isLeast_fischerLadnerClosure (Atom := Atom) (Label := Label)
    (.box (.star (.test (.atom q))) (.atom p))
  have hunfold := h.1.2.2.2.2.2.1 (.test (.atom q)) (.atom p) h.1.1
  have hq := h.1.2.2.2.2.2.2 (.atom q) _ hunfold
  have hp := h.1.2.2.1 _ _ h.1.1
  exact ⟨hunfold, hq, hp⟩

end CSLibExtTest.Logics.PDL.FischerLadnerClosureRules
