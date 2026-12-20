/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.CoreSpanners

/-! Boundary cases for the abstract semantics of document spanners. -/

open Cslib.Databases.DocumentSpanner

namespace Cslib.Databases.DocumentSpannerTest

private abbrev F := Formula Bool ℕ
private def letter (b : Bool) : F := .plain (.char b)
private def capture (x : ℕ) (b : Bool) : F := .bind x (letter b)

-- A variable can occur in both alternatives: only one branch occurs in each parse.
example : (Formula.alt (capture 0 true) (capture 0 false)).Functional := by
  intro w cs h x hx
  have hx' : x = 0 := by simpa [Formula.vars, capture, letter] using hx
  subst x
  rcases h with ⟨_, ⟨rfl, _⟩, rfl⟩ | ⟨_, ⟨rfl, _⟩, rfl⟩ <;> simp

-- A successful branch omitting the variable falsifies functionality.
example : ¬ (Formula.alt (capture 0 true) (letter false)).Functional := by
  intro h
  have hp : (Formula.alt (capture 0 true) (letter false)).Parses [false] (.whole 1) [] :=
    Or.inr ⟨rfl, by decide⟩
  simpa using h [false] [] hp 0 (by simp [Formula.vars, capture, letter])

-- A binding enclosing another binding of its own name is not legal syntax.
example : ¬ (Formula.bind 0 (capture 0 true)).WellFormed := by
  simp [Formula.WellFormed, Formula.vars, capture, letter]

private def first : Span 2 := ⟨(0, 1), by decide⟩
private def last : Span 2 := ⟨(1, 2), by decide⟩
private def leftEmpty : Span 2 := ⟨(0, 0), by decide⟩
private def rightEmpty : Span 2 := ⟨(2, 2), by decide⟩

-- Equality of endpoint pairs is strictly finer than equality of their extracted substrings.
example : first ≠ last ∧ first.text [true, true] = last.text [true, true] := by decide
example : leftEmpty ≠ rightEmpty ∧ leftEmpty.text [true, true] = rightEmpty.text [true, true] := by
  decide
example : (Span.whole 0).text ([] : List Bool) = [] := rfl

-- Both captures persist at their own absolute positions through concatenation.
example : (Formula.seq (capture 0 true) (capture 1 true)).Parses [true, true] (.whole 2)
    [(0, first), (1, last)] :=
  ⟨first, last, [(0, first)], [(1, last)], rfl, rfl, rfl,
    ⟨[], ⟨rfl, by decide⟩, rfl⟩, ⟨[], ⟨rfl, by decide⟩, rfl⟩, rfl⟩

-- The Boolean query obtained by projecting to no variables asks whether a parse exists.
example {V : Finset ℕ} (p : Representation Bool ℕ true V) (w : List Bool) :
    ((Representation.project (U := ∅) (Finset.empty_subset V) p).denote w).Nonempty ↔
      (p.denote w).Nonempty := Set.image_nonempty

-- A selection on a single column changes no tuple, even when an expression is not
-- syntactically selection-free.
example {V : Finset ℕ} (p : Representation Bool ℕ true V) (x : V) :
    (Representation.select rfl [x] p).denote = p.denote := by
  funext w
  ext t
  change (_ ∧ _) ↔ _
  constructor
  · exact And.left
  · intro ht
    refine ⟨ht, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at ha hb
    rw [ha, hb]

-- If the requested tuple has equal substrings on its selected columns, selection accepts
-- it regardless of whether the two spans have the same endpoints.
example {V : Finset ℕ} (p : Representation Bool ℕ true V) (x y : V) (w : List Bool)
    (t : V → Span w.length) :
    t ∈ (Representation.select rfl [x, y] p).denote w ↔
      t ∈ p.denote w ∧ (t x).text w = (t y).text w := by
  constructor
  · intro h
    exact ⟨h.1, h.2 x (by simp) y (by simp)⟩
  · rintro ⟨ht, he⟩
    refine ⟨ht, ?_⟩
    intro a ha b hb
    have ha' : a = x ∨ a = y := by simpa using ha
    have hb' : b = x ∨ b = y := by simpa using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all

-- On the same column set a join demands membership of the *same tuple* on both sides.
example {V : Finset ℕ} (p q : Representation Bool ℕ true V) (w : List Bool)
    (t : ↥(V ∪ V) → Span w.length) :
    t ∈ (p.join q).denote w ↔
      (fun x : V => t ⟨x.val, Finset.mem_union_left _ x.property⟩) ∈ p.denote w ∩ q.denote w :=
  Iff.rfl

-- Capturing the same empty span twice is still *two* binding occurrences.
example : ¬ (Formula.seq (.bind 0 (.plain .epsilon))
    (.bind 0 (.plain .epsilon)) : F).Functional := by
  intro h
  let s := Span.whole 0
  have hp : (Formula.seq (.bind 0 (.plain .epsilon)) (.bind 0 (.plain .epsilon)) : F).Parses
      [] s [(0, s), (0, s)] :=
    ⟨s, s, [(0, s)], [(0, s)], rfl, rfl, rfl,
      ⟨[], ⟨rfl, rfl⟩, rfl⟩, ⟨[], ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  have hcount := h [] [(0, s), (0, s)] hp 0 (by simp [Formula.vars])
  simp at hcount

-- Example 2.10: a formula with no parse is functional; no binding is required to succeed.
example : (Formula.bind 0 (.plain .zero) : F).Functional := by
  rintro w cs ⟨rest, ⟨_, h⟩, _⟩
  exact False.elim h

private def pairRGX : RGX Bool ℕ where
  formula := .seq (capture 0 true) (capture 1 true)
  wellFormed := by simp [Formula.WellFormed, Formula.vars, capture, letter]
  functional := by
    intro w cs h x hx
    obtain ⟨a, b, l, r, _, _, _, ⟨_, ⟨rfl, _⟩, rfl⟩, ⟨_, ⟨rfl, _⟩, rfl⟩, rfl⟩ := h
    have hx' : x = 0 ∨ x = 1 := by simpa [Formula.vars, capture, letter] using hx
    rcases hx' with rfl | rfl <;> simp

private abbrev cols := pairRGX.formula.vars
private def x₀ : cols := ⟨0, by decide⟩
private def x₁ : cols := ⟨1, by decide⟩
private def pairTuple (x : cols) : Span 2 := if x.val = 0 then first else last

-- End-to-end: the base extracts the two distinct positions of the repeated letter.
private theorem extracted : pairTuple ∈ pairRGX.denote [true, true] := by
  refine ⟨[(0, first), (1, last)], ?_, ?_⟩
  · exact ⟨first, last, [(0, first)], [(1, last)], rfl, rfl, rfl,
      ⟨[], ⟨rfl, by decide⟩, rfl⟩, ⟨[], ⟨rfl, by decide⟩, rfl⟩, rfl⟩
  · rintro ⟨x, hx⟩
    have hx' : x = 0 ∨ x = 1 := by simpa [pairRGX, Formula.vars, capture, letter] using hx
    rcases hx' with rfl | rfl <;> simp [pairTuple]

-- Equal text accepts the tuple although equality of the spans themselves would reject it.
example : pairTuple x₀ ≠ pairTuple x₁ ∧ pairTuple ∈
    (Representation.select rfl [x₀, x₁] (.atom pairRGX)).denote [true, true] := by
  refine ⟨by decide, extracted, ?_⟩
  intro x hx y hy
  have hx' : x = x₀ ∨ x = x₁ := by simpa using hx
  have hy' : y = x₀ ∨ y = x₁ := by simpa using hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> decide

private def plainRGX (r : RegularExpression Bool) : RGX Bool ℕ where
  formula := .plain r
  wellFormed := trivial
  functional := by intro w cs _ x hx; exact False.elim (Finset.notMem_empty x hx)

-- Regular and core describe denotations. A syntactic selection on no columns is vacuous.
example (r : RegularExpression Bool) :
    (Representation.select rfl [] (.atom (plainRGX r))).IsRegular := by
  refine ⟨.atom (plainRGX r), ?_⟩
  funext w
  ext t
  simp [Representation.denote]

-- Empty relations on different schemas can agree extensionally; comparing just the types
-- or formulas would distinguish these representations instead.
private def emptyCapture : RGX Bool ℕ where
  formula := .bind 0 (.plain .zero)
  wellFormed := by simp [Formula.WellFormed, Formula.vars]
  functional := by rintro w cs ⟨rest, ⟨_, h⟩, _⟩; exact False.elim h

example : (Representation.atom (plainRGX .zero) : Representation Bool ℕ true _).Equivalent
    (.atom emptyCapture) := by
  intro w
  ext t
  constructor
  · rintro ⟨u, ⟨_, ⟨_, h⟩, _⟩, _⟩
    exact False.elim h
  · rintro ⟨u, ⟨_, ⟨_, ⟨_, h⟩, _⟩, _⟩, _⟩
    exact False.elim h

-- Nested names return their own intervals even when the inner capture is empty.
example : (Formula.bind 0 (.seq (.bind 1 (.plain .epsilon)) (letter true)) : F).Parses
    [true] (.whole 1) [(0, .whole 1), (1, ⟨(0, 0), by decide⟩)] := by
  let z : Span 1 := ⟨(0, 0), by decide⟩
  exact ⟨[(1, z)], ⟨z, .whole 1, [(1, z)], [], rfl, rfl, rfl,
    ⟨[], ⟨rfl, rfl⟩, rfl⟩, ⟨rfl, by decide⟩, rfl⟩, rfl⟩

end Cslib.Databases.DocumentSpannerTest
