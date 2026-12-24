/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.List.FactorEnds
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Fixed-width paragraph layout with signed demerits

Words are indivisible. Each carries its original value, measured width, a gap to the
next word, and a policy and penalty for breaking immediately after it. Internal gaps
occupy space; the gap after the last word of a line does not. This is a fixed-width
model, not a model of stretchable glue, discretionary word splits, or a TeX engine.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.Paragraph

/-- **Permission at an internal word boundary.** A forced boundary must end a line;
a forbidden boundary must stay inside a line. The paragraph end is always a permissible
terminator, even when the last word has a forbidden ordinary break.

Source: boundary policy of the fixed-width model defined here. -/
inductive Break where
  /-- **The boundary can either break or continue.**

Source: optional internal break in this model. -/
  | optional
  /-- **A line may not end at this internal boundary.**

Source: forbidden internal break in this model. -/
  | forbid
  /-- **A line cannot continue over this boundary.**

Source: mandatory break in this model. -/
  | force
  deriving Repr, DecidableEq, Inhabited

/-- **An indivisible occurrence of an input word.** Its payload need not have decidable
equality. Widths, gaps and break costs belong to occurrences, not distinct word values.

Source: fixed-width data model introduced here. -/
structure Word (α : Type*) where
  /-- **Original input payload**, preserved verbatim when a line is rendered.

Source: occurrence representation here. -/
  text : α
  /-- **Width occupied by the word itself**, possibly zero.

Source: fixed-width measure here. -/
  width : ℕ
  /-- **Gap after the word**, charged in space only if another word follows on this line.

Source: internal-gap convention here. -/
  gap : ℕ
  /-- **Allowed, forbidden or mandatory break after this occurrence.**

Source: internal-boundary convention here. -/
  stop : Break
  /-- **Signed charge for an actual internal break immediately after this word.**

Source: demerit model here. -/
  fee : ℤ
  deriving Repr

/-- **Capacity and the two slack-cost policies.** Ordinary and final lines use the same
hard capacity. Their slack can be charged differently; setting the final cost to zero
does not allow an overlong final line.

Source: fixed-width objective defined here; a separate terminal cost is explicit. -/
structure Style where
  /-- **Maximum occupied width of every line.**

Source: model parameter here. -/
  cap : ℕ
  /-- **Demerit for unused space on a nonfinal line**, before the endpoint penalty.

Source: model parameter here. -/
  normal : ℕ → ℤ
  /-- **Demerit for unused space on the last line.** No internal-break fee is added.

Source: terminal convention here. -/
  final : ℕ → ℤ

variable {α : Type*}

/-- **Close a nonempty line at its last word.** The given width includes all its words
and only its internal gaps. `none` means either overflow or an illegal internal break;
negative demerits and zero are both valid scores.

Source: fixed-width closing rule defined here. -/
def finish (r : Style) (terminal : Bool) (last : Word α) (used : ℕ) : Option ℤ :=
  if used > r.cap then none else if terminal then some (r.final (r.cap-used)) else
    if last.stop = .forbid then none else some (r.normal (r.cap-used)+last.fee)

/-- **Measure and price a literal line, starting with an already-occupied width.**
When a word is not last, account for its following gap and check that its boundary can
be crossed. Empty lines are never accepted, including at zero capacity.

Source: literal line checker defined here. -/
def lineCost (r : Style) (terminal : Bool) (used : ℕ) : List (Word α) → Option ℤ
  | [] => none
  | [last] => finish r terminal last (used+last.width)
  | a::b::ls => if a.stop = .force then none else lineCost r terminal (used+a.width+a.gap) (b::ls)

/-- **A line contains exactly its words and internal gaps.** For a prefix followed by
its last word, cutting across any forced internal boundary is illegal. Otherwise the
width passed to the closing rule is the sum of all word widths and the gaps on the
prefix alone. The trailing gap is never charged.

Source: identity proved here from the literal fixed-width line checker. -/
theorem lineCost_snoc (r : Style) (terminal : Bool) (used : ℕ) (pre : List (Word α))
    (last : Word α) :
    lineCost r terminal used (pre++[last]) =
      if pre.any (fun a => a.stop == .force) then none else
        finish r terminal last
          (used+(pre.map Word.width).sum+(pre.map Word.gap).sum+last.width) := by
  induction pre generalizing used with
  | nil => simp [lineCost]
  | cons a pre ih =>
    have ne : pre++[last] ≠ [] := by simp
    have step : lineCost r terminal used (a::(pre++[last])) =
        if a.stop = .force then none else
          lineCost r terminal (used+a.width+a.gap) (pre++[last]) := by
      cases eq : pre++[last] with | nil => contradiction | cons => rfl
    rw [List.cons_append,step,ih]; by_cases forced : a.stop = .force <;>
      simp [forced,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

/-- **Demerits of a full partition into actual lines.** Every line must be nonempty;
ordinary line penalties and the final-line rule are applied once each where appropriate.
An empty paragraph split into no lines has cost zero.

Source: paragraph objective defined here as the sum of line charges. -/
def assess (r : Style) : List (List (Word α)) → Option ℤ
  | [] => some 0
  | l::ls => do return (← lineCost r ls.isEmpty 0 l) + (← assess r ls)

/-- **A successful layout has no empty lines.** In particular an empty remainder in a
successful layout represents the paragraph end, not trailing empty lines.

Source: consequence of the paragraph acceptance rule defined here. -/
theorem nonempty_lines {r : Style} {ls : List (List (Word α))} {k} (h : assess r ls = some k) :
    ∀ l ∈ ls, l ≠ [] := by
  induction ls generalizing k with
  | nil => simp
  | cons l ls ih =>
    cases a : lineCost r ls.isEmpty 0 l with
    | none => simp [assess,a] at h
    | some x =>
      cases b : assess r ls with
      | none => simp [assess,a,b] at h
      | some y =>
        intro q m; rcases List.mem_cons.mp m with rfl|m
        · intro eq; subst q; cases a
        · exact ih b _ m

/-- **An original layout witness.** The literal lines concatenate to exactly the input
in order; the original end offsets and total signed price are those of this same layout.

Source: specification for the paragraph optimizer proved here. -/
def Layout (r : Style) (xs : List (Word α)) (ends : List ℕ) (v : ℤ) :=
  ∃ ls, ls.flatten = xs ∧ List.factorEnds 0 ls = ends ∧ assess r ls = some v

end Cslib.Algorithms.Lean.Paragraph
