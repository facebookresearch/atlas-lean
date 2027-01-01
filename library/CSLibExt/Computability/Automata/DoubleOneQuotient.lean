/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # Fourteen memory states, ten reachable states, three right languages -/

@[expose] public section
namespace DoubleOne

private def lastOne (q : Fin 7) := decide (q.val = 2 ∨ q.val = 4 ∨ q.val = 6)
private def push (q : Fin 7) (b : Bool) : Fin 7 :=
  if q = 0 then (if b then 2 else 1) else if lastOne q then (if b then 6 else 5)
  else (if b then 4 else 3)

/-- **A found flag and a two-letter suffix buffer.**
The suffix codes 0 through 6 encode the empty suffix, the one-bit suffixes 0 and 1, then
00, 01, 10 and 11. A true flag remembers a completed 11. A new one immediately following
a one sets the flag. Initially the buffer is empty and the flag is false. The accepting states
are exactly those whose flag is true. Input letters are Booleans, with true read as 1 and false
as 0.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§§3.5.1–3.5.2, pp. 7–9, and §3.10, pp. 19–20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This implements the
flag-and-buffer transition table of the worked example. -/
@[no_expose] def machine : DFA Bool (Bool × Fin 7) where
  start := (false,0)
  accept := {p | p.1 = true}
  step p b := (p.1 || (lastOne p.2 && b),push p.2 b)

private def live (p : Bool × Fin 7) :=
  if p.1 then decide (3 ≤ p.2.val) else decide (p.2.val ≠ 6)
private def access (p : Bool × Fin 7) : List Bool :=
  if p.1 then match p.2.val with
    | 3 => [true,true,false,false] | 4 => [true,true,false,true]
    | 5 => [true,true,false] | _ => [true,true]
  else match p.2.val with
    | 0 => [] | 1 => [false] | 2 => [true] | 3 => [false,false]
    | 4 => [false,true] | _ => [true,false]

private def cls (p : Bool × Fin 7) : Fin 3 := if p.1 then 2 else if lastOne p.2 then 1 else 0
private def next (q : Fin 3) (b : Bool) : Fin 3 :=
  if q = 2 then 2 else if b then (if q = 1 then 2 else 1) else 0
private theorem morph : ∀ p b, cls (machine.step p b) = next (cls p) b := by decide
private theorem accept_cls : ∀ p : Bool × Fin 7, p.1 = true ↔ cls p = 2 := by decide
private theorem walk (q : Bool × Fin 7) (w : List Bool) :
    cls (machine.evalFrom q w) = w.foldl next (cls q) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => rw [DFA.evalFrom_cons,ih,morph]; rfl

private def factor : List Bool → Prop
  | [] => False
  | b :: w => (b = true ∧ w.head? = some true) ∨ factor w

private theorem residual (w : List Bool) (q : Fin 3) : w.foldl next q = 2 ↔
    q = 2 ∨ (q = 1 ∧ w.head? = some true) ∨ factor w := by
  induction w generalizing q with
  | nil => simp [factor]
  | cons b w ih => rw [List.foldl_cons,ih]; fin_cases q <;> cases b <;> simp [next,factor]

/-- **The ten reachable memory states have precisely three continuation classes.**
Exactly six false-flag suffixes and four true-flag suffixes are reachable: the reachable states
are exactly the false-flag states whose suffix is not 11 and the true-flag states whose suffix
has two letters. Two memory states
agree on all future acceptance tests exactly when they agree both on current acceptance and
on acceptance after one more one. These two tests distinguish all three reachable classes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§§3.5.1–3.5.2, pp. 7–9, and §3.10, pp. 19–20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The table and
minimization are given in the source; the access words and complete continuation criterion are
verified here. -/
theorem quotient :
    (∀ p : Bool × Fin 7, (∃ w, machine.eval w = p) ↔
      (if p.1 then 3 ≤ p.2.val else p.2.val ≠ 6)) ∧
    (∀ p q : Bool × Fin 7, machine.acceptsFrom p = machine.acceptsFrom q ↔
      (p.1 = q.1 ∧ (machine.step p true).1 = (machine.step q true).1)) := by
  constructor
  · have closed : ∀ p b, live p = true → live (machine.step p b) = true := by decide
    have reach (p) (w : List Bool) (h : live p = true) : live (machine.evalFrom p w) = true := by
      induction w generalizing p with
      | nil => exact h
      | cons b w ih => exact ih _ (closed _ _ h)
    have seeds : ∀ p, live p = true → machine.eval (access p) = p := by decide
    intro p; have iffLive : live p = true ↔ (if p.1 then 3 ≤ p.2.val else p.2.val ≠ 6) := by
      cases p with | mk b i => cases b <;> simp [live]
    constructor
    · rintro ⟨w,hw⟩; apply iffLive.1; rw [←hw]; exact reach _ w rfl
    · intro h; exact ⟨access p,seeds _ (iffLive.2 h)⟩
  · intro p q; constructor
    · intro h
      have e (w : List Bool) := Set.ext_iff.mp h w
      exact ⟨Bool.eq_iff_iff.mpr (e []),Bool.eq_iff_iff.mpr (e [true])⟩
    · rintro ⟨a,b⟩
      have key : ∀ p q, p.1 = q.1 → (machine.step p true).1 = (machine.step q true).1 →
          cls p = cls q := by decide
      ext w; change (machine.evalFrom p w).1 = true ↔ (machine.evalFrom q w).1 = true
      rw [accept_cls,accept_cls,walk,walk,key p q a b]

/-- **Acceptance from the initial state detects consecutive ones.**
A word is accepted exactly when it splits around a contiguous pair of ones. A single one
at either end of a word is not sufficient.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§§3.5.1–3.5.2, pp. 7–9, and §3.10, pp. 19–20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This relates the
transition table directly to the factor language. -/
theorem accepts_iff (w : List Bool) : w ∈ machine.accepts ↔ ∃ u v, w = u ++ true::true::v := by
  have spec (s : List Bool) : factor s ↔ ∃ u v, s = u ++ true::true::v := by
    induction s with
    | nil => simp [factor]
    | cons b s ih =>
      constructor
      · rintro (⟨rfl,h⟩|h)
        · cases s with | nil => contradiction | cons a s => cases h; exact ⟨[],s,rfl⟩
        · obtain ⟨u,v,rfl⟩ := ih.1 h; exact ⟨b::u,v,rfl⟩
      · rintro ⟨u,v,e⟩; cases u with
        | nil => cases e; exact Or.inl ⟨rfl,rfl⟩
        | cons a u => exact Or.inr (ih.2 ⟨u,v,(List.cons.inj e).2⟩)
  change (machine.evalFrom (false,0) w).1 = true ↔ _
  rw [accept_cls,walk,residual]; simpa [cls,lastOne] using spec w

end DoubleOne
