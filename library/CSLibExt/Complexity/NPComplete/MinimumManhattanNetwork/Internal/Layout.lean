/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadgets
public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetworkDefs
public import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
public import Mathlib.Data.Nat.Count
import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Eval.Tables
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.InfiniteWord.GeneralizedThueMorseSequence

/-!
# The instance built from a MONOTONE 3-SAT formula

`Layout.build` builds an instance of MINIMUM MANHATTAN NETWORK from a MONOTONE 3-SAT instance. This
file has the positions of the gadgets and the strips that join them, with the facts about them that
make the layout a plan; the terminals and the bound of the instance; and satisfiability of the
formula in terms of the lines of the layout (`Layout.feasible_iff_sat`).

The gadgets are those of Chin, Guo and Sun (see `Gadgets`); the positions given here are our own.
-/

/-!
## The layout of the gadgets

A formula with `m` clauses of three literals enters the layout only through the function `lit`
sending each of its `3 m` literal positions `p` (the literal `p % 3` of the clause `p / 3`) to one
of `6 m` literal lines; the lines `2 v` and `2 v + 1` stand for a variable and its negation.

Every line `t` is a chain of gadgets going down and to the right: a DUMMY `dum t`, one SPLITTER
`spl p` for every position `p` on the line, in order, and a bottom gadget `bot t`, which is the
second TURN for even `t` and a NEGATOR for odd `t`. The bottom gadgets of `2 v` and `2 v + 1` are
joined by a horizontal strip. Every clause `j` has a TURN `trn j`, an ADAPTOR `adb j`, a CLAUSE
`cls j`, an ADAPTOR `ada j` and a NEGATOR `neg j`, to the right of all lines. A strip is named by
its lower left gadget: the strip on the left of `α` leads to `up α` and the strip at the bottom of
`α` leads to `rt α`. Coordinates are in units of the source.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

open Gadget

/-- The names of the gadgets: `dum t` is the DUMMY and `bot t` the bottom gadget (a TURN for even
`t`, a NEGATOR for odd `t`) of the line `t`, `spl p` is the SPLITTER of the literal position `p`,
and `trn j`, `adb j`, `cls j`, `ada j` and `neg j` are the TURN, the second ADAPTOR, the CLAUSE, the
first ADAPTOR and the NEGATOR of the clause `j`. -/
public inductive Addr
  | dum (t : ℕ)
  | spl (p : ℕ)
  | bot (t : ℕ)
  | trn (j : ℕ)
  | adb (j : ℕ)
  | cls (j : ℕ)
  | ada (j : ℕ)
  | neg (j : ℕ)
  deriving DecidableEq

/-- The number of positions below `p` on the line `t`, where `lit` gives the line of every literal
position. -/
@[expose] public def before (lit : ℕ → ℕ) (t p : ℕ) : ℕ := Nat.count (fun q => lit q = t) p

/-- The last position below `p` on the line `t`, if there is one, where `lit` gives the line of
every literal position. -/
@[expose] public def prev (lit : ℕ → ℕ) (t : ℕ) : ℕ → Option ℕ
  | 0 => none
  | p + 1 => if lit p = t then some p else prev lit t p

/-- The gadget belongs to the layout of a formula with `m` clauses: the line in its name is below
`6 m`, the literal position below `3 m`, or the clause below `m`. -/
@[expose] public def Valid (m : ℕ) : Addr → Prop
  | .dum t => t < 6 * m
  | .spl p => p < 3 * m
  | .bot t => t < 6 * m
  | .trn j => j < m
  | .adb j => j < m
  | .cls j => j < m
  | .ada j => j < m
  | .neg j => j < m

/-- The shape of a gadget of the layout. -/
@[expose] public def shape : Addr → Shape
  | .dum _ => dummy
  | .spl _ => splitter
  | .bot t => if t % 2 = 0 then turnB else negator
  | .trn _ => turnA
  | .adb _ => adaptorB
  | .cls _ => clause
  | .ada _ => adaptorA
  | .neg _ => negator

/-- The width of the range of abscissae that the layout sets aside for each line. -/
@[expose] public def slab (m : ℕ) : ℕ := 126 * m + 200

/-- The left end of the range of abscissae that the layout sets aside for the clause `j`. -/
@[expose] public def clauseX (m j : ℕ) : ℕ := 100 + slab m * (6 * m) + 600 * j

/-- The height at which the SPLITTER of the third literal of the clause `j` stands, from which the
heights of the other gadgets of the clause are counted. -/
@[expose] public def clauseY (m j : ℕ) : ℕ := 200 + 600 * m + 800 * (m - 1 - j)

/-- The abscissa of the lower left corner of a gadget of the layout, in units of the source. -/
@[expose] public def X (m : ℕ) (lit : ℕ → ℕ) : Addr → ℕ
  | .dum t => 100 + slab m * t
  | .spl p => 130 + slab m * lit p + 42 * before lit (lit p) p
  | .bot t => 130 + slab m * t + 42 * before lit t (3 * m)
  | .trn j => clauseX m j + 160
  | .adb j => clauseX m j
  | .cls j => clauseX m j + 200
  | .ada j => clauseX m j + 260
  | .neg j => clauseX m j + 292

/-- The ordinate of the lower left corner of a gadget of the layout, in units of the source. -/
@[expose] public def Y (m : ℕ) : Addr → ℕ
  | .dum t => 200 + 1400 * m + 200 * t
  | .spl p => clauseY m (p / 3) + if p % 3 = 0 then 600 else if p % 3 = 1 then 400 else 0
  | .bot t => if t % 2 = 0 then 200 + 200 * (t / 2) else 140 + 200 * (t / 2)
  | .trn j => clauseY m j + 560
  | .adb j => clauseY m j + 368
  | .cls j => clauseY m j + 328
  | .ada j => clauseY m j + 200
  | .neg j => clauseY m j - 60

/-- The width of the bounding box of the layout, in units of the source. -/
@[expose] public def boxW (m : ℕ) : ℕ := 200 + slab m * (6 * m) + 600 * m

/-- The height of the bounding box of the layout, in units of the source. -/
@[expose] public def boxH (m : ℕ) : ℕ := 300 + 2600 * m

/-- The gadget at the upper end of the strip on the left of a gadget, if there is such a strip. -/
@[expose] public def up (m : ℕ) (lit : ℕ → ℕ) : Addr → Option Addr
  | .spl p => some (((prev lit (lit p) p).map .spl).getD (.dum (lit p)))
  | .bot t => some (((prev lit t (3 * m)).map .spl).getD (.dum t))
  | .cls j => some (.trn j)
  | .ada j => some (.cls j)
  | .neg j => some (.ada j)
  | _ => none

/-- The gadget at the right end of the strip at the bottom of a gadget, if there is such a strip. -/
@[expose] public def rt : Addr → Option Addr
  | .spl p => some (if p % 3 = 0 then .trn (p / 3) else if p % 3 = 1 then .adb (p / 3)
      else .neg (p / 3))
  | .bot t => if t % 2 = 0 then some (.bot (t + 1)) else none
  | .adb j => some (.cls j)
  | _ => none

/-- The width of the strip on the left of a gadget that has one: `10` for the first ADAPTOR and `20`
for the others. -/
@[expose] public def upWidth : Addr → ℕ
  | .ada _ => 10
  | _ => 20

/-- The width of the strip at the bottom of a gadget that has one: `10` for the second ADAPTOR and
`20` for the others. -/
@[expose] public def rtWidth : Addr → ℕ
  | .adb _ => 10
  | _ => 20

/-! ### Positions on a line -/

/-- The number of positions below `p + 1` on the line `t` is the number of those below `p`, plus one
if `p` itself is on this line. -/
public theorem before_succ (lit : ℕ → ℕ) (t p : ℕ) :
    before lit t (p + 1) = before lit t p + if lit p = t then 1 else 0 :=
  Nat.count_succ _ p

-- A position on the line `t` counts for all later positions.
theorem before_lt {lit : ℕ → ℕ} {t p q : ℕ} (hp : lit p = t) (h : p < q) :
    before lit t p + 1 ≤ before lit t q :=
  Nat.count_strict_mono (p := fun q => lit q = t) hp h

theorem prev_eq_none {lit : ℕ → ℕ} {t : ℕ} : ∀ {p : ℕ}, prev lit t p = none → before lit t p = 0
  | 0, _ => rfl
  | p + 1, h => by
    rw [prev] at h
    split_ifs at h with hp
    rw [before_succ, ite_eq_right hp, prev_eq_none h]

/-- If `q` is the last position below `p` on the line `t`, then `q < p`, `q` is on this line, and
the line has exactly one more position below `p` than below `q`. -/
public theorem prev_eq_some {lit : ℕ → ℕ} {t : ℕ} : ∀ {p q : ℕ}, prev lit t p = some q →
    q < p ∧ lit q = t ∧ before lit t p = before lit t q + 1
  | 0, _, h => by simp [prev] at h
  | p + 1, q, h => by
    rw [prev] at h
    split_ifs at h with hp
    · obtain rfl : p = q := by simpa using h
      exact ⟨Nat.lt_succ_self p, hp, by rw [before_succ, ite_eq_left hp]⟩
    · obtain ⟨h₁, h₂, h₃⟩ := prev_eq_some h
      exact ⟨by omega, h₂, by rw [before_succ, ite_eq_right hp, h₃]⟩

-- The previous position on a line is the one with the count one less.
theorem prev_of_before {lit : ℕ → ℕ} {t p q : ℕ} (hq : lit q = t)
    (hb : before lit t p = before lit t q + 1) : prev lit t p = some q := by
  cases hp : prev lit t p with
  | none =>
    have := prev_eq_none hp
    omega
  | some r =>
    obtain ⟨h₁, h₂, h₃⟩ := prev_eq_some hp
    rcases lt_trichotomy q r with hlt | rfl | hlt
    · have := before_lt hq hlt
      omega
    · rfl
    · have := before_lt h₂ hlt
      omega

theorem prev_of_before_eq_zero {lit : ℕ → ℕ} {t p : ℕ} (h : before lit t p = 0) :
    prev lit t p = none := by
  cases hp : prev lit t p with
  | none => rfl
  | some r =>
    have := (prev_eq_some hp).2.2
    omega

/-! ### Geometry of the layout -/

theorem slab_mul_lt {m t t' : ℕ} (h : t < t') : slab m * t + slab m ≤ slab m * t' := by
  have := Nat.mul_le_mul_left (slab m) (Nat.succ_le_of_lt h)
  rwa [Nat.mul_succ] at this

/-- If all `3 m` literal positions are on lines below `6 m`, the gadget at the upper end of a
vertical strip that starts at a gadget of the layout belongs to the layout. -/
public theorem Addr.up_valid {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m) {α β : Addr}
    (hα : Valid m α) (h : up m lit α = some β) : Valid m β := by
  cases α with
  | dum t => simp [up] at h
  | spl p =>
    simp only [up, Option.some.injEq] at h
    simp only [Valid] at hα
    cases hp : prev lit (lit p) p with
    | none => rw [hp] at h; subst h; exact hlit p hα
    | some q =>
      rw [hp] at h; subst h
      have := (prev_eq_some hp).1
      simp only [Option.map_some, Option.getD_some, Valid]; omega
  | bot t =>
    simp only [up, Option.some.injEq] at h
    cases hp : prev lit t (3 * m) with
    | none => rw [hp] at h; subst h; exact hα
    | some q =>
      rw [hp] at h; subst h
      exact (prev_eq_some hp).1
  | trn j => simp [up] at h
  | adb j => simp [up] at h
  | cls j => simp only [up, Option.some.injEq] at h; subst h; exact hα
  | ada j => simp only [up, Option.some.injEq] at h; subst h; exact hα
  | neg j => simp only [up, Option.some.injEq] at h; subst h; exact hα

/-- The gadget at the right end of a horizontal strip that starts at a gadget of the layout belongs
to the layout. -/
public theorem Addr.rt_valid {m : ℕ} {α β : Addr} (hα : Valid m α) (h : rt α = some β) :
    Valid m β := by
  cases α with
  | dum t => simp [rt] at h
  | spl p =>
    simp only [rt, Option.some.injEq] at h
    simp only [Valid] at hα
    split_ifs at h <;> subst h <;> simp only [Valid] <;> omega
  | bot t =>
    simp only [rt] at h
    simp only [Valid] at hα
    split_ifs at h
    simp only [Option.some.injEq] at h
    subst h; simp only [Valid]; omega
  | trn j => simp [rt] at h
  | adb j => simp only [rt, Option.some.injEq] at h; subst h; exact hα
  | cls j => simp [rt] at h
  | ada j => simp [rt] at h
  | neg j => simp [rt] at h

/-- The right border of the strip on the left of a gadget has the same abscissa as the right side of
its upper gadget. -/
public theorem X_up {m : ℕ} {lit : ℕ → ℕ} {α β : Addr} (h : up m lit α = some β) :
    X m lit α + upWidth α = X m lit β + (shape β).W := by
  cases α with
  | dum t => simp [up] at h
  | spl p =>
    simp only [up, Option.some.injEq] at h
    cases hp : prev lit (lit p) p with
    | none =>
      rw [hp] at h; subst h
      simp [X, shape, dummy, upWidth, prev_eq_none hp]; omega
    | some q =>
      rw [hp] at h; subst h
      obtain ⟨-, h₂, h₃⟩ := prev_eq_some hp
      simp only [Option.map_some, Option.getD_some, X, shape, splitter, upWidth, h₂, h₃]; omega
  | bot t =>
    simp only [up, Option.some.injEq] at h
    cases hp : prev lit t (3 * m) with
    | none =>
      rw [hp] at h; subst h
      simp [X, shape, dummy, upWidth, prev_eq_none hp]; omega
    | some q =>
      rw [hp] at h; subst h
      obtain ⟨-, h₂, h₃⟩ := prev_eq_some hp
      simp only [Option.map_some, Option.getD_some, X, shape, splitter, upWidth, h₂, h₃]; omega
  | trn j => simp [up] at h
  | adb j => simp [up] at h
  | cls j => simp only [up, Option.some.injEq] at h; subst h; simp [X, shape, turnA, upWidth]
  | ada j => simp only [up, Option.some.injEq] at h; subst h; simp [X, shape, clause, upWidth]
  | neg j => simp only [up, Option.some.injEq] at h; subst h; simp [X, shape, adaptorA, upWidth]

/-- The upper border of the strip at the bottom of a gadget has the same ordinate as the upper side
of its right gadget. -/
public theorem Y_rt {m : ℕ} {α β : Addr} (h : rt α = some β) :
    Y m α + rtWidth α = Y m β + (shape β).H := by
  cases α with
  | dum t => simp [rt] at h
  | spl p =>
    simp only [rt, Option.some.injEq] at h
    split_ifs at h with h₁ h₂ <;> subst h <;>
      simp [Y, shape, turnA, adaptorB, negator, rtWidth, h₁, clauseY]
    · simp [h₂]
    · simp [h₂]; omega
  | bot t =>
    simp only [rt] at h
    split_ifs at h with h₁
    simp only [Option.some.injEq] at h
    subst h
    have h₂ : ¬ (t + 1) % 2 = 0 := by omega
    have h₃ : (t + 1) / 2 = t / 2 := by omega
    simp only [Y, shape, h₁, h₂, h₃, ↓reduceIte, negator, rtWidth]; omega
  | trn j => simp [rt] at h
  | adb j => simp only [rt, Option.some.injEq] at h; subst h; simp [Y, shape, clause, rtWidth]
  | cls j => simp [rt] at h
  | ada j => simp [rt] at h
  | neg j => simp [rt] at h

-- The line to which a gadget belongs. The gadgets of the clauses belong to none.
def lineOf (lit : ℕ → ℕ) : Addr → Option ℕ
  | .dum t => some t
  | .spl p => some (lit p)
  | .bot t => some t
  | _ => none

-- A gadget of a line lies in the column slab of the line.
theorem X_of_lineOf {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m) {α : Addr}
    (hα : Valid m α) {t : ℕ} (h : lineOf lit α = some t) :
    t < 6 * m ∧ 100 + slab m * t ≤ X m lit α ∧
      X m lit α + (shape α).W ≤ 210 + slab m * t + 126 * m := by
  cases α with
  | dum t' =>
    obtain rfl : t' = t := by simpa [lineOf] using h
    exact ⟨hα, by simp only [X]; omega, by simp only [X, shape, dummy]; omega⟩
  | spl p =>
    obtain rfl : lit p = t := by simpa [lineOf] using h
    simp only [Valid] at hα
    have : before lit (lit p) p ≤ p := Nat.count_le _
    exact ⟨hlit p hα, by simp only [X]; omega, by simp only [X, shape, splitter]; omega⟩
  | bot t' =>
    obtain rfl : t' = t := by simpa [lineOf] using h
    have : before lit t' (3 * m) ≤ 3 * m := Nat.count_le _
    refine ⟨hα, by simp only [X]; omega, ?_⟩
    simp only [X, shape]
    split_ifs <;> simp only [turnB, negator] <;> omega
  | trn j => simp [lineOf] at h
  | adb j => simp [lineOf] at h
  | cls j => simp [lineOf] at h
  | ada j => simp [lineOf] at h
  | neg j => simp [lineOf] at h

-- The gadgets of the clauses lie to the right of all column slabs.
theorem X_of_lineOf_eq_none {m : ℕ} {lit : ℕ → ℕ} {α : Addr} (h : lineOf lit α = none) :
    100 + slab m * (6 * m) ≤ X m lit α := by
  cases α <;> simp [lineOf] at h <;> simp only [X, clauseX] <;> omega

-- Two different gadgets of one line not joined by a vertical strip have disjoint projections to the
-- horizontal axis.
theorem X_separated_line {m : ℕ} {lit : ℕ → ℕ} {t : ℕ} {α β : Addr} (hα : Valid m α)
    (hβ : Valid m β) (hne : α ≠ β) (h₁ : up m lit α ≠ some β) (h₂ : up m lit β ≠ some α)
    (hlα : lineOf lit α = some t) (hlβ : lineOf lit β = some t) :
    X m lit α + (shape α).W < X m lit β ∨ X m lit β + (shape β).W < X m lit α := by
  cases α with
  | dum t₁ =>
    obtain rfl : t₁ = t := by simpa [lineOf] using hlα
    cases β with
    | dum t₂ =>
      obtain rfl : t₂ = t₁ := by simpa [lineOf] using hlβ
      exact absurd rfl hne
    | spl p =>
      obtain rfl : lit p = t₁ := by simpa [lineOf] using hlβ
      rcases Nat.eq_zero_or_pos (before lit (lit p) p) with h0 | h0
      · exact absurd (by simp [up, prev_of_before_eq_zero h0]) h₂
      · left; simp only [X, shape, dummy]; omega
    | bot t₂ =>
      obtain rfl : t₂ = t₁ := by simpa [lineOf] using hlβ
      rcases Nat.eq_zero_or_pos (before lit t₂ (3 * m)) with h0 | h0
      · exact absurd (by simp [up, prev_of_before_eq_zero h0]) h₂
      · left; simp only [X, shape, dummy]; omega
    | _ => simp [lineOf] at hlβ
  | spl p =>
    obtain rfl : lit p = t := by simpa [lineOf] using hlα
    simp only [Valid] at hα
    cases β with
    | dum t₂ =>
      obtain rfl : t₂ = lit p := by simpa [lineOf] using hlβ
      rcases Nat.eq_zero_or_pos (before lit (lit p) p) with h0 | h0
      · exact absurd (by simp [up, prev_of_before_eq_zero h0]) h₁
      · right; simp only [X, shape, dummy]; omega
    | spl q =>
      have hq : lit q = lit p := by simpa [lineOf] using hlβ
      simp only [Valid] at hβ
      have hpq : p ≠ q := by rintro rfl; exact hne rfl
      rcases Nat.lt_or_gt_of_ne hpq with h | h
      · left
        have h3 := before_lt (lit := lit) (t := lit p) rfl h
        rcases Nat.lt_or_ge (before lit (lit p) p + 1) (before lit (lit p) q) with h4 | h4
        · simp only [X, shape, splitter, hq]; omega
        · exact absurd (by
            simp [up, hq, prev_of_before (t := lit p) (p := q) (q := p) rfl (by omega)]) h₂
      · right
        have h3 := before_lt hq h
        rcases Nat.lt_or_ge (before lit (lit p) q + 1) (before lit (lit p) p) with h4 | h4
        · simp only [X, shape, splitter, hq]; omega
        · exact absurd (by simp [up, prev_of_before (p := p) hq (by omega)]) h₁
    | bot t₂ =>
      obtain rfl : t₂ = lit p := by simpa [lineOf] using hlβ
      left
      have h3 := before_lt (lit := lit) (t := lit p) rfl hα
      rcases Nat.lt_or_ge (before lit (lit p) p + 1) (before lit (lit p) (3 * m)) with h4 | h4
      · simp only [X, shape, splitter]; omega
      · exact absurd (by
          simp [up, prev_of_before (t := lit p) (p := 3 * m) (q := p) rfl (by omega)]) h₂
    | _ => simp [lineOf] at hlβ
  | bot t₁ =>
    obtain rfl : t₁ = t := by simpa [lineOf] using hlα
    cases β with
    | dum t₂ =>
      obtain rfl : t₂ = t₁ := by simpa [lineOf] using hlβ
      rcases Nat.eq_zero_or_pos (before lit t₂ (3 * m)) with h0 | h0
      · exact absurd (by simp [up, prev_of_before_eq_zero h0]) h₁
      · right; simp only [X, shape, dummy]; omega
    | spl q =>
      obtain rfl : lit q = t₁ := by simpa [lineOf] using hlβ
      simp only [Valid] at hβ
      right
      have h3 := before_lt (lit := lit) (t := lit q) rfl hβ
      rcases Nat.lt_or_ge (before lit (lit q) q + 1) (before lit (lit q) (3 * m)) with h4 | h4
      · simp only [X, shape, splitter]; omega
      · exact absurd (by
          simp [up, prev_of_before (t := lit q) (p := 3 * m) (q := q) rfl (by omega)]) h₁
    | bot t₂ =>
      obtain rfl : t₂ = t₁ := by simpa [lineOf] using hlβ
      exact absurd rfl hne
    | _ => simp [lineOf] at hlβ
  | _ => simp [lineOf] at hlα

-- Two different gadgets of the clauses not joined by a vertical strip have disjoint projections to
-- the horizontal axis.
theorem X_separated_clause {m : ℕ} {lit : ℕ → ℕ} {α β : Addr} (hne : α ≠ β)
    (h₁ : up m lit α ≠ some β) (h₂ : up m lit β ≠ some α) (hlα : lineOf lit α = none)
    (hlβ : lineOf lit β = none) :
    X m lit α + (shape α).W < X m lit β ∨ X m lit β + (shape β).W < X m lit α := by
  cases α <;> simp [lineOf] at hlα <;> cases β <;> simp [lineOf] at hlβ <;>
    simp only [up, ne_eq, Option.some.injEq, Addr.trn.injEq, Addr.adb.injEq, Addr.cls.injEq,
      Addr.ada.injEq, Addr.neg.injEq, reduceCtorEq, not_false_eq_true] at hne h₁ h₂ <;>
    simp only [X, clauseX, shape, turnA, adaptorA, adaptorB, clause, negator] <;> omega

/-- If all `3 m` literal positions are on lines below `6 m`, two different gadgets of the layout
that no vertical strip joins have disjoint ranges of abscissae. -/
public theorem X_separated {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m) {α β : Addr}
    (hα : Valid m α) (hβ : Valid m β) (hne : α ≠ β) (h₁ : up m lit α ≠ some β)
    (h₂ : up m lit β ≠ some α) :
    X m lit α + (shape α).W < X m lit β ∨ X m lit β + (shape β).W < X m lit α := by
  have hs : slab m = 126 * m + 200 := rfl
  rcases hlα : lineOf lit α with _ | t
  · rcases hlβ : lineOf lit β with _ | t'
    · exact X_separated_clause hne h₁ h₂ hlα hlβ
    · right
      obtain ⟨ht, -, h⟩ := X_of_lineOf hlit hβ hlβ
      have h' := X_of_lineOf_eq_none (m := m) hlα
      have := slab_mul_lt (m := m) ht
      omega
  · obtain ⟨ht, h, h'⟩ := X_of_lineOf hlit hα hlα
    rcases hlβ : lineOf lit β with _ | t'
    · left
      have h'' := X_of_lineOf_eq_none (m := m) hlβ
      have := slab_mul_lt (m := m) ht
      omega
    · obtain ⟨ht', h₃, h₄⟩ := X_of_lineOf hlit hβ hlβ
      rcases lt_trichotomy t t' with hlt | rfl | hlt
      · left; have := slab_mul_lt (m := m) hlt; omega
      · exact X_separated_line hα hβ hne h₁ h₂ hlα hlβ
      · right; have := slab_mul_lt (m := m) hlt; omega

/-- Two different gadgets of the layout that no horizontal strip joins have disjoint ranges of
ordinates. -/
public theorem Y_separated {m : ℕ} {α β : Addr} (hα : Valid m α) (hβ : Valid m β) (hne : α ≠ β)
    (h₁ : rt α ≠ some β) (h₂ : rt β ≠ some α) :
    Y m α + (shape α).H < Y m β ∨ Y m β + (shape β).H < Y m α := by
  cases α <;> cases β <;> simp only [Valid] at hα hβ
  all_goals simp only [rt, ne_eq] at h₁ h₂
  all_goals simp only [ne_eq, Addr.dum.injEq, Addr.spl.injEq, Addr.bot.injEq, Addr.trn.injEq,
    Addr.adb.injEq, Addr.cls.injEq, Addr.ada.injEq, Addr.neg.injEq, reduceCtorEq] at hne
  all_goals simp only [Y, clauseY, shape]
  all_goals try split_ifs at h₁ h₂ ⊢
  all_goals simp only [Option.some.injEq, Addr.bot.injEq, Addr.trn.injEq, Addr.adb.injEq,
    Addr.cls.injEq, Addr.neg.injEq, reduceCtorEq, not_false_eq_true] at h₁ h₂
  all_goals simp only [dummy, splitter, turnA, turnB, adaptorA, adaptorB, clause, negator]
  all_goals omega

/-- If all `3 m` literal positions are on lines below `6 m`, the upper gadget of a vertical strip of
the layout lies above the lower one. -/
public theorem Y_up {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m) {α β : Addr}
    (hα : Valid m α) (h : up m lit α = some β) : Y m α + (shape α).H < Y m β := by
  cases α with
  | dum t => simp [up] at h
  | spl p =>
    simp only [Valid] at hα
    simp only [up, Option.some.injEq] at h
    cases hp : prev lit (lit p) p with
    | none =>
      rw [hp] at h; subst h
      have := hlit p hα
      simp only [Option.map_none, Option.getD_none, Y, clauseY, shape, splitter]
      split_ifs <;> omega
    | some q =>
      rw [hp] at h; subst h
      have := (prev_eq_some hp).1
      simp only [Option.map_some, Option.getD_some, Y, clauseY, shape, splitter]
      split_ifs <;> omega
  | bot t =>
    simp only [Valid] at hα
    simp only [up, Option.some.injEq] at h
    cases hp : prev lit t (3 * m) with
    | none =>
      rw [hp] at h; subst h
      simp only [Option.map_none, Option.getD_none, Y, shape]
      split_ifs <;> simp only [turnB, negator] <;> omega
    | some q =>
      rw [hp] at h; subst h
      have := (prev_eq_some hp).1
      simp only [Option.map_some, Option.getD_some, Y, clauseY, shape]
      split_ifs <;> simp only [turnB, negator] <;> omega
  | trn j => simp [up] at h
  | adb j => simp [up] at h
  | cls j =>
    simp only [up, Option.some.injEq] at h; subst h
    simp only [Y, shape, clause]; omega
  | ada j =>
    simp only [up, Option.some.injEq] at h; subst h
    simp only [Y, shape, adaptorA]; omega
  | neg j =>
    simp only [up, Option.some.injEq] at h; subst h
    simp only [Y, clauseY, shape, negator]; omega

/-- If all `3 m` literal positions are on lines below `6 m`, the right gadget of a horizontal strip
of the layout lies to the right of the left one. -/
public theorem X_rt {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m) {α β : Addr}
    (hα : Valid m α) (h : rt α = some β) : X m lit α + (shape α).W < X m lit β := by
  have hs : slab m = 126 * m + 200 := rfl
  cases α with
  | dum t => simp [rt] at h
  | spl p =>
    obtain ⟨ht, -, h'⟩ := X_of_lineOf hlit hα (t := lit p) rfl
    have := slab_mul_lt (m := m) ht
    have h'' : 100 + slab m * (6 * m) ≤ X m lit β := by
      apply X_of_lineOf_eq_none
      simp only [rt, Option.some.injEq] at h
      split_ifs at h <;> subst h <;> rfl
    omega
  | bot t =>
    obtain ⟨ht, -, h'⟩ := X_of_lineOf hlit hα (t := t) rfl
    have hβ := Addr.rt_valid hα h
    simp only [rt] at h
    split_ifs at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨-, h₃, -⟩ := X_of_lineOf hlit hβ (t := t + 1) rfl
    have := slab_mul_lt (m := m) (Nat.lt_succ_self t)
    rw [Nat.succ_eq_add_one] at this
    omega
  | trn j => simp [rt] at h
  | adb j =>
    simp only [rt, Option.some.injEq] at h; subst h
    simp only [X, shape, adaptorB]; omega
  | cls j => simp [rt] at h
  | ada j => simp [rt] at h
  | neg j => simp [rt] at h

/-- If all `3 m` literal positions are on lines below `6 m`, every gadget of the layout lies inside
the bounding box, at a distance of at least `100` from its sides. -/
public theorem box_margin {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m) {α : Addr}
    (hα : Valid m α) : 100 ≤ X m lit α ∧ X m lit α + (shape α).W + 100 ≤ boxW m ∧
      100 ≤ Y m α ∧ Y m α + (shape α).H + 100 ≤ boxH m := by
  have hs : slab m = 126 * m + 200 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hl : lineOf lit α with
    | none => have := X_of_lineOf_eq_none (m := m) hl; omega
    | some t => have := (X_of_lineOf hlit hα hl).2.1; omega
  · cases hl : lineOf lit α with
    | none =>
      cases α <;> simp only [Valid] at hα <;> simp [lineOf] at hl <;>
        simp only [X, clauseX, shape, turnA, adaptorB, clause, adaptorA, negator, boxW] <;> omega
    | some t =>
      obtain ⟨ht, -, h⟩ := X_of_lineOf hlit hα hl
      have := slab_mul_lt (m := m) ht
      unfold boxW; omega
  · cases α <;> simp only [Valid] at hα <;> simp only [Y, clauseY] <;> (try split_ifs) <;> omega
  · cases α <;> simp only [Valid] at hα <;> simp only [Y, clauseY, shape, boxH] <;>
      (try split_ifs) <;>
      simp only [dummy, splitter, turnA, turnB, adaptorB, clause, adaptorA, negator] <;> omega

theorem shape_size (α : Addr) : 40 ≤ (shape α).W ∧ 40 ≤ (shape α).H := by
  cases α <;> simp only [shape] <;> (try split_ifs) <;> decide

/-- The numbers `upWidth α` and `rtWidth α` lie between `10` and `20`. -/
public theorem width_bounds (α : Addr) :
    10 ≤ upWidth α ∧ upWidth α ≤ 20 ∧ 10 ≤ rtWidth α ∧ rtWidth α ≤ 20 := by
  cases α <;> simp [upWidth, rtWidth]

/-- If all `3 m` literal positions are on lines below `6 m`, at most one vertical strip of the
layout leads to each gadget. -/
public theorem up_injective {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m)
    {α α' β : Addr} (hα : Valid m α) (hα' : Valid m α') (h : up m lit α = some β)
    (h' : up m lit α' = some β) : α = α' := by
  by_contra hne
  have e₁ := X_up h
  have e₂ := X_up h'
  have hβ := Addr.up_valid hlit hα h
  have b₁ := width_bounds α
  have b₂ := width_bounds α'
  have s₁ := shape_size α
  have s₂ := shape_size α'
  have irr : up m lit β ≠ some β := fun hβ' => by
    have := Y_up hlit hβ hβ'; omega
  have n₁ : up m lit α ≠ some α' := fun h₁ => by
    rw [h] at h₁; obtain rfl := Option.some.inj h₁; exact irr h'
  have n₂ : up m lit α' ≠ some α := fun h₁ => by
    rw [h'] at h₁; obtain rfl := Option.some.inj h₁; exact irr h
  rcases X_separated hlit hα hα' hne n₁ n₂ with h | h <;> omega

/-- If all `3 m` literal positions are on lines below `6 m`, at most one horizontal strip of the
layout leads to each gadget. -/
public theorem rt_injective {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m)
    {α α' β : Addr} (hα : Valid m α) (hα' : Valid m α') (h : rt α = some β)
    (h' : rt α' = some β) : α = α' := by
  by_contra hne
  have e₁ := Y_rt (m := m) h
  have e₂ := Y_rt (m := m) h'
  have hβ := Addr.rt_valid hα h
  have b₁ := width_bounds α
  have b₂ := width_bounds α'
  have s₁ := shape_size α
  have s₂ := shape_size α'
  have irr : rt β ≠ some β := fun hβ' => by
    have := X_rt hlit hβ hβ'; omega
  have n₁ : rt α ≠ some α' := fun h₁ => by
    rw [h] at h₁; obtain rfl := Option.some.inj h₁; exact irr h'
  have n₂ : rt α' ≠ some α := fun h₁ => by
    rw [h'] at h₁; obtain rfl := Option.some.inj h₁; exact irr h
  rcases Y_separated hα hα' hne n₁ n₂ with h | h <;> omega

/-! ### Strips and sides -/

/-- Whether a shape has a strip on the side `d`. -/
@[expose] public def has (s : Shape) (d : Side) : Bool := s.strips.any fun t => t.1 == d

/-- The shape of a gadget has a strip on the left exactly when `up` gives the gadget an upper
neighbour. -/
public theorem has_left {m : ℕ} {lit : ℕ → ℕ} (α : Addr) :
    has (shape α) .left = (up m lit α).isSome := by
  cases α <;> simp only [shape, up, Option.isSome_some, Option.isSome_none] <;> (try split_ifs) <;>
    rfl

/-- The shape of a gadget has a strip at the bottom exactly when `rt` gives the gadget a right
neighbour. -/
public theorem has_bottom (α : Addr) : has (shape α) .bottom = (rt α).isSome := by
  cases α <;> simp only [shape, rt, Option.isSome_some, Option.isSome_none] <;>
    (try split_ifs) <;> rfl

-- On a line `t`, every count below the number of positions below `N` is the count of one of them.
theorem exists_position {lit : ℕ → ℕ} {t : ℕ} : ∀ {N k : ℕ}, k < before lit t N →
    ∃ p < N, lit p = t ∧ before lit t p = k
  | 0, k, h => by simp [before] at h
  | N + 1, k, h => by
    rw [before_succ] at h
    split_ifs at h with hN
    · rcases Nat.lt_or_ge k (before lit t N) with hk | hk
      · obtain ⟨p, hp, h₁, h₂⟩ := exists_position hk
        exact ⟨p, by omega, h₁, h₂⟩
      · exact ⟨N, Nat.lt_succ_self N, hN, by omega⟩
    · obtain ⟨p, hp, h₁, h₂⟩ := exists_position (show k < before lit t N by omega)
      exact ⟨p, by omega, h₁, h₂⟩

/-- If all `3 m` literal positions are on lines below `6 m`, every gadget of the layout with a strip
on the right is the upper gadget of a vertical strip of the layout. -/
public theorem exists_up {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m) {β : Addr}
    (hβ : Valid m β) (h : has (shape β) .right = true) : ∃ α, Valid m α ∧ up m lit α = some β := by
  cases β with
  | dum t =>
    rcases Nat.eq_zero_or_pos (before lit t (3 * m)) with h0 | h0
    · exact ⟨.bot t, hβ, by simp [up, prev_of_before_eq_zero h0]⟩
    · obtain ⟨p, hp, h₁, h₂⟩ := exists_position h0
      exact ⟨.spl p, hp, by simp [up, h₁, prev_of_before_eq_zero h₂]⟩
  | spl q =>
    simp only [Valid] at hβ
    have hq := before_lt (lit := lit) (t := lit q) rfl hβ
    rcases Nat.lt_or_ge (before lit (lit q) q + 1) (before lit (lit q) (3 * m)) with h0 | h0
    · obtain ⟨p, hp, h₁, h₂⟩ := exists_position h0
      exact ⟨.spl p, hp, by simp [up, h₁, prev_of_before (t := lit q) (q := q) rfl h₂]⟩
    · exact ⟨.bot (lit q), hlit q hβ, by
        simp [up, prev_of_before (t := lit q) (p := 3 * m) (q := q) rfl (by omega)]⟩
  | bot t =>
    exfalso
    simp only [shape] at h
    split_ifs at h <;> exact absurd h (by decide)
  | trn j => exact ⟨.cls j, hβ, rfl⟩
  | adb j => exact absurd h (by simp [has, shape, adaptorB])
  | cls j => exact ⟨.ada j, hβ, rfl⟩
  | ada j => exact ⟨.neg j, hβ, rfl⟩
  | neg j => exact absurd h (by simp [has, shape, negator])

/-- Every gadget of the layout with a strip on the top is the right gadget of a horizontal strip of
the layout. -/
public theorem exists_rt {m : ℕ} {β : Addr} (hβ : Valid m β)
    (h : has (shape β) .top = true) : ∃ α, Valid m α ∧ rt α = some β := by
  cases β with
  | dum t => exact absurd h (by simp [has, shape, dummy])
  | spl q => exact absurd h (by simp [has, shape, splitter])
  | bot t =>
    simp only [Valid] at hβ
    simp only [shape] at h
    split_ifs at h with ht
    · exact absurd h (by decide)
    · refine ⟨.bot (t - 1), by simp only [Valid]; omega, ?_⟩
      have h₁ : (t - 1) % 2 = 0 := by omega
      simp only [rt, h₁, ↓reduceIte, Option.some.injEq, Addr.bot.injEq]; omega
  | trn j =>
    simp only [Valid] at hβ
    refine ⟨.spl (3 * j), by simp only [Valid]; omega, ?_⟩
    simp [rt]
  | adb j =>
    simp only [Valid] at hβ
    refine ⟨.spl (3 * j + 1), by simp only [Valid]; omega, ?_⟩
    have h₁ : (3 * j + 1) % 3 = 1 := by omega
    have h₂ : (3 * j + 1) / 3 = j := by omega
    simp [rt, h₁, h₂]
  | cls j => exact ⟨.adb j, hβ, rfl⟩
  | ada j => exact absurd h (by simp [has, shape, adaptorA])
  | neg j =>
    simp only [Valid] at hβ
    refine ⟨.spl (3 * j + 2), by simp only [Valid]; omega, ?_⟩
    have h₁ : (3 * j + 2) % 3 = 2 := by omega
    have h₂ : (3 * j + 2) / 3 = j := by omega
    simp [rt, h₁, h₂]

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

/-!
## The instance built from a MONOTONE 3-SAT formula

A variable is named by the first literal position where it occurs: the line of a position is twice
the first position with the same variable, plus one for a negative literal (`litOf`). So the
instance depends only on the number `m` of clauses and on `litOf`, not on the number of declared
variables, which may be exponential in the length of the input.

The gadgets of `Layout` are placed with scale `σ = 5120 m + 1` in the box `[0, σ W] × [0, σ H]`
(`W = boxW m`, `H = boxH m`). `forcedSegs` lists, for every gadget, the segments from its black and
white points to the sides of the box; along a side of the gadget without a strip, the segment goes
across the whole box. The terminals are the points of the gadgets and the ends of all these segments
and of the sides of the box.

The bound is the sum of four parts: the total length of these segments and of the sides of the box;
for every strip, the distance, in the direction of the strip, from the lower left corner of its
first gadget to the upper right corner of its second one; `σ` times the sum of the least costs of
all gadgets reduced by `10` for every strip; and the slack `5120 m`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

open Gadget MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat

/-! ### Costs -/

/-- The least cost of each of the eight gadgets (`costMin_spec`), and `0` for other shapes. -/
@[expose] public def costMin (s : Shape) : ℕ :=
  if s = negator then 110 else if s = splitter then 87 else if s = turnA then 50
  else if s = turnB then 50 else if s = clause then 90 else if s = adaptorA then 65
  else if s = adaptorB then 65 else if s = dummy then 40 else 0

/-- For one of the eight gadgets and a value for each of its strips, the cost is at least `costMin`,
and it exceeds `costMin` by at least `2` if it is different from it. -/
public theorem costMin_spec {s : Shape} (hs : s ∈ shapes) {v : List Bool}
    (hv : v.length = s.strips.length) :
    costMin s ≤ cost s v ∧ (cost s v ≠ costMin s → costMin s + 2 ≤ cost s v) := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [negator] at hv
    cases a <;> cases b <;> decide
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, v⟩⟩⟩⟩ <;> simp [splitter] at hv
    cases a <;> cases b <;> cases c <;> decide
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [turnA] at hv
    cases a <;> cases b <;> decide
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [turnB] at hv
    cases a <;> cases b <;> decide
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, v⟩⟩⟩⟩ <;> simp [clause] at hv
    cases a <;> cases b <;> cases c <;> decide
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [adaptorA] at hv
    cases a <;> cases b <;> decide
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [adaptorB] at hv
    cases a <;> cases b <;> decide
  · rcases v with _ | ⟨a, _ | ⟨b, v⟩⟩ <;> simp [dummy] at hv
    cases a <;> decide

/-- The least cost of a gadget minus `10` for a strip on its left and `10` for a strip at its
bottom. -/
@[expose] public def netCost (s : Shape) : ℕ :=
  costMin s - (if has s .left then 10 else 0) - (if has s .bottom then 10 else 0)

/-! ### Terminals and bound -/

/-- The list of all gadgets of the layout of a formula with `m` clauses. -/
@[expose] public def addrs (m : ℕ) : List Addr :=
  (List.range (6 * m)).map .dum ++ (List.range (3 * m)).map .spl ++
    (List.range (6 * m)).map .bot ++ (List.range m).map .trn ++ (List.range m).map .adb ++
    (List.range m).map .cls ++ (List.range m).map .ada ++ (List.range m).map .neg

/-- The list `addrs m` contains exactly the gadgets of the layout of a formula with `m` clauses. -/
public theorem mem_addrs {m : ℕ} {α : Addr} : α ∈ addrs m ↔ Valid m α := by
  cases α <;> simp [addrs, Valid]

/-- The list `addrs m` contains no gadget twice. -/
public theorem nodup_addrs (m : ℕ) : (addrs m).Nodup := by
  have key : ∀ {n : ℕ} {f : ℕ → Addr}, Function.Injective f → ((List.range n).map f).Nodup :=
    fun hf => List.nodup_range.map hf
  unfold addrs
  simp only [List.nodup_append, List.mem_append, List.mem_map]
  refine ⟨⟨⟨⟨⟨⟨⟨key ?_, key ?_, ?_⟩, key ?_, ?_⟩, key ?_, ?_⟩, key ?_, ?_⟩, key ?_, ?_⟩,
    key ?_, ?_⟩, key ?_, ?_⟩
  all_goals first
    | (intro a b h; simpa using h)
    | (rintro a ha b ⟨k, -, rfl⟩ rfl; simp at ha)

/-- The list `addrs m` has `20 m` elements. -/
public theorem length_addrs (m : ℕ) : (addrs m).length = 20 * m := by
  simp only [addrs, List.length_append, List.length_map, List.length_range]; omega

/-- The scale `5120 m + 1` of the instance built from a formula with `m` clauses. -/
@[expose] public def scale (m : ℕ) : ℕ := 5120 * m + 1

/-- The points, in natural coordinates, of a gadget of shape `s` placed with scale `σ` at `(x, y)`:
its two black, two white and two grey points. -/
@[expose] public def gadgetPoints (s : Shape) (σ x y : ℕ) : List (ℕ × ℕ) :=
  [(x, y), (x + σ * s.W, y + σ * s.H), (x + σ * s.g₁.1 - 1, y + σ * s.g₁.2 + 1),
    (x + σ * s.g₂.1 + 1, y + σ * s.g₂.2 - 1), (x + σ * s.g₁.1, y + σ * s.g₁.2),
    (x + σ * s.g₂.1, y + σ * s.g₂.2)]

/-- The forced segments of a gadget of shape `s`, placed with scale `σ` at `(x, y)` in the box
`[0, W] × [0, H]`: from its lower left corner to the left and lower side of the box, from its upper
right corner to the right and upper side, from its first white point to the left and upper side and
from its second one to the right and lower side, where the segment along a side without a strip runs
across the whole box. -/
@[expose] public def forcedSegs (W H : ℕ) (s : Shape) (σ x y : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, y), (if has s .bottom then x else W, y)),
    ((if has s .top then x + σ * s.W else 0, y + σ * s.H), (W, y + σ * s.H)),
    ((0, y + σ * s.g₁.2 + 1), (x + σ * s.g₁.1 - 1, y + σ * s.g₁.2 + 1)),
    ((x + σ * s.g₂.1 + 1, y + σ * s.g₂.2 - 1), (W, y + σ * s.g₂.2 - 1)),
    ((x, 0), (x, if has s .left then y else H)),
    ((x + σ * s.W, if has s .right then y + σ * s.H else 0), (x + σ * s.W, H)),
    ((x + σ * s.g₁.1 - 1, y + σ * s.g₁.2 + 1), (x + σ * s.g₁.1 - 1, H)),
    ((x + σ * s.g₂.1 + 1, 0), (x + σ * s.g₂.1 + 1, y + σ * s.g₂.2 - 1))]

/-- The four sides of the box `[0, W] × [0, H]`. -/
@[expose] public def frameSegs (W H : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (W, 0)), ((0, H), (W, H)), ((0, 0), (0, H)), ((W, 0), (W, H))]

/-- The forced segments of one gadget of the scaled layout. -/
@[expose] public def addrSegs (m : ℕ) (lit : ℕ → ℕ) (α : Addr) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  forcedSegs (scale m * boxW m) (scale m * boxH m) (shape α) (scale m) (scale m * X m lit α)
    (scale m * Y m α)

/-- The four sides of the box and the forced segments of all gadgets of the scaled layout. -/
@[expose] public def allForced (m : ℕ) (lit : ℕ → ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  frameSegs (scale m * boxW m) (scale m * boxH m) ++ (addrs m).flatMap (addrSegs m lit)

/-- The points of one gadget of the scaled layout. -/
@[expose] public def addrPoints (m : ℕ) (lit : ℕ → ℕ) (α : Addr) : List (ℕ × ℕ) :=
  gadgetPoints (shape α) (scale m) (scale m * X m lit α) (scale m * Y m α)

/-- The terminals of the instance: the points of all gadgets of the scaled layout, and the ends of
the four sides of the box and of all forced segments. -/
@[expose] public def terminals (m : ℕ) (lit : ℕ → ℕ) : List (ℕ × ℕ) :=
  (addrs m).flatMap (addrPoints m lit) ++ (allForced m lit).flatMap fun t => [t.1, t.2]

/-- The length of a segment that goes right or up from its first to its second end. -/
@[expose] public def segLen (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ := (t.2.1 - t.1.1) + (t.2.2 - t.1.2)

/-- What one gadget adds to the bound: the height of its upper side if it has a strip on the right,
the abscissa of its right side if it has a strip on the top, and its net cost, all scaled. -/
@[expose] public def addrPos (m : ℕ) (lit : ℕ → ℕ) (α : Addr) : ℕ :=
  (if has (shape α) .right then scale m * (Y m α + (shape α).H) else 0) +
    (if has (shape α) .top then scale m * (X m lit α + (shape α).W) else 0) +
    scale m * netCost (shape α)

/-- What one gadget takes from the bound: the height of its lower side if it has a strip on the
left, and the abscissa of its left side if it has a strip at the bottom, both scaled. -/
@[expose] public def addrNeg (m : ℕ) (lit : ℕ → ℕ) (α : Addr) : ℕ :=
  (if has (shape α) .left then scale m * Y m α else 0) +
    (if has (shape α) .bottom then scale m * X m lit α else 0)

/-- The bound of the instance: the total length of the four sides of the box and of all forced
segments, plus `addrPos` of all gadgets, plus the slack `5120 m`, minus `addrNeg` of all gadgets. -/
@[expose] public def bound (m : ℕ) (lit : ℕ → ℕ) : ℕ :=
  ((allForced m lit).map segLen).sum + ((addrs m).map (addrPos m lit)).sum + 5120 * m -
    ((addrs m).map (addrNeg m lit)).sum

/-! ### From formulas -/

/-- The literal at the position `p` of a formula: the entry `p` of the concatenation of its clauses,
or `(0, true)` past its end. -/
@[expose] public def literalAt (φ : Cslib.Logic.LegacyPL.CNF) (p : ℕ) : ℕ × Bool :=
  φ.flatten.getD p (0, true)

/-- The line of the literal position `p`: twice the first position with the same variable, plus one
if the literal is negative. -/
@[expose] public def litOf (φ : Cslib.Logic.LegacyPL.CNF) (p : ℕ) : ℕ :=
  2 * (φ.flatten.findIdx fun l => decide (l.1 = (literalAt φ p).1)) +
    if (literalAt φ p).2 then 0 else 1

/-- The MINIMUM MANHATTAN NETWORK instance built from a MONOTONE 3-SAT instance: the terminals and
the bound for its number of clauses and the lines of its literal positions. -/
@[expose] public def build (i : MonotoneThreeSatInstance) : MinimumManhattanNetworkInstance :=
  ((terminals i.2.length (litOf i.2)).map fun q => ((q.1, 0), (q.2, 0)),
    bound i.2.length (litOf i.2))

/-- The value of the line `t` under an assignment `τ` of the variables: that of the variable `t / 2`
for even `t`, and the opposite one for odd `t`. -/
@[expose] public def lineVal (τ : ℕ → Bool) (t : ℕ) : Bool :=
  if t % 2 = 0 then τ (t / 2) else !τ (t / 2)

/-- Some assignment of the variables makes, in each of the `m` clauses, the line of one of its three
positions true. -/
@[expose] public def Sat (m : ℕ) (lit : ℕ → ℕ) : Prop :=
  ∃ τ : ℕ → Bool, ∀ j < m, ∃ k < 3, lineVal τ (lit (3 * j + k)) = true

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

/-!
## Satisfiability read on the lines of the layout

A well-formed MONOTONE 3-SAT instance is satisfiable exactly when some assignment of the variables
named by the lines makes one of the three lines of every clause true (`feasible_iff_sat`), and
every literal position lies on one of the `6 m` lines (`litOf_lt`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat Cslib.Logic.LegacyPL
open GeneralizedThueMorse (length_flatten_eq)
open MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.StackProg (getElem?_flatMap_const)

/-- If all clauses of a formula have three literals, the entry `3 j + k` of their concatenation, for
`k < 3`, is the entry `k` of the clause `j`, and there is none if there is no such clause. -/
public theorem getElem?_flatten_of_three {φ : CNF} (h : ∀ c ∈ φ, c.length = 3) {j k : ℕ}
    (hk : k < 3) : φ.flatten[3 * j + k]? = φ[j]?.bind fun c => c[k]? := by
  have e : φ[j]? = φ.attach[j]?.map Subtype.val := by
    rw [← List.getElem?_map, List.attach_map_subtype_val]
  rw [e, Option.bind_map, mul_comm 3 j]
  simpa only [List.flatMap_def, List.attach_map_subtype_val, Function.comp_def] using
    getElem?_flatMap_const Subtype.val 3 (fun c => h c.1 c.2) φ.attach j k hk

/-- For a position `p` of a formula, `literalAt φ p` is the entry `p` of the concatenation of its
clauses. -/
public theorem literalAt_eq_getElem {φ : CNF} {p : ℕ} (hp : p < φ.flatten.length) :
    literalAt φ p = φ.flatten[p] := by
  exact List.getD_eq_getElem φ.flatten (0, true) hp

/-- For a position `p` of a formula, the first index whose literal has the variable of the position
`p` is a position of the formula, and its literal has this variable. -/
public theorem findIdx_spec {φ : CNF} {p : ℕ} (hp : p < φ.flatten.length) :
    (φ.flatten.findIdx fun l => decide (l.1 = (literalAt φ p).1)) < φ.flatten.length ∧
      (literalAt φ (φ.flatten.findIdx fun l => decide (l.1 = (literalAt φ p).1))).1 =
        (literalAt φ p).1 := by
  have hlt : (φ.flatten.findIdx fun l => decide (l.1 = (literalAt φ p).1)) < φ.flatten.length := by
    refine List.findIdx_lt_length_of_exists ⟨φ.flatten[p], List.getElem_mem hp, ?_⟩
    simp only [literalAt_eq_getElem hp, decide_true]
  have key := List.findIdx_getElem (w := hlt)
  simp only [decide_eq_true_eq] at key
  exact ⟨hlt, (congrArg Prod.fst (literalAt_eq_getElem hlt)).trans key⟩

/-- If all `m` clauses of a formula have three literals, each of its `3 m` literal positions is on a
line below `6 m`. -/
public theorem litOf_lt {φ : CNF} (h : ∀ c ∈ φ, c.length = 3) : ∀ p < 3 * φ.length,
    litOf φ p < 6 * φ.length := by
  intro p hp
  have hlen := length_flatten_eq φ 3 h
  have := (findIdx_spec (φ := φ) (p := p) (by omega)).1
  unfold litOf
  split_ifs <;> omega

-- The value of the line of a position under an assignment `τ` of the variables: `true` exactly when
-- `τ` gives the variable of the position the sign of its literal.
theorem lineVal_litOf (φ : CNF) (τ : ℕ → Bool) (p : ℕ) :
    lineVal τ (litOf φ p) =
      (τ (φ.flatten.findIdx fun l => decide (l.1 = (literalAt φ p).1)) == (literalAt φ p).2) := by
  unfold lineVal litOf
  set k := φ.flatten.findIdx fun l => decide (l.1 = (literalAt φ p).1)
  cases (literalAt φ p).2
  · have h₁ : (2 * k + 1) / 2 = k := by omega
    simp [h₁]
  · simp

/-- A well-formed MONOTONE 3-SAT instance is feasible exactly when some assignment of the variables
makes, in every clause, the line of one of its three positions true. -/
public theorem feasible_iff_sat {i : MonotoneThreeSatInstance}
    (hw : MonotoneThreeSat.WellFormed i) :
    MonotoneThreeSatFeasible i ↔ Sat i.2.length (litOf i.2) := by
  obtain ⟨n, φ⟩ := i
  have h3 : ∀ c ∈ φ, c.length = 3 := fun c hc => (hw c hc).1
  have hlen := length_flatten_eq φ 3 h3
  -- The literal at position `k` of the clause `j`.
  have lit_eq : ∀ {j k : ℕ} (hj : j < φ.length) (hk : k < 3),
      ∃ l ∈ φ[j], literalAt φ (3 * j + k) = l ∧ φ[j][k]? = some l := by
    intro j k hj hk
    have hc := h3 φ[j] (List.getElem_mem hj)
    refine ⟨φ[j][k], List.getElem_mem _, ?_, List.getElem?_eq_getElem _⟩
    rw [literalAt, List.getD_eq_getElem?_getD, getElem?_flatten_of_three h3 hk,
      List.getElem?_eq_getElem hj]
    simp [List.getElem?_eq_getElem (show k < φ[j].length by omega)]
  constructor
  · rintro ⟨assign, -, hsat⟩
    refine ⟨fun q => assign.getD (literalAt φ q).1 false, fun j hj => ?_⟩
    change j < φ.length at hj
    obtain ⟨l, hl, hval⟩ := hsat φ[j] (List.getElem_mem hj)
    obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp hl
    have hk3 : k < 3 := by rw [h3 φ[j] (List.getElem_mem hj)] at hk; exact hk
    refine ⟨k, hk3, ?_⟩
    obtain ⟨l', -, e₁, e₂⟩ := lit_eq hj hk3
    have hll : l' = l := by
      rw [List.getElem?_eq_getElem hk, hlk] at e₂; exact (Option.some.inj e₂).symm
    rw [lineVal_litOf, (findIdx_spec (φ := φ) (p := 3 * j + k) (by omega)).2, e₁, hll]
    simpa [CNFLiteral.Satisfies] using hval
  · rintro ⟨τ, hτ⟩
    refine ⟨(List.range n).map fun x => τ (φ.flatten.findIdx fun l => decide (l.1 = x)),
      by simp, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    change j < φ.length at hj
    obtain ⟨k, hk3, hval⟩ := hτ j hj
    obtain ⟨l, hl, e₁, -⟩ := lit_eq hj hk3
    refine ⟨l, hl, ?_⟩
    rw [lineVal_litOf, e₁] at hval
    have hln : l.1 < n := (hw φ[j] (List.getElem_mem hj)).2.1 l hl
    simp only [CNFLiteral.Satisfies]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hln]
    simpa using hval

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout
