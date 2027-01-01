/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Machines.Turing.SingleTape.Fence
public import Mathlib.Logic.Relation
import CSLibExt.Computability.Decidability.PCPUndecidable

/-!
# Universality of two-way nondeterministic two-dimensional automata

`not_tm2Decidable_universal` proves that no multi-stack Turing machine decides universality
for finite nondeterministic picture automata moving only down and right.
-/

@[expose] public section

namespace Cslib.TwoDimensionalAutomataWanted

/-- A transition lists its source state, scanned symbol, target state and move.
`none` is the boundary symbol `#`; `true` moves down and `false` moves right. -/
abbrev Transition := ℕ × Option ℕ × ℕ × Bool

/-- Finite descriptions of nondeterministic two-way picture automata: an alphabet size, a state
count, an initial and an accepting state, and a list of transitions. `Automaton.WellFormed`, not
this structure, requires states and letters to be numbered below `stateCount` and
`alphabetSize`. -/
structure Automaton where
  alphabetSize : ℕ
  stateCount : ℕ
  initial : ℕ
  accepting : ℕ
  transitions : List Transition

/-- The equivalence sending an automaton description to the tuple of its alphabet size, state
count, initial state, accepting state and transition list. -/
def Automaton.codeEquiv : Automaton ≃ (ℕ × ℕ × ℕ × ℕ × List Transition) where
  toFun A := (A.alphabetSize, A.stateCount, A.initial, A.accepting, A.transitions)
  invFun c := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩
  left_inv A := by cases A; rfl
  right_inv c := by rcases c with ⟨a, s, i, f, t⟩; rfl

instance : Primcodable Automaton :=
  Primcodable.ofEquiv _ Automaton.codeEquiv

/-- Valid descriptions have designated states and transitions over their finite
state set and alphabet, with no transition out of the accepting state. -/
def Automaton.WellFormed (A : Automaton) : Prop :=
  A.initial < A.stateCount ∧ A.accepting < A.stateCount ∧
    ∀ t ∈ A.transitions, t.1 < A.stateCount ∧ t.1 ≠ A.accepting ∧
      (∀ a ∈ t.2.1, a < A.alphabetSize) ∧ t.2.2.1 < A.stateCount

/-- An array of `height` rows and `width` columns of letters below `alphabetSize`. -/
abbrev Picture (alphabetSize height width : ℕ) :=
  Fin height → Fin width → Fin alphabetSize

/-- Cell `(row, col)` with `1 ≤ row ≤ height` and `1 ≤ col ≤ width` reads `some` of the picture's
letter at `(row - 1, col - 1)`; every other cell reads `none`, the border symbol `#`. -/
def Picture.read {alphabetSize height width : ℕ}
    (p : Picture alphabetSize height width) (row col : ℕ) : Option ℕ :=
  if h : 0 < row ∧ row ≤ height ∧ 0 < col ∧ col ≤ width then
    some (p ⟨row - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h.1 Nat.one_pos) h.2.1⟩
      ⟨col - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h.2.2.1 Nat.one_pos) h.2.2.2⟩).val
  else none

/-- A configuration consists of a state and the row and column of the head. -/
abbrev Configuration := ℕ × ℕ × ℕ

/-- One nondeterministic step reads the current cell and moves down or right
within the bordered rectangle. Entering the accepting state ends the run. -/
def Automaton.Step (A : Automaton) {height width : ℕ}
    (p : Picture A.alphabetSize height width) (c c' : Configuration) : Prop :=
  c.1 ≠ A.accepting ∧ c.2.1 ≤ height + 1 ∧ c.2.2 ≤ width + 1 ∧
    c'.2.1 ≤ height + 1 ∧ c'.2.2 ≤ width + 1 ∧ ∃ down : Bool,
    (c.1, p.read c.2.1 c.2.2, c'.1, down) ∈ A.transitions ∧
      c'.2 = if down then (c.2.1 + 1, c.2.2) else (c.2.1, c.2.2 + 1)

/-- Acceptance is existence of a finite run from the initial state at cell `(1, 1)` to any
configuration in the accepting state. -/
def Automaton.Accepts (A : Automaton) {height width : ℕ}
    (p : Picture A.alphabetSize height width) : Prop :=
  ∃ row col, Relation.ReflTransGen (A.Step p)
    (A.initial, 1, 1) (A.accepting, row, col)

/-- The universality decision language consists of valid descriptions accepting every picture
with at least one row and one column over their alphabet. Malformed descriptions are
rejected. -/
def universal (A : Automaton) : Prop :=
  A.WellFormed ∧ ∀ (height width : ℕ), 0 < height → 0 < width →
    ∀ p : Picture A.alphabetSize height width, A.Accepts p

/-! ### Checking local constraints -/

-- A run either checks the first cell or searches for a cell at which to check an edge.
-- Checking a diagonal edge takes a right move followed by a down move.
private structure LocalChecks where
  alphabet : ℕ
  start : ℕ → Bool
  right : ℕ → Option ℕ → Bool
  down : ℕ → Option ℕ → Bool
  diagonal : ℕ → ℕ → Bool

private abbrev Pass : ℕ := 0
private abbrev Accept : ℕ := 1
private abbrev Search : ℕ := 2

private def checking (symbol offset : ℕ) : ℕ := 3 + 4 * symbol + offset

private def searchEdges (q a : ℕ) : List Transition :=
  [(q, some a, Search, false), (q, some a, Search, true),
    (q, some a, checking a 0, false), (q, some a, checking a 1, true),
    (q, some a, checking a 2, false)]

private def edgeList (a : ℕ) (b : Option ℕ) (rightOK downOK diagOK : Bool) :
    List Transition :=
  (if rightOK then [] else [(checking a 0, b, Accept, true)]) ++
  (if downOK then [] else [(checking a 1, b, Accept, false)]) ++
  [(checking a 2, b, checking a 3, true)] ++
  (if diagOK then [] else [(checking a 3, b, Accept, false)])

private def checkEdges (C : LocalChecks) (a : ℕ) (b : Option ℕ) : List Transition :=
  edgeList a b (C.right a b) (C.down a b) ((b.map (C.diagonal a)).getD true)

private def checkAutomaton (C : LocalChecks) : Automaton :=
  ⟨C.alphabet, 3 + 4 * C.alphabet, Pass, Accept,
    (List.range C.alphabet).flatMap fun a ↦
      (if C.start a then [] else [(Pass, some a, Accept, false)]) ++
      searchEdges Pass a ++ searchEdges Search a ++
      checkEdges C a none ++ (List.range C.alphabet).flatMap fun b ↦ checkEdges C a (some b)⟩

private inductive CheckEdge (C : LocalChecks) : Transition → Prop
  | start {a : ℕ} : a < C.alphabet → C.start a = false →
      CheckEdge C (Pass, some a, Accept, false)
  | search {q a : ℕ} {d : Bool} : (q = Pass ∨ q = Search) → a < C.alphabet →
      CheckEdge C (q, some a, Search, d)
  | chooseRight {q a : ℕ} : (q = Pass ∨ q = Search) → a < C.alphabet →
      CheckEdge C (q, some a, checking a 0, false)
  | chooseDown {q a : ℕ} : (q = Pass ∨ q = Search) → a < C.alphabet →
      CheckEdge C (q, some a, checking a 1, true)
  | chooseDiagonal {q a : ℕ} : (q = Pass ∨ q = Search) → a < C.alphabet →
      CheckEdge C (q, some a, checking a 2, false)
  | right {a : ℕ} {b : Option ℕ} : a < C.alphabet → (∀ n ∈ b, n < C.alphabet) →
      C.right a b = false → CheckEdge C (checking a 0, b, Accept, true)
  | down {a : ℕ} {b : Option ℕ} : a < C.alphabet → (∀ n ∈ b, n < C.alphabet) →
      C.down a b = false → CheckEdge C (checking a 1, b, Accept, false)
  | diagonalStep {a : ℕ} {b : Option ℕ} : a < C.alphabet → (∀ n ∈ b, n < C.alphabet) →
      CheckEdge C (checking a 2, b, checking a 3, true)
  | diagonal {a b : ℕ} : a < C.alphabet → b < C.alphabet → C.diagonal a b = false →
      CheckEdge C (checking a 3, some b, Accept, false)

private theorem checkEdges_cases {C : LocalChecks} {a : ℕ} {b : Option ℕ} {t : Transition}
    (ha : a < C.alphabet) (hb : ∀ n ∈ b, n < C.alphabet) (ht : t ∈ checkEdges C a b) :
    CheckEdge C t := by
  simp only [checkEdges, edgeList, List.mem_append] at ht
  rcases ht with ((hr | hd) | hs) | hg
  · split at hr
    · cases hr
    · have : t = (checking a 0, b, Accept, true) := by simpa using hr
      subst t
      exact .right ha hb (Bool.eq_false_iff.mpr ‹_›)
  · split at hd
    · cases hd
    · have : t = (checking a 1, b, Accept, false) := by simpa using hd
      subst t
      exact .down ha hb (Bool.eq_false_iff.mpr ‹_›)
  · have : t = (checking a 2, b, checking a 3, true) := by simpa using hs
    subst t
    exact .diagonalStep ha hb
  · cases b with
    | none => simp at hg
    | some n =>
      simp only [Option.map_some, Option.getD_some] at hg
      split at hg
      · cases hg
      · have : t = (checking a 3, some n, Accept, false) := by simpa using hg
        subst t
        exact .diagonal ha (hb n (by simp)) (Bool.eq_false_iff.mpr ‹_›)

private theorem searchEdges_cases {C : LocalChecks} {q a : ℕ} {t : Transition}
    (hq : q = Pass ∨ q = Search) (ha : a < C.alphabet) (ht : t ∈ searchEdges q a) :
    CheckEdge C t := by
  simp only [searchEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact .search hq ha
  · exact .search hq ha
  · exact .chooseRight hq ha
  · exact .chooseDown hq ha
  · exact .chooseDiagonal hq ha

private theorem mem_checkAutomaton {C : LocalChecks} {t : Transition} :
    t ∈ (checkAutomaton C).transitions ↔ CheckEdge C t := by
  change (_ ∈ (List.range C.alphabet).flatMap _) ↔ _
  simp only [List.mem_flatMap, List.mem_range, List.mem_append]
  constructor
  · rintro ⟨a, ha, (((hs | h₀) | h₂) | hv) | ⟨b, hb, hh⟩⟩
    · split at hs
      · cases hs
      · have : t = (Pass, some a, Accept, false) := by simpa using hs
        subst t
        exact .start ha (Bool.eq_false_iff.mpr ‹_›)
    · exact searchEdges_cases (Or.inl rfl) ha h₀
    · exact searchEdges_cases (Or.inr rfl) ha h₂
    · exact checkEdges_cases ha (by simp) hv
    · exact checkEdges_cases ha (by simpa) hh
  · intro ht
    cases ht with
    | start ha hf =>
      exact ⟨_, ha, by simp [hf]⟩
    | search hq ha =>
      rcases hq with rfl | rfl <;> cases ‹Bool› <;> exact ⟨_, ha, by simp [searchEdges]⟩
    | chooseRight hq ha =>
      rcases hq with rfl | rfl <;> exact ⟨_, ha, by simp [searchEdges]⟩
    | chooseDown hq ha =>
      rcases hq with rfl | rfl <;> exact ⟨_, ha, by simp [searchEdges]⟩
    | chooseDiagonal hq ha =>
      rcases hq with rfl | rfl <;> exact ⟨_, ha, by simp [searchEdges]⟩
    | right ha hb hf =>
      cases ‹Option ℕ› with
      | none => exact ⟨_, ha, by simp [checkEdges, edgeList, hf]⟩
      | some b => exact ⟨_, ha, Or.inr ⟨b, hb b (by simp), by simp [checkEdges, edgeList, hf]⟩⟩
    | down ha hb hf =>
      cases ‹Option ℕ› with
      | none => exact ⟨_, ha, by simp [checkEdges, edgeList, hf]⟩
      | some b => exact ⟨_, ha, Or.inr ⟨b, hb b (by simp), by simp [checkEdges, edgeList, hf]⟩⟩
    | diagonalStep ha hb =>
      cases ‹Option ℕ› with
      | none => exact ⟨_, ha, by simp [checkEdges, edgeList]⟩
      | some b => exact ⟨_, ha, Or.inr ⟨b, hb b (by simp), by simp [checkEdges, edgeList]⟩⟩
    | diagonal ha hb hf =>
      exact ⟨_, ha, Or.inr ⟨_, hb, by simp [checkEdges, edgeList, hf]⟩⟩

private theorem checks_wellFormed (C : LocalChecks) : (checkAutomaton C).WellFormed := by
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · change 0 < 3 + 4 * C.alphabet
    omega
  · change 1 < 3 + 4 * C.alphabet
    omega
  · have he := mem_checkAutomaton.mp ht
    cases he with
    | search hq ha | chooseRight hq ha | chooseDown hq ha | chooseDiagonal hq ha =>
      rcases hq with rfl | rfl <;>
        simp only [checkAutomaton, checking, Option.mem_def, Option.some.injEq,
          Pass, Accept, Search] <;>
        refine ⟨by omega, by decide, fun n hn ↦ by omega, by omega⟩
    | start ha _ | diagonal ha hb _ =>
      simp only [checkAutomaton, checking, Option.mem_def, Option.some.injEq, Pass, Accept]
      exact ⟨by omega, by omega, fun n hn ↦ by omega, by omega⟩
    | right ha hb _ | down ha hb _ | diagonalStep ha hb =>
      exact ⟨by change checking _ _ < 3 + 4 * C.alphabet; unfold checking; omega,
        by change checking _ _ ≠ 1; unfold checking; omega, hb,
        by simp only [checkAutomaton, Accept, checking]; omega⟩

private theorem read_some_bound {k h w : ℕ} {p : Picture k h w} {r c a : ℕ}
    (hr : p.read r c = some a) : a < k ∧ 0 < r ∧ r ≤ h ∧ 0 < c ∧ c ≤ w := by
  unfold Picture.read at hr
  split at hr
  · cases hr
    exact ⟨Fin.isLt _, ‹_›⟩
  · cases hr

private theorem read_eq {k h w : ℕ} (p : Picture k h w) (r c : ℕ)
    (hr : r < h) (hc : c < w) :
    p.read (r + 1) (c + 1) = some (p ⟨r, hr⟩ ⟨c, hc⟩).val := by
  have hi : 0 < r + 1 ∧ r + 1 ≤ h ∧ 0 < c + 1 ∧ c + 1 ≤ w :=
    ⟨by omega, by omega, by omega, by omega⟩
  simp [Picture.read, hi]

private theorem read_some_of_inside {k h w : ℕ} (p : Picture k h w) {r c : ℕ}
    (hr : 0 < r) (hh : r ≤ h) (hc : 0 < c) (hw : c ≤ w) :
    ∃ a, p.read r c = some a := by
  unfold Picture.read
  simp [hr, hh, hc, hw]

private def Correct {C : LocalChecks} {h w : ℕ} (p : Picture C.alphabet h w) : Prop :=
  (∀ a, p.read 1 1 = some a → C.start a = true) ∧
  ∀ r c a, p.read r c = some a →
    C.right a (p.read r (c + 1)) = true ∧
    C.down a (p.read (r + 1) c) = true ∧
    ∀ b, p.read (r + 1) (c + 1) = some b → C.diagonal a b = true

private theorem check_step {C : LocalChecks} {h w : ℕ} {p : Picture C.alphabet h w}
    {q q' r c : ℕ} {d : Bool} (he : CheckEdge C (q, p.read r c, q', d))
    (hr : r + (if d then 1 else 0) ≤ h + 1) (hc : c + (if d then 0 else 1) ≤ w + 1) :
    (checkAutomaton C).Step p (q, r, c)
      (q', r + (if d then 1 else 0), c + (if d then 0 else 1)) := by
  refine ⟨?_, by change r ≤ h + 1; omega, by change c ≤ w + 1; omega, hr, hc, d,
    mem_checkAutomaton.mpr he, ?_⟩
  · generalize p.read r c = b at he
    cases he with
    | search hq _ | chooseRight hq _ | chooseDown hq _ | chooseDiagonal hq _ =>
      rcases hq with rfl | rfl <;> first | exact (by decide : 0 ≠ 1) | exact (by decide : 2 ≠ 1)
    | start | right | down | diagonalStep | diagonal =>
      simp only [checkAutomaton, checking, Pass, Accept]
      omega
  · cases d <;> simp

private theorem bounds_of_read {k h w : ℕ} {p : Picture k h w} {r c : ℕ} :
    ∀ a ∈ p.read r c, a < k := by
  intro a ha
  exact (read_some_bound (by simpa using ha : p.read r c = some a)).1

private theorem search_reaches {C : LocalChecks} {h w : ℕ} (p : Picture C.alphabet h w)
    (r c : ℕ) (hr : 0 < r) (hh : r ≤ h) (hc : 0 < c) (hw : c ≤ w) :
    Relation.ReflTransGen ((checkAutomaton C).Step p) (Pass, 1, 1)
      (if r = 1 ∧ c = 1 then Pass else Search, r, c) := by
  by_cases h₀ : r = 1 ∧ c = 1
  · rcases h₀ with ⟨rfl, rfl⟩
    exact Relation.ReflTransGen.refl
  · simp only [ite_eq_right h₀]
    by_cases h₁ : r = 1
    · have hc' : 0 < c - 1 := by omega
      have hab := search_reaches p r (c - 1) hr hh hc' (by omega)
      obtain ⟨a, ha⟩ := read_some_of_inside p hr hh hc' (by omega)
      have he := check_step (p := p) (d := false) (q' := Search)
        (q := if r = 1 ∧ c - 1 = 1 then Pass else Search) (r := r) (c := c - 1) (by
          rw [ha]
          exact .search (by split <;> simp) (read_some_bound ha).1)
        (by simp; omega) (by simp; omega)
      have hidx : c - 1 + 1 = c := by omega
      simpa [hidx] using hab.tail he
    · have hr' : 0 < r - 1 := by omega
      have hab := search_reaches p (r - 1) c hr' (by omega) hc hw
      obtain ⟨a, ha⟩ := read_some_of_inside p hr' (by omega) hc hw
      have he := check_step (p := p) (d := true) (q' := Search)
        (q := if r - 1 = 1 ∧ c = 1 then Pass else Search) (r := r - 1) (c := c) (by
          rw [ha]
          exact .search (by split <;> simp) (read_some_bound ha).1)
        (by simp; omega) (by simp; omega)
      have hidx : r - 1 + 1 = r := by omega
      simpa [hidx] using hab.tail he
termination_by r + c

private theorem correct_of_rejected {C : LocalChecks} {h w : ℕ} {p : Picture C.alphabet h w}
    (hn : ¬(checkAutomaton C).Accepts p) : Correct p := by
  change ¬∃ r c, Relation.ReflTransGen ((checkAutomaton C).Step p)
    (Pass, 1, 1) (Accept, r, c) at hn
  constructor
  · intro a ha
    obtain ⟨hb, _, _, _, _⟩ := read_some_bound ha
    by_contra hf
    exact hn ⟨1, 2, .single (check_step (d := false) (by
      rw [ha]
      exact .start hb (Bool.eq_false_iff.mpr hf)) (by simp) (by simp; omega))⟩
  · intro r c a ha
    obtain ⟨hb, hr, hh, hc, hw⟩ := read_some_bound ha
    have hs := search_reaches p r c hr hh hc hw
    have hq : (if r = 1 ∧ c = 1 then Pass else Search) = Pass ∨
        (if r = 1 ∧ c = 1 then Pass else Search) = Search := by split <;> simp
    refine ⟨?_, ?_, ?_⟩
    · by_contra hf
      have h₁ := check_step (p := p) (d := false) (r := r) (c := c)
        (q' := checking a 0) (by rw [ha]; exact .chooseRight hq hb)
        (by simp; omega) (by simp; omega)
      have h₂ := check_step (p := p) (d := true) (r := r) (c := c + 1)
        (q' := Accept) (.right hb bounds_of_read (Bool.eq_false_iff.mpr hf))
        (by simp; omega) (by simp; omega)
      exact hn ⟨r + 1, c + 1, (hs.tail (by simpa using h₁)).tail (by simpa using h₂)⟩
    · by_contra hf
      have h₁ := check_step (p := p) (d := true) (r := r) (c := c)
        (q' := checking a 1) (by rw [ha]; exact .chooseDown hq hb)
        (by simp; omega) (by simp; omega)
      have h₂ := check_step (p := p) (d := false) (r := r + 1) (c := c)
        (q' := Accept) (.down hb bounds_of_read (Bool.eq_false_iff.mpr hf))
        (by simp; omega) (by simp; omega)
      exact hn ⟨r + 1, c + 1, (hs.tail (by simpa using h₁)).tail (by simpa using h₂)⟩
    · intro b hread
      obtain ⟨hb', _, hh', _, hw'⟩ := read_some_bound hread
      by_contra hf
      have h₁ := check_step (p := p) (d := false) (r := r) (c := c)
        (q' := checking a 2) (by rw [ha]; exact .chooseDiagonal hq hb)
        (by simp; omega) (by simp; omega)
      have h₂ := check_step (p := p) (d := true) (r := r) (c := c + 1)
        (q' := checking a 3) (.diagonalStep hb bounds_of_read)
        (by simp; omega) (by simp; omega)
      have h₃ := check_step (p := p) (d := false) (r := r + 1) (c := c + 1)
        (q' := Accept) (by rw [hread]; exact .diagonal hb hb' (Bool.eq_false_iff.mpr hf))
        (by simp; omega) (by simp; omega)
      exact hn ⟨r + 1, c + 2,
        ((hs.tail (by simpa using h₁)).tail (by simpa using h₂)).tail (by simpa using h₃)⟩

private inductive CheckInvariant {C : LocalChecks} {h w : ℕ} (p : Picture C.alphabet h w) :
    Configuration → Prop
  | start : CheckInvariant p (Pass, 1, 1)
  | search {r c : ℕ} : CheckInvariant p (Search, r, c)
  | right {a r c : ℕ} : p.read r c = some a → CheckInvariant p (checking a 0, r, c + 1)
  | down {a r c : ℕ} : p.read r c = some a → CheckInvariant p (checking a 1, r + 1, c)
  | diagonal₁ {a r c : ℕ} : p.read r c = some a → CheckInvariant p (checking a 2, r, c + 1)
  | diagonal₂ {a r c : ℕ} : p.read r c = some a → CheckInvariant p (checking a 3, r + 1, c + 1)

private theorem checking_eq {a b i j : ℕ} (hi : i < 4) (hj : j < 4)
    (h : checking a i = checking b j) : a = b ∧ i = j := by
  unfold checking at h
  omega

private theorem CheckInvariant.cases_state {C : LocalChecks} {h w : ℕ}
    {p : Picture C.alphabet h w} {q r c : ℕ} (hs : CheckInvariant p (q, r, c)) :
    (q = Pass ∧ r = 1 ∧ c = 1) ∨ q = Search ∨
      ∃ a i u v, i < 4 ∧ q = checking a i ∧ p.read u v = some a ∧
        r = (if i = 0 ∨ i = 2 then u else u + 1) ∧ c = (if i = 1 then v else v + 1) := by
  cases hs with
  | start => exact Or.inl ⟨rfl, rfl, rfl⟩
  | search => exact Or.inr (Or.inl rfl)
  | right ha => exact Or.inr (Or.inr ⟨_, 0, _, _, by decide, rfl, ha, rfl, rfl⟩)
  | down ha => exact Or.inr (Or.inr ⟨_, 1, _, _, by decide, rfl, ha, rfl, rfl⟩)
  | diagonal₁ ha => exact Or.inr (Or.inr ⟨_, 2, _, _, by decide, rfl, ha, rfl, rfl⟩)
  | diagonal₂ ha => exact Or.inr (Or.inr ⟨_, 3, _, _, by decide, rfl, ha, rfl, rfl⟩)

private theorem CheckInvariant.checked {C : LocalChecks} {h w : ℕ}
    {p : Picture C.alphabet h w} {a i r c : ℕ} (hi : i < 4)
    (hs : CheckInvariant p (checking a i, r, c)) :
    ∃ u v, p.read u v = some a ∧ r = (if i = 0 ∨ i = 2 then u else u + 1) ∧
      c = (if i = 1 then v else v + 1) := by
  rcases hs.cases_state with ⟨he, _, _⟩ | he | ⟨b, j, u, v, hj, he, hp, hr, hc⟩
  · simp only [checking, Pass] at he
    omega
  · simp only [checking, Search] at he
    omega
  · obtain ⟨rfl, rfl⟩ := checking_eq hi hj he
    exact ⟨u, v, hp, hr, hc⟩

private theorem CheckInvariant.step {C : LocalChecks} {h w : ℕ} {p : Picture C.alphabet h w}
    (hok : Correct p) {s t : Configuration} (hs : CheckInvariant p s)
    (he : (checkAutomaton C).Step p s t) : CheckInvariant p t := by
  obtain ⟨q, r, c⟩ := s
  obtain ⟨q', r', c'⟩ := t
  obtain ⟨_, _, _, _, _, d, hd, hmove⟩ := he
  change (r', c') = (if d then (r + 1, c) else (r, c + 1)) at hmove
  have hEdge := mem_checkAutomaton.mp hd
  change CheckEdge C (q, p.read r c, q', d) at hEdge
  generalize hp : p.read r c = b at hEdge
  cases hEdge with
  | start _ hf =>
    rcases hs.cases_state with ⟨_, rfl, rfl⟩ | he | ⟨_, _, _, _, _, he, _, _, _⟩
    · exact False.elim (Bool.noConfusion ((hok.1 _ hp).symm.trans hf))
    · contradiction
    · simp only [checking, Pass] at he
      omega
  | search _ _ => exact .search
  | chooseRight _ _ =>
    obtain ⟨rfl, rfl⟩ : r' = r ∧ c' = c + 1 := Prod.mk.inj hmove
    exact .right hp
  | chooseDown _ _ =>
    obtain ⟨rfl, rfl⟩ : r' = r + 1 ∧ c' = c := Prod.mk.inj hmove
    exact .down hp
  | chooseDiagonal _ _ =>
    obtain ⟨rfl, rfl⟩ : r' = r ∧ c' = c + 1 := Prod.mk.inj hmove
    exact .diagonal₁ hp
  | right _ _ hf =>
    obtain ⟨u, v, ha, hr, hc⟩ := hs.checked (by decide : 0 < 4)
    change r = u at hr
    change c = v + 1 at hc
    subst r c
    rw [← hp] at hf
    exact False.elim (Bool.noConfusion ((hok.2 _ _ _ ha).1.symm.trans hf))
  | down _ _ hf =>
    obtain ⟨u, v, ha, hr, hc⟩ := hs.checked (by decide : 1 < 4)
    change r = u + 1 at hr
    change c = v at hc
    subst r c
    rw [← hp] at hf
    exact False.elim (Bool.noConfusion ((hok.2 _ _ _ ha).2.1.symm.trans hf))
  | diagonalStep _ _ =>
    obtain ⟨u, v, ha, hr, hc⟩ := hs.checked (by decide : 2 < 4)
    change r = u at hr
    change c = v + 1 at hc
    have hr' : r' = u + 1 := (Prod.mk.inj hmove).1.trans (congrArg (· + 1) hr)
    have hc' : c' = v + 1 := (Prod.mk.inj hmove).2.trans hc
    rw [hr', hc']
    exact .diagonal₂ ha
  | diagonal _ _ hf =>
    obtain ⟨u, v, ha, hr, hc⟩ := hs.checked (by decide : 3 < 4)
    change r = u + 1 at hr
    change c = v + 1 at hc
    subst r c
    exact False.elim (Bool.noConfusion (((hok.2 _ _ _ ha).2.2 _ hp).symm.trans hf))

private theorem rejected_of_correct {C : LocalChecks} {h w : ℕ} {p : Picture C.alphabet h w}
    (hok : Correct p) : ¬(checkAutomaton C).Accepts p := by
  rintro ⟨r, c, hr⟩
  have hinv : ∀ {t}, Relation.ReflTransGen ((checkAutomaton C).Step p) (Pass, 1, 1) t →
      CheckInvariant p t := by
    intro t ht
    induction ht with
    | refl => exact .start
    | tail _ he ih => exact ih.step hok he
  have hbad : CheckInvariant p (Accept, r, c) := hinv hr
  rcases hbad.cases_state with ⟨he, _, _⟩ | he | ⟨_, _, _, _, _, he, _, _, _⟩
  · contradiction
  · contradiction
  · simp only [checking, Accept] at he
    omega

/-! ### Domino words and their tracks -/

private abbrev Words := Bool → ℕ → List ℕ

-- A nonzero track entry records a domino and the number of letters after this one
-- in its word. Zero marks the end of the whole track.
private def entry (i j : ℕ) : ℕ := Nat.pair i j + 1

private def tile (a : ℕ) : ℕ := (Nat.unpair (a - 1)).1

private def offset (a : ℕ) : ℕ := (Nat.unpair (a - 1)).2

@[simp] private theorem tile_entry (i j : ℕ) : tile (entry i j) = i := by
  simp [tile, entry]

@[simp] private theorem offset_entry (i j : ℕ) : offset (entry i j) = j := by
  simp [offset, entry]

@[simp] private theorem entry_ne_zero (i j : ℕ) : entry i j ≠ 0 := by
  simp [entry]

private theorem entry_tile_offset {a : ℕ} (ha : a ≠ 0) : entry (tile a) (offset a) = a := by
  unfold entry tile offset
  rw [Nat.pair_unpair, Nat.sub_add_cancel (by omega)]

private def starts (W : Words) (side : Bool) (a : ℕ) : Bool :=
  (a != 0) && (offset a + 1 == (W side (tile a)).length)

private def nextEntry (W : Words) (side : Bool) (a : ℕ) (b : Option ℕ) : Bool :=
  if a = 0 then b.isNone
  else if offset a = 0 then (b.map fun v ↦ (v == 0) || starts W side v).getD false
  else decide (b = some (entry (tile a) (offset a).pred))

private def block (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => entry i n :: block i n

@[simp] private theorem length_block (i n : ℕ) : (block i n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [block, ih]

private def Track (W : Words) (side : Bool) (ids : List ℕ) : List ℕ :=
  (ids.flatMap fun i ↦ block i (W side i).length) ++ [0]

private def Linked (next : ℕ → Option ℕ → Bool) : List ℕ → Prop
  | [] => True
  | a :: as => next a as.head? = true ∧ Linked next as

private def Boundary (W : Words) (side : Bool) (xs : List ℕ) : Prop :=
  ∃ a, xs.head? = some a ∧ (a = 0 ∨ starts W side a = true)

private theorem consume_block {W : Words} {side : Bool} (i j : ℕ) (xs : List ℕ)
    (hx : Linked (nextEntry W side) (entry i j :: xs)) :
    ∃ ys, entry i j :: xs = block i (j + 1) ++ ys ∧
      Linked (nextEntry W side) ys ∧ Boundary W side ys := by
  induction j generalizing xs with
  | zero =>
    refine ⟨xs, rfl, hx.2, ?_⟩
    have hx₀ := hx.1
    cases xs with
    | nil => simp [nextEntry] at hx₀
    | cons a as =>
      exact ⟨a, rfl, by simpa [nextEntry] using hx₀⟩
  | succ j ih =>
    have hx₀ : xs.head? = some (entry i j) := by
      simpa [nextEntry] using hx.1
    cases xs with
    | nil => simp at hx₀
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hx₀
      subst a
      obtain ⟨ys, hys, hlink, hh⟩ := ih as hx.2
      exact ⟨ys, congrArg (List.cons (entry i (j + 1))) hys, hlink, hh⟩

private theorem extract_track {W : Words} {side : Bool} (xs : List ℕ)
    (hl : Linked (nextEntry W side) xs) (hb : Boundary W side xs) :
    ∃ ids, (∀ i ∈ ids, 0 < (W side i).length) ∧ xs = Track W side ids := by
  obtain ⟨a, ha, hstart⟩ := hb
  cases xs with
  | nil => simp at ha
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst x
    rcases hstart with rfl | hstart
    · have hn : xs = [] := by simpa [nextEntry] using hl.1
      subst xs
      exact ⟨[], by simp, rfl⟩
    · have hh : a ≠ 0 ∧ offset a + 1 = (W side (tile a)).length := by
        simpa [starts] using hstart
      rw [← entry_tile_offset hh.1] at hl
      obtain ⟨ys, he, hy, hb⟩ := consume_block (tile a) (offset a) xs hl
      rw [entry_tile_offset hh.1, hh.2] at he
      have hlt : ys.length < (a :: xs).length := by
        have hlen := congrArg List.length he
        simp only [List.length_append, length_block] at hlen
        omega
      obtain ⟨ids, hids, hys⟩ := extract_track ys hy hb
      refine ⟨tile a :: ids, ?_, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, hids⟩
      · rw [he, hys]
        simp [Track, List.append_assoc]
termination_by xs.length

private theorem linked_block {W : Words} {s : Bool} {xs : List ℕ} (i n : ℕ)
    (hb : Boundary W s xs) (hl : Linked (nextEntry W s) xs) :
    Linked (nextEntry W s) (block i n ++ xs) := by
  induction n with
  | zero => exact hl
  | succ n ih =>
    refine ⟨?_, ih⟩
    cases n with
    | zero =>
      obtain ⟨a, ha, hh⟩ := hb
      simpa [block, nextEntry, ha] using hh
    | succ n => simp [block, nextEntry]

private theorem track_boundary {W : Words} {s : Bool} {ids : List ℕ}
    (hids : ∀ i ∈ ids, 0 < (W s i).length) : Boundary W s (Track W s ids) := by
  cases ids with
  | nil => exact ⟨0, rfl, Or.inl rfl⟩
  | cons i ids =>
    have hp := hids i (by simp)
    cases hlen : (W s i).length with
    | zero => omega
    | succ n =>
      refine ⟨entry i n, by simp [Track, hlen, block], Or.inr ?_⟩
      simp [starts, hlen]

private theorem track_linked {W : Words} {s : Bool} {ids : List ℕ}
    (hids : ∀ i ∈ ids, 0 < (W s i).length) : Linked (nextEntry W s) (Track W s ids) := by
  induction ids with
  | nil => exact ⟨rfl, trivial⟩
  | cons i ids ih =>
    have ht : ∀ j ∈ ids, 0 < (W s j).length := fun j hj ↦ hids j (List.mem_cons_of_mem _ hj)
    simpa [Track, List.append_assoc] using
      linked_block i (W s i).length (track_boundary ht) (ih ht)

-- The letter comparison emits at every position. The domino comparison emits only
-- at the last position of each domino. Both emit zero at the end of the track.
private def emitted (W : Words) (side indices : Bool) (a : ℕ) : Option ℕ :=
  if a = 0 then some 0
  else if indices then
    if offset a = 0 then some (tile a + 1) else none
  else some (((W side (tile a)).reverse[offset a]?.getD 0) + 1)

private theorem emitted_block_indices (W : Words) (side : Bool) (i n : ℕ) :
    (block i (n + 1)).filterMap (emitted W side true) = [i + 1] := by
  induction n with
  | zero => simp [block, emitted]
  | succ n ih => simpa [block, emitted] using ih

private theorem block_eq_reverse_range (i n : ℕ) :
    block i n = ((List.range n).map (entry i)).reverse := by
  induction n with
  | zero => rfl
  | succ n ih => rw [block, List.range_succ, List.map_append, List.reverse_append, ← ih]; rfl

private theorem emitted_block_letters (W : Words) (side : Bool) (i : ℕ) :
    (block i (W side i).length).filterMap (emitted W side false) =
      (W side i).map Nat.succ := by
  rw [block_eq_reverse_range, List.filterMap_reverse, List.filterMap_map]
  have h :
      (List.range (W side i).length).filterMap (emitted W side false ∘ entry i) =
        ((W side i).reverse).map Nat.succ := by
    calc
      _ = (List.range (W side i).length).filterMap
          (fun j ↦ ((W side i).reverse[j]?).map Nat.succ) := by
        apply List.filterMap_congr
        intro j hj
        have hj' : j < ((W side i).reverse).length := by simpa using List.mem_range.mp hj
        simp [emitted, List.getElem?_eq_getElem hj']
      _ = _ := by
        rw [← List.map_filterMap]
        have he : (List.range (W side i).length).filterMap
            (fun j ↦ (W side i).reverse[j]?) = (W side i).reverse := by
          simpa only [List.length_reverse] using
            (List.filterMap_range_getElem? (xs := (W side i).reverse))
        rw [he]
  rw [h, ← List.map_reverse, List.reverse_reverse]

private theorem track_emit_indices {W : Words} {s : Bool} {ids : List ℕ}
    (hids : ∀ i ∈ ids, 0 < (W s i).length) :
    (Track W s ids).filterMap (emitted W s true) = ids.map Nat.succ ++ [0] := by
  induction ids with
  | nil => simp [Track, emitted]
  | cons i ids ih =>
    have hp := hids i (by simp)
    have ht : ∀ j ∈ ids, 0 < (W s j).length := fun j hj ↦ hids j (List.mem_cons_of_mem _ hj)
    cases hh : (W s i).length with
    | zero => omega
    | succ n =>
      change ((block i (W s i).length ++ _) ++ [0]).filterMap _ = _
      rw [hh, List.append_assoc, List.filterMap_append, emitted_block_indices]
      change [i + 1] ++ (Track W s ids).filterMap _ = _
      rw [ih ht]
      rfl

private theorem track_emit_letters (W : Words) (s : Bool) (ids : List ℕ) :
    (Track W s ids).filterMap (emitted W s false) =
      (ids.flatMap (W s)).map Nat.succ ++ [0] := by
  induction ids with
  | nil => simp [Track, emitted]
  | cons i ids ih =>
    change ((block i (W s i).length ++ _) ++ [0]).filterMap _ = _
    rw [List.append_assoc, List.filterMap_append, emitted_block_letters]
    change (W s i).map Nat.succ ++ (Track W s ids).filterMap _ = _
    rw [ih]
    simp [List.append_assoc]

private theorem emitted_zero_iff {W : Words} {side indices : Bool} {a : ℕ} :
    emitted W side indices a = some 0 ↔ a = 0 := by
  by_cases ha : a = 0
  · simp [ha, emitted]
  · cases indices <;> simp [ha, emitted]

/-! ### Checking the two tracks in a picture -/

-- Each cell stores one horizontal entry, one vertical entry, and two comparison flags.
-- A flag requires agreement of the suffixes starting at that cell. The local checks
-- propagate that requirement along the axes when an entry emits nothing, and along
-- the diagonal when both entries emit matching labels.
private def cellCode (x y : ℕ) (letters indices : Bool) : ℕ :=
  Nat.pair (Nat.pair x y) (Nat.pair letters.toNat indices.toNat)

private def trackValue (side : Bool) (a : ℕ) : ℕ :=
  if side then (Nat.unpair (Nat.unpair a).1).2 else (Nat.unpair (Nat.unpair a).1).1

private def active (indices : Bool) (a : ℕ) : Bool :=
  (if indices then (Nat.unpair (Nat.unpair a).2).2 else (Nat.unpair (Nat.unpair a).2).1) != 0

@[simp] private theorem trackValue_code (side : Bool) (x y : ℕ) (l i : Bool) :
    trackValue side (cellCode x y l i) = (if side then y else x) := by
  simp [trackValue, cellCode]

@[simp] private theorem active_code (mode : Bool) (x y : ℕ) (l i : Bool) :
    active mode (cellCode x y l i) = (if mode then i else l) := by
  cases mode <;> cases l <;> cases i <;> simp [active, cellCode]

private def both (f : Bool → Bool) : Bool := f false && f true

private theorem both_true {f : Bool → Bool} : both f = true ↔ ∀ i, f i = true := by
  simp only [both, Bool.and_eq_true]
  exact ⟨fun h i ↦ Bool.rec h.1 h.2 i, fun h ↦ ⟨h false, h true⟩⟩

private def firstCell (W : Words) (a : ℕ) : Bool :=
  both (fun s ↦ starts W s (trackValue s a) && (tile (trackValue s a) == 0)) &&
    both (fun m ↦ active m a)

private def atCell (W : Words) (s m : Bool) (a : ℕ) : Option ℕ :=
  emitted W s m (trackValue s a)

private def skipSide (W : Words) (s m : Bool) (a : ℕ) : Bool :=
  active m a && (atCell W s m a).isNone

private def adjacent (W : Words) (s : Bool) (a : ℕ) (b : Option ℕ) : Bool :=
  (nextEntry W s (trackValue s a) (b.map (trackValue s)) &&
    (b.map (fun v ↦ trackValue (!s) v == trackValue (!s) a)).getD true) &&
    both (fun m ↦ !(skipSide W s m a) || (b.map (active m)).getD false)

private def agree (W : Words) (a : ℕ) : Bool :=
  both fun m ↦ !(active m a) || (atCell W false m a).isNone ||
    (atCell W true m a).isNone || decide (atCell W false m a = atCell W true m a)

private def diagonal (W : Words) (a b : ℕ) : Bool :=
  both fun m ↦ !(active m a && (atCell W false m a).isSome &&
    (atCell W true m a).isSome) || active m b

private def pictureChecks (W : Words) (k : ℕ) : LocalChecks :=
  ⟨k, firstCell W, fun a b ↦ adjacent W false a b && agree W a,
    adjacent W true, diagonal W⟩

private def neighbor (f : ℕ → ℕ) (n i : ℕ) : Option ℕ :=
  if i < n then some (f i) else none

private structure GridRules (W : Words) (h w : ℕ) (g : ℕ → ℕ → ℕ) : Prop where
  first : firstCell W (g 0 0) = true
  right : ∀ r c, r < h → c < w →
    adjacent W false (g r c) (neighbor (g r) w (c + 1)) = true
  down : ∀ r c, r < h → c < w →
    adjacent W true (g r c) (neighbor (fun i ↦ g i c) h (r + 1)) = true
  agree : ∀ r c, r < h → c < w → agree W (g r c) = true
  diag : ∀ r c, r + 1 < h → c + 1 < w → diagonal W (g r c) (g (r + 1) (c + 1)) = true

private def gridOf {k h w : ℕ} (p : Picture k h w) (r c : ℕ) : ℕ :=
  (p.read (r + 1) (c + 1)).getD 0

private theorem read_grid {k h w : ℕ} (p : Picture k h w) (r c : ℕ) :
    p.read (r + 1) (c + 1) = if r < h ∧ c < w then some (gridOf p r c) else none := by
  by_cases hi : r < h ∧ c < w
  · rw [ite_eq_left hi]
    obtain ⟨a, ha⟩ := read_some_of_inside p (r := r + 1) (c := c + 1) (by omega)
      (by omega) (by omega) (by omega)
    simp [gridOf, ha]
  · rw [ite_eq_right hi]
    cases he : p.read (r + 1) (c + 1) with
    | none => rfl
    | some a =>
      have hb := (read_some_bound he).2
      omega

private theorem correct_iff_grid {W : Words} {k h w : ℕ}
    {p : Picture (pictureChecks W k).alphabet h w} (hh : 0 < h) (hw : 0 < w) :
    Correct p ↔ GridRules W h w (gridOf p) := by
  constructor
  · intro he
    have hread (r c : ℕ) (hr : r < h) (hc : c < w) :
        p.read (r + 1) (c + 1) = some (gridOf p r c) := by rw [read_grid, ite_eq_left ⟨hr, hc⟩]
    have hlocal (r c : ℕ) (hr : r < h) (hc : c < w) :=
      he.2 (r + 1) (c + 1) _ (hread r c hr hc)
    constructor
    · exact he.1 _ (hread 0 0 hh hw)
    · intro r c hr hc
      have ht := (hlocal r c hr hc).1
      change adjacent W false _ _ && agree W _ = true at ht
      rw [Bool.and_eq_true, read_grid] at ht
      simpa [neighbor, hr] using ht.1
    · intro r c hr hc
      have ht := (hlocal r c hr hc).2.1
      change adjacent W true _ _ = true at ht
      rw [read_grid] at ht
      simpa [neighbor, hc] using ht
    · intro r c hr hc
      have ht := (hlocal r c hr hc).1
      exact (Bool.and_eq_true_iff.mp ht).2
    · intro r c hr hc
      exact (hlocal r c (by omega) (by omega)).2.2 _ (hread (r + 1) (c + 1) hr hc)
  · intro hg
    constructor
    · intro a ha
      have hz := read_grid p 0 0
      simp only [Nat.zero_add, ite_eq_left (And.intro hh hw)] at hz
      rw [ha, Option.some.injEq] at hz
      exact hz ▸ hg.first
    · intro r c a ha
      obtain ⟨_, hr, hh', hc, hw'⟩ := read_some_bound ha
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
      have hr' : r < h := by omega
      have hc' : c < w := by omega
      change p.read (r + 1) (c + 1) = some a at ha
      rw [read_grid, ite_eq_left ⟨hr', hc'⟩, Option.some.injEq] at ha
      subst a
      refine ⟨?_, ?_, ?_⟩
      · change adjacent W false _ (p.read (r + 1) (c + 1 + 1)) && agree W _ = true
        rw [read_grid, Bool.and_eq_true]
        exact ⟨by simpa [neighbor, hr'] using hg.right r c hr' hc', hg.agree r c hr' hc'⟩
      · change adjacent W true _ (p.read (r + 1 + 1) (c + 1)) = true
        rw [read_grid]
        simpa [neighbor, hc'] using hg.down r c hr' hc'
      · intro b hb
        change p.read (r + 1 + 1) (c + 1 + 1) = some b at hb
        have hr'' := (read_some_bound hb).2.2.1
        have hc'' := (read_some_bound hb).2.2.2.2
        have hi : r + 1 < h ∧ c + 1 < w := ⟨by omega, by omega⟩
        rw [read_grid, ite_eq_left hi, Option.some.injEq] at hb
        subst b
        exact hg.diag r c hi.1 hi.2

private theorem adjacent_next {W : Words} {s : Bool} {a : ℕ} {b : Option ℕ}
    (h : adjacent W s a b = true) :
    nextEntry W s (trackValue s a) (b.map (trackValue s)) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

private theorem adjacent_other {W : Words} {s : Bool} {a b : ℕ}
    (h : adjacent W s a (some b) = true) :
    trackValue (!s) b = trackValue (!s) a := by
  simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

private theorem adjacent_active {W : Words} {s m : Bool} {a b : ℕ}
    (h : adjacent W s a (some b) = true)
    (ha : active m a = true) (he : atCell W s m a = none) : active m b = true := by
  have ht := both_true.mp (Bool.and_eq_true_iff.mp h).2 m
  simpa [skipSide, ha, he] using ht

private theorem agree_emitted {W : Words} {a i j : ℕ} {m : Bool} (h : agree W a = true)
    (ha : active m a = true) (hx : atCell W false m a = some i)
    (hy : atCell W true m a = some j) : i = j := by
  have ht := both_true.mp h m
  simpa [ha, hx, hy] using ht

private theorem diagonal_active {W : Words} {a b i j : ℕ} {m : Bool}
    (h : diagonal W a b = true) (ha : active m a = true)
    (hx : atCell W false m a = some i) (hy : atCell W true m a = some j) :
    active m b = true := by
  have ht := both_true.mp h m
  simpa [ha, hx, hy] using ht

private theorem GridRules.horizontal {W : Words} {h w : ℕ} {g : ℕ → ℕ → ℕ}
    (hg : GridRules W h w g) (r c : ℕ) (hr : r < h) (hc : c < w) :
    trackValue false (g r c) = trackValue false (g 0 c) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hn := hg.down r c (by omega) hc
    rw [neighbor, ite_eq_left hr] at hn
    exact (adjacent_other hn).trans (ih (by omega))

private theorem GridRules.vertical {W : Words} {h w : ℕ} {g : ℕ → ℕ → ℕ}
    (hg : GridRules W h w g) (r c : ℕ) (hr : r < h) (hc : c < w) :
    trackValue true (g r c) = trackValue true (g r 0) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have hn := hg.right r c hr (by omega)
    rw [neighbor, ite_eq_left hc] at hn
    exact (adjacent_other hn).trans (ih (by omega))

private theorem linked_iff_getElem {f : ℕ → Option ℕ → Bool} {xs : List ℕ} :
    Linked f xs ↔ ∀ i a, xs[i]? = some a → f a xs[i + 1]? = true := by
  induction xs with
  | nil => simp [Linked]
  | cons x xs ih =>
    constructor
    · intro h i a ha
      cases i with
      | zero =>
        have hx : x = a := by simpa using ha
        subst a
        simpa [List.head?_eq_getElem?] using h.1
      | succ i =>
        exact ih.mp h.2 i a (by simpa using ha)
    · intro h
      refine ⟨?_, ih.mpr (fun i a ha ↦ h (i + 1) a (by simpa using ha))⟩
      simpa [List.head?_eq_getElem?] using h 0 x rfl

private theorem ofFn_get {n : ℕ} (f : ℕ → ℕ) (i : ℕ) :
    (List.ofFn fun j : Fin n ↦ f j.val)[i]? = neighbor f n i := by
  by_cases hi : i < n
  · rw [neighbor, ite_eq_left hi, List.getElem?_eq_getElem (by simpa using hi)]
    simp
  · rw [neighbor, ite_eq_right hi, List.getElem?_eq_none_iff]
    simpa using Nat.le_of_not_gt hi

private theorem linked_axis {n : ℕ} {f : ℕ → ℕ} {W : Words} {s : Bool}
    (hl : ∀ i, i < n → nextEntry W s (f i) (neighbor f n (i + 1)) = true) :
    Linked (nextEntry W s) (List.ofFn fun j : Fin n ↦ f j.val) := by
  apply linked_iff_getElem.mpr
  intro i a ha
  rw [ofFn_get, neighbor] at ha
  split at ha
  · obtain rfl : f i = a := Option.some.inj ha
    rw [ofFn_get]
    exact hl i ‹i < n›
  · cases ha

private theorem nextEntry_none {W : Words} {s : Bool} {a : ℕ} :
    nextEntry W s a none = true ↔ a = 0 := by
  by_cases ha : a = 0 <;> simp [nextEntry, ha]

private theorem linked_end {W : Words} {s : Bool} {xs : List ℕ} {i a : ℕ}
    (hl : Linked (nextEntry W s) xs) (ha : xs[i]? = some a) :
    i + 1 < xs.length ↔ a ≠ 0 := by
  have hn := linked_iff_getElem.mp hl i a ha
  constructor
  · intro hi he
    subst a
    simp [nextEntry, List.getElem?_eq_getElem hi] at hn
  · intro hz
    by_contra! hi
    rw [List.getElem?_eq_none hi, nextEntry_none] at hn
    exact hz hn

private theorem drop_emit {W : Words} {s m : Bool} {xs : List ℕ} {i a : ℕ}
    (h : xs[i]? = some a) :
    (xs.drop i).filterMap (emitted W s m) =
      (emitted W s m a).toList ++ (xs.drop (i + 1)).filterMap (emitted W s m) := by
  have hi : i < xs.length := by
    by_contra! hn
    simp [List.getElem?_eq_none hn] at h
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h
  subst a
  calc
    _ = (xs[i] :: xs.drop (i + 1)).filterMap (emitted W s m) :=
      congrArg (List.filterMap (emitted W s m)) (List.drop_eq_getElem_cons hi)
    _ = _ := by
      cases he : emitted W s m xs[i] <;> rw [List.filterMap_cons, he] <;> rfl

private theorem equal_from_active {W : Words} {xs ys : List ℕ} {g : ℕ → ℕ → ℕ}
    (hg : GridRules W ys.length xs.length g)
    (hx : Linked (nextEntry W false) xs) (hy : Linked (nextEntry W true) ys)
    (hp : ∀ r c a b, xs[c]? = some a → ys[r]? = some b →
      trackValue false (g r c) = a ∧ trackValue true (g r c) = b)
    (m : Bool) (r c : ℕ) (hr : r < ys.length) (hc : c < xs.length)
    (ha : active m (g r c) = true) :
    (xs.drop c).filterMap (emitted W false m) = (ys.drop r).filterMap (emitted W true m) := by
  have hxc : xs[c]? = some xs[c] := List.getElem?_eq_getElem hc
  have hyr : ys[r]? = some ys[r] := List.getElem?_eq_getElem hr
  obtain ⟨hpx, hpy⟩ := hp r c _ _ hxc hyr
  have ex : atCell W false m (g r c) = emitted W false m xs[c] := by simp [atCell, hpx]
  have ey : atCell W true m (g r c) = emitted W true m ys[r] := by simp [atCell, hpy]
  cases h₁ : emitted W false m xs[c] with
  | none =>
    have hn : c + 1 < xs.length := (linked_end hx hxc).mpr (by
      intro he
      simp [he, emitted] at h₁)
    have hh := hg.right r c hr hc
    rw [neighbor, ite_eq_left hn] at hh
    rw [drop_emit hxc, h₁]
    exact equal_from_active hg hx hy hp m r (c + 1) hr hn
      (adjacent_active hh ha (ex.trans h₁))
  | some i =>
    cases h₂ : emitted W true m ys[r] with
    | none =>
      have hn : r + 1 < ys.length := (linked_end hy hyr).mpr (by
        intro he
        simp [he, emitted] at h₂)
      have hh := hg.down r c hr hc
      rw [neighbor, ite_eq_left hn] at hh
      rw [drop_emit hyr, h₂]
      exact equal_from_active hg hx hy hp m (r + 1) c hn hc
        (adjacent_active hh ha (ey.trans h₂))
    | some j =>
      have he := agree_emitted (hg.agree r c hr hc) ha (ex.trans h₁) (ey.trans h₂)
      subst j
      rw [drop_emit hxc, drop_emit hyr, h₁, h₂]
      by_cases hz : i = 0
      · subst i
        have hxz := emitted_zero_iff.mp h₁
        have hyz := emitted_zero_iff.mp h₂
        have hcx : xs.length ≤ c + 1 := by
          by_contra! hlt
          exact (linked_end hx hxc).mp hlt hxz
        have hry : ys.length ≤ r + 1 := by
          by_contra! hlt
          exact (linked_end hy hyr).mp hlt hyz
        rw [List.drop_eq_nil_of_le hcx, List.drop_eq_nil_of_le hry]
        rfl
      · have hn : c + 1 < xs.length :=
          (linked_end hx hxc).mpr (fun h ↦ hz (Option.some.inj (h₁.symm.trans
            (emitted_zero_iff.mpr h))))
        have hm : r + 1 < ys.length :=
          (linked_end hy hyr).mpr (fun h ↦ hz (Option.some.inj (h₂.symm.trans
            (emitted_zero_iff.mpr h))))
        exact congrArg ((Option.some i).toList ++ ·) (equal_from_active hg hx hy hp m
          (r + 1) (c + 1) hm hn
            (diagonal_active (hg.diag r c hm hn) ha (ex.trans h₁) (ey.trans h₂)))
termination_by xs.length + ys.length - (r + c)

private theorem start_of_track {W : Words} {s : Bool} {ids : List ℕ} {a : ℕ}
    (hi : ∀ i ∈ ids, 0 < (W s i).length) (ha : (Track W s ids).head? = some a)
    (hs : starts W s a = true) (ht : tile a = 0) : ids.head? = some 0 := by
  cases ids with
  | nil =>
    have : a = 0 := by simpa [Track, eq_comm] using ha
    simp [starts, this] at hs
  | cons i ids =>
    have hp := hi i (by simp)
    cases he : (W s i).length with
    | zero => omega
    | succ n =>
      have : entry i n = a := by simpa [Track, block, he] using ha
      rw [← this, tile_entry] at ht
      simp [ht]

private def IndexSolution (W : Words) : Prop :=
  ∃ ids : List ℕ, ids.head? = some 0 ∧
    (∀ i ∈ ids, 0 < (W false i).length) ∧ (∀ i ∈ ids, 0 < (W true i).length) ∧
    ids.flatMap (W false) = ids.flatMap (W true)

private theorem GridRules.solution {W : Words} {h w : ℕ} {g : ℕ → ℕ → ℕ}
    (hg : GridRules W h w g) (hh : 0 < h) (hw : 0 < w) : IndexSolution W := by
  let xs := List.ofFn fun i : Fin w ↦ trackValue false (g 0 i.val)
  let ys := List.ofFn fun i : Fin h ↦ trackValue true (g i.val 0)
  have hxl : xs.length = w := List.length_ofFn
  have hyl : ys.length = h := List.length_ofFn
  have hx : Linked (nextEntry W false) xs := by
    apply linked_axis (f := fun i ↦ trackValue false (g 0 i))
    intro i hi
    have ht := adjacent_next (hg.right 0 i hh hi)
    by_cases hn : i + 1 < w <;> simpa [neighbor, hn] using ht
  have hy : Linked (nextEntry W true) ys := by
    apply linked_axis (f := fun i ↦ trackValue true (g i 0))
    intro i hi
    have ht := adjacent_next (hg.down i 0 hi hw)
    by_cases hn : i + 1 < h <;> simpa [neighbor, hn] using ht
  have hp r c a b (hxa : xs[c]? = some a) (hyb : ys[r]? = some b) :
      trackValue false (g r c) = a ∧ trackValue true (g r c) = b := by
    rw [show xs[c]? = neighbor (fun i ↦ trackValue false (g 0 i)) w c from
      ofFn_get (fun i ↦ trackValue false (g 0 i)) c] at hxa
    rw [show ys[r]? = neighbor (fun i ↦ trackValue true (g i 0)) h r from
      ofFn_get (fun i ↦ trackValue true (g i 0)) r] at hyb
    have hc : c < w :=
      (show c < w ∧ trackValue false (g 0 c) = a from by simpa [neighbor] using hxa).1
    have hr : r < h :=
      (show r < h ∧ trackValue true (g r 0) = b from by simpa [neighbor] using hyb).1
    rw [neighbor, ite_eq_left hc, Option.some.injEq] at hxa
    rw [neighbor, ite_eq_left hr, Option.some.injEq] at hyb
    exact ⟨(hg.horizontal r c hr hc).trans hxa, (hg.vertical r c hr hc).trans hyb⟩
  have hs (s : Bool) : starts W s (trackValue s (g 0 0)) = true ∧
      tile (trackValue s (g 0 0)) = 0 := by
    simpa using both_true.mp (Bool.and_eq_true_iff.mp hg.first).1 s
  have he (m : Bool) : xs.filterMap (emitted W false m) = ys.filterMap (emitted W true m) := by
    have hactive := both_true.mp (Bool.and_eq_true_iff.mp hg.first).2 m
    have hgrid : GridRules W ys.length xs.length g := by simpa only [hxl, hyl] using hg
    simpa using equal_from_active hgrid hx hy hp m 0 0 (by rwa [hyl]) (by rwa [hxl]) hactive
  have hx₀ : xs.head? = some (trackValue false (g 0 0)) := by
    rw [List.head?_eq_getElem?]
    exact (ofFn_get (fun i ↦ trackValue false (g 0 i)) 0).trans (ite_eq_left hw)
  have hy₀ : ys.head? = some (trackValue true (g 0 0)) := by
    rw [List.head?_eq_getElem?]
    exact (ofFn_get (fun i ↦ trackValue true (g i 0)) 0).trans (ite_eq_left hh)
  obtain ⟨xids, hxi, hxs⟩ := extract_track xs hx ⟨_, hx₀, Or.inr (hs false).1⟩
  obtain ⟨yids, hyi, hys⟩ := extract_track ys hy ⟨_, hy₀, Or.inr (hs true).1⟩
  have hidx := he true
  rw [hxs, hys, track_emit_indices hxi, track_emit_indices hyi, List.append_cancel_right_eq] at hidx
  have hids : xids = yids := (List.map_injective_iff.mpr Nat.succ_injective) hidx
  subst yids
  have hletters := he false
  rw [hxs, hys, track_emit_letters, track_emit_letters, List.append_cancel_right_eq] at hletters
  exact ⟨xids, start_of_track hxi (hxs ▸ hx₀) (hs false).1 (hs false).2,
    hxi, hyi, (List.map_injective_iff.mpr Nat.succ_injective) hletters⟩

private def gridCode (W : Words) (xs ys : List ℕ) (r c : ℕ) : ℕ :=
  cellCode (xs[c]?.getD 0) (ys[r]?.getD 0)
    (decide ((xs.drop c).filterMap (emitted W false false) =
      (ys.drop r).filterMap (emitted W true false)))
    (decide ((xs.drop c).filterMap (emitted W false true) =
      (ys.drop r).filterMap (emitted W true true)))

private theorem gridCode_active {W : Words} {xs ys : List ℕ} {r c : ℕ} {m : Bool} :
    active m (gridCode W xs ys r c) = true ↔
      (xs.drop c).filterMap (emitted W false m) = (ys.drop r).filterMap (emitted W true m) := by
  cases m <;> simp [gridCode]

private theorem gridCode_right {W : Words} {xs ys : List ℕ} {r c : ℕ} :
    trackValue false (gridCode W xs ys r c) = xs[c]?.getD 0 := by
  simp [gridCode]

private theorem gridCode_down {W : Words} {xs ys : List ℕ} {r c : ℕ} :
    trackValue true (gridCode W xs ys r c) = ys[r]?.getD 0 := by
  simp [gridCode]

private theorem gridCode_rules {W : Words} {xs ys : List ℕ}
    (hx : Linked (nextEntry W false) xs) (hy : Linked (nextEntry W true) ys)
    (hstart : firstCell W (gridCode W xs ys 0 0) = true) :
    GridRules W ys.length xs.length (gridCode W xs ys) := by
  have hproj (r c : ℕ) (hr : r < ys.length) (hc : c < xs.length) :
      trackValue false (gridCode W xs ys r c) = xs[c] ∧
      trackValue true (gridCode W xs ys r c) = ys[r] := by
    simp [gridCode, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hc]
  have hxnext (r c : ℕ) (hr : r < ys.length) :
      (neighbor (gridCode W xs ys r) xs.length c).map (trackValue false) = xs[c]? := by
    by_cases hi : c < xs.length
    · simp [neighbor, hi, (hproj r c hr hi).1]
    · simp [neighbor, hi]
  have hynext (r c : ℕ) (hc : c < xs.length) :
      (neighbor (fun i ↦ gridCode W xs ys i c) ys.length r).map (trackValue true) = ys[r]? := by
    by_cases hi : r < ys.length
    · simp [neighbor, hi, (hproj r c hi hc).2]
    · simp [neighbor, hi]
  refine ⟨hstart, ?_, ?_, ?_, ?_⟩
  · intro r c hr hc
    have hxc : xs[c]? = some xs[c] := List.getElem?_eq_getElem hc
    have hnext := linked_iff_getElem.mp hx c _ hxc
    simp only [adjacent, Bool.and_eq_true, both_true, hxnext _ _ hr, (hproj r c hr hc).1]
    refine ⟨⟨hnext, ?_⟩, ?_⟩
    · by_cases hi : c + 1 < xs.length <;> simp [neighbor, hi, gridCode_down]
    · intro m
      by_cases hs : skipSide W false m (gridCode W xs ys r c) = true
      · obtain ⟨ha, he⟩ := Bool.and_eq_true_iff.mp hs
        have hem : emitted W false m xs[c] = none := by
          simpa [atCell, (hproj r c hr hc).1] using he
        have hn : c + 1 < xs.length := (linked_end hx hxc).mpr (by
          intro hz
          simp [hz, emitted] at hem)
        have hdrop := gridCode_active.mp ha
        rw [drop_emit hxc, hem] at hdrop
        have hf : active m (gridCode W xs ys r (c + 1)) = true := gridCode_active.mpr hdrop
        simp [hs, neighbor, hn, hf]
      · simp [Bool.eq_false_iff.mpr hs]
  · intro r c hr hc
    have hyr : ys[r]? = some ys[r] := List.getElem?_eq_getElem hr
    have hnext := linked_iff_getElem.mp hy r _ hyr
    simp only [adjacent, Bool.and_eq_true, both_true, hynext _ _ hc, (hproj r c hr hc).2]
    refine ⟨⟨hnext, ?_⟩, ?_⟩
    · by_cases hi : r + 1 < ys.length <;> simp [neighbor, hi, gridCode_right]
    · intro m
      by_cases hs : skipSide W true m (gridCode W xs ys r c) = true
      · obtain ⟨ha, he⟩ := Bool.and_eq_true_iff.mp hs
        have hem : emitted W true m ys[r] = none := by
          simpa [atCell, (hproj r c hr hc).2] using he
        have hn : r + 1 < ys.length := (linked_end hy hyr).mpr (by
          intro hz
          simp [hz, emitted] at hem)
        have hdrop := gridCode_active.mp ha
        rw [drop_emit hyr, hem] at hdrop
        have hf : active m (gridCode W xs ys (r + 1) c) = true := gridCode_active.mpr hdrop
        simp [hs, neighbor, hn, hf]
      · simp [Bool.eq_false_iff.mpr hs]
  · intro r c hr hc
    apply both_true.mpr
    intro m
    by_cases ha : active m (gridCode W xs ys r c) = true
    · have h := gridCode_active.mp ha
      rw [drop_emit (List.getElem?_eq_getElem hc), drop_emit (List.getElem?_eq_getElem hr)] at h
      cases h₁ : emitted W false m xs[c] <;> cases h₂ : emitted W true m ys[r]
      all_goals
        simp only [ha, Bool.not_true, Bool.false_or, atCell, (hproj r c hr hc).1,
          (hproj r c hr hc).2, h₁, h₂]
        first | rfl | simp_all
    · simp [Bool.eq_false_iff.mpr ha]
  · intro r c hr hc
    apply both_true.mpr
    intro m
    have hr₀ : r < ys.length := by omega
    have hc₀ : c < xs.length := by omega
    by_cases ha : active m (gridCode W xs ys r c) = true
    · have h := gridCode_active.mp ha
      rw [drop_emit (List.getElem?_eq_getElem hc₀), drop_emit (List.getElem?_eq_getElem hr₀)] at h
      cases h₁ : emitted W false m xs[c] <;> cases h₂ : emitted W true m ys[r]
      all_goals
        simp only [ha, Bool.true_and, atCell, (hproj r c hr₀ hc₀).1, (hproj r c hr₀ hc₀).2, h₁, h₂]
        first
        | rfl
        | apply gridCode_active.mpr
          simpa [h₁, h₂] using (List.cons.inj (by simpa [h₁, h₂] using h)).2
    · simp [Bool.eq_false_iff.mpr ha]

/-! ### The reduction from modified Post correspondence -/

open Cslib.Decidability
open Cslib.Decidability.Post
open Encodable

private def dominoAt {α : Type*} (P : List (Domino α)) (i : ℕ) : Domino α :=
  P[i]?.getD ([], [])

private def words {α : Type*} [Primcodable α] (P : List (Domino α)) : Words :=
  fun s i ↦ (if s then (dominoAt P i).2 else (dominoAt P i).1).map encode

private theorem index_in_bounds {α : Type*} [Primcodable α] {P : List (Domino α)}
    {s : Bool} {i : ℕ} (hi : 0 < (words P s i).length) : i < P.length := by
  by_contra! ho
  cases s <;> simp [words, dominoAt, List.getElem?_eq_none ho] at hi

private theorem dominoAt_mem {α : Type*} {P : List (Domino α)} {i : ℕ} (hi : i < P.length) :
    dominoAt P i ∈ P := by
  simp [dominoAt, List.getElem?_eq_getElem hi]

private theorem exists_indices {α : Type*} {P ds : List (Domino α)}
    (hs : ∀ d ∈ ds, d ∈ P) :
    ∃ ids : List ℕ, (∀ i ∈ ids, i < P.length) ∧ ids.map (dominoAt P) = ds := by
  induction ds with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons d ds ih =>
    obtain ⟨i, hi, hd⟩ := List.mem_iff_getElem.mp (hs d (by simp))
    obtain ⟨ids, hb, he⟩ := ih (fun d hd ↦ hs d (List.mem_cons_of_mem _ hd))
    refine ⟨i :: ids, ?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hi, hb⟩
    · have h : dominoAt P i = d := by simp [dominoAt, List.getElem?_eq_getElem hi, hd]
      simp only [List.map_cons, h, he]

private theorem words_flatMap {α : Type*} [Primcodable α] (P : List (Domino α)) (ids : List ℕ)
    (s : Bool) : ids.flatMap (words P s) =
      (if s then bottom (ids.map (dominoAt P)) else top (ids.map (dominoAt P))).map encode := by
  induction ids with
  | nil => cases s <;> rfl
  | cons i ids ih =>
    rw [List.flatMap_cons, ih]
    cases s <;> simp [words]

private theorem indexSolution_iff_mpcp {α : Type*} [Primcodable α]
    (P : List (Domino α)) (hn : NonemptyWords P) : IndexSolution (words P) ↔ MPCP P := by
  constructor
  · rintro ⟨ids, hfirst, hx, _, heq⟩
    cases ids with
    | nil => simp at hfirst
    | cons i ids =>
      have hi : i = 0 := by simpa using hfirst
      subst i
      have hp := index_in_bounds (hx 0 (by simp))
      have hm : P.head? = some (dominoAt P 0) := by
        simp [List.head?_eq_getElem?, dominoAt, List.getElem?_eq_getElem hp]
      have he := (List.map_injective_iff.mpr encode_injective) (by
        simpa only [words_flatMap, Bool.false_eq_true, ite_false, ite_true] using heq)
      refine ⟨_, ids.map (dominoAt P), hm, by simp, ?_, he⟩
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp
        (show d ∈ (0 :: ids).map (dominoAt P) from hd)
      exact dominoAt_mem (index_in_bounds (hx i hi))
  · rintro ⟨d, ds, hd, _, hmem, he⟩
    obtain ⟨ids, hb, he'⟩ := exists_indices (fun e hm ↦ hmem e (List.mem_cons_of_mem _ hm))
    have hmap : (0 :: ids).map (dominoAt P) = d :: ds := by
      have hd' : P[0]? = some d := by rwa [List.head?_eq_getElem?] at hd
      change dominoAt P 0 :: ids.map (dominoAt P) = _
      rw [dominoAt, hd', Option.getD_some, he']
    have hnon (s : Bool) (i : ℕ) (hi : i ∈ 0 :: ids) : 0 < (words P s i).length := by
      have hm : dominoAt P i ∈ P :=
        hmem _ (hmap ▸ List.mem_map.mpr ⟨i, hi, rfl⟩)
      cases s
      · simpa [words, List.length_pos_iff] using (hn _ hm).1
      · simpa [words, List.length_pos_iff] using (hn _ hm).2
    refine ⟨0 :: ids, rfl, hnon false, hnon true, ?_⟩
    rw [words_flatMap P (0 :: ids) false, words_flatMap P (0 :: ids) true, hmap]
    exact congrArg (List.map encode) he

private def span {α : Type*} (P : List (Domino α)) : ℕ :=
  (top P).length + (bottom P).length

private def trackBound {α : Type*} (P : List (Domino α)) : ℕ :=
  entry P.length (span P)

private def alphabetBound {α : Type*} (P : List (Domino α)) : ℕ :=
  Nat.pair (Nat.pair (trackBound P) (trackBound P)) (Nat.pair 1 1) + 1

private theorem pair_mono {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) :
    Nat.pair a b ≤ Nat.pair c d :=
  (show Nat.pair a b ≤ Nat.pair c b from
    (show StrictMono (fun n ↦ Nat.pair n b) from fun _ _ h ↦
      Nat.pair_lt_pair_left b h).monotone ha).trans
    ((show StrictMono (Nat.pair c) from fun _ _ h ↦ Nat.pair_lt_pair_right c h).monotone hb)

private theorem length_le_flatMap {α β : Type*} (f : α → List β) {xs : List α} {a : α}
    (ha : a ∈ xs) : (f a).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => cases ha
  | cons b bs ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | hm
    · omega
    · have := ih hm
      omega

private theorem mem_block {i n a : ℕ} (ha : a ∈ block i n) :
    ∃ j < n, a = entry i j := by
  induction n with
  | zero => cases ha
  | succ n ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact ⟨n, by omega, rfl⟩
    · obtain ⟨j, hj, he⟩ := ih ht
      exact ⟨j, by omega, he⟩

private theorem track_bounded {α : Type*} [Primcodable α] (P : List (Domino α)) (s : Bool)
    {ids : List ℕ} {a : ℕ} (ha : a ∈ Track (words P) s ids) : a ≤ trackBound P := by
  rcases List.mem_append.mp ha with hb | hs
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hb
    obtain ⟨j, hj, rfl⟩ := mem_block hi
    have hbound := index_in_bounds (show 0 < (words P s i).length by omega)
    have hdom : dominoAt P i ∈ P := dominoAt_mem hbound
    have hc : (words P s i).length ≤ span P := by
      cases s
      · have he := length_le_flatMap Prod.fst hdom
        simp only [words, Bool.false_eq_true, ite_false, List.length_map]
        exact he.trans (Nat.le_add_right _ _)
      · have he := length_le_flatMap Prod.snd hdom
        simp only [words, ite_true, List.length_map]
        exact he.trans (Nat.le_add_left _ _)
    exact Nat.add_le_add_right (pair_mono (Nat.le_of_lt hbound) (by omega)) 1
  · have : a = 0 := by simpa using hs
    simp [this]

private theorem gridCode_bounded {α : Type*} [Primcodable α] (P : List (Domino α))
    (ids : List ℕ) (r c : ℕ) :
    gridCode (words P) (Track (words P) false ids) (Track (words P) true ids) r c <
      alphabetBound P := by
  have ht (s : Bool) (i : ℕ) : (Track (words P) s ids)[i]?.getD 0 ≤ trackBound P := by
    cases he : (Track (words P) s ids)[i]? with
    | none => exact Nat.zero_le _
    | some a => exact track_bounded P s (List.mem_iff_getElem?.mpr ⟨i, he⟩)
  have hbool (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  unfold gridCode cellCode alphabetBound
  exact Nat.lt_succ_of_le (pair_mono (pair_mono (ht false c) (ht true r))
    (pair_mono (hbool _) (hbool _)))

private theorem first_of_tracks {W : Words} {ids : List ℕ}
    (hfirst : ids.head? = some 0)
    (hx : ∀ i ∈ ids, 0 < (W false i).length) (hy : ∀ i ∈ ids, 0 < (W true i).length)
    (he : ids.flatMap (W false) = ids.flatMap (W true)) :
    firstCell W (gridCode W (Track W false ids) (Track W true ids) 0 0) = true := by
  have hg (s : Bool) (hs : ∀ i ∈ ids, 0 < (W s i).length) :
      starts W s ((Track W s ids)[0]?.getD 0) = true ∧
        tile ((Track W s ids)[0]?.getD 0) = 0 := by
    cases ids with
    | nil => simp at hfirst
    | cons i ids =>
      have hi : i = 0 := by simpa using hfirst
      subst i
      have hpos := hs 0 (by simp)
      cases hn : (W s 0).length with
      | zero => omega
      | succ n => simp [Track, hn, block, starts]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨both_true.mpr ?_, both_true.mpr ?_⟩
  · intro s
    cases s
    · simpa [gridCode_right] using hg false hx
    · simpa [gridCode_down] using hg true hy
  · intro m
    apply gridCode_active.mpr
    cases m
    · rw [List.drop_zero, List.drop_zero, track_emit_letters, track_emit_letters, he]
    · rw [List.drop_zero, List.drop_zero, track_emit_indices hx, track_emit_indices hy]

private theorem nonuniversal_iff_indexSolution {α : Type*} [Primcodable α]
    (P : List (Domino α)) :
    ¬universal (checkAutomaton (pictureChecks (words P) (alphabetBound P))) ↔
      IndexSolution (words P) := by
  classical
  constructor
  · intro hu
    have hx := checks_wellFormed (pictureChecks (words P) (alphabetBound P))
    have he : ¬∀ h w, 0 < h → 0 < w →
        ∀ p : Picture (alphabetBound P) h w,
          (checkAutomaton (pictureChecks (words P) (alphabetBound P))).Accepts p :=
      fun ha ↦ hu ⟨hx, ha⟩
    push Not at he
    obtain ⟨h, w, hh, hw, p, hr⟩ := he
    exact ((correct_iff_grid hh hw).mp (correct_of_rejected hr)).solution hh hw
  · rintro ⟨ids, hfirst, hx, hy, he⟩ hu
    let xs := Track (words P) false ids
    let ys := Track (words P) true ids
    let g := gridCode (words P) xs ys
    have hp : GridRules (words P) ys.length xs.length g :=
      gridCode_rules (track_linked hx) (track_linked hy) (first_of_tracks hfirst hx hy he)
    have hh : 0 < ys.length := by simp [ys, Track]
    have hw : 0 < xs.length := by simp [xs, Track]
    let p : Picture (alphabetBound P) ys.length xs.length :=
      fun r c ↦ ⟨g r c, gridCode_bounded P ids _ _⟩
    have hg : GridRules (words P) ys.length xs.length (gridOf p) := by
      have h (r c : ℕ) (hr : r < ys.length) (hc : c < xs.length) : gridOf p r c = g r c := by
        simp [gridOf, read_eq p r c hr hc, p]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [h 0 0 hh hw]
        exact hp.first
      · intro r c hr hc
        rw [h r c hr hc]
        by_cases hc' : c + 1 < xs.length
        · simpa [neighbor, hc', h r (c + 1) hr hc'] using hp.right r c hr hc
        · simpa [neighbor, hc'] using hp.right r c hr hc
      · intro r c hr hc
        rw [h r c hr hc]
        by_cases hr' : r + 1 < ys.length
        · simpa [neighbor, hr', h (r + 1) c hr' hc] using hp.down r c hr hc
        · simpa [neighbor, hr'] using hp.down r c hr hc
      · intro r c hr hc
        rw [h r c hr hc]
        exact hp.agree r c hr hc
      · intro r c hr hc
        rw [h r c (by omega) (by omega), h (r + 1) (c + 1) hr hc]
        exact hp.diag r c hr hc
    exact rejected_of_correct ((correct_iff_grid hh hw).mpr hg) (hu.2 _ _ hh hw p)

private def trivialUniversal : Automaton := ⟨1, 1, 0, 0, []⟩

private theorem universal_trivialUniversal : universal trivialUniversal := by
  refine ⟨⟨by decide, by decide, fun t h ↦ ?_⟩, fun _ _ _ _ _ ↦ ⟨1, 1, .refl⟩⟩
  cases h

private def reduceMPCP {α : Type*} [Primcodable α] (P : List (Domino α)) : Automaton :=
  if nonemptyWordsB P then checkAutomaton (pictureChecks (words P) (alphabetBound P))
  else trivialUniversal

private theorem reduceMPCP_correct {α : Type*} [Primcodable α] (P : List (Domino α)) :
    NonemptyWords P ∧ MPCP P ↔ ¬universal (reduceMPCP P) := by
  by_cases he : nonemptyWordsB P = true
  · have hn := nonemptyWordsB_iff.mp he
    simp only [reduceMPCP, ite_eq_left he, nonuniversal_iff_indexSolution, hn, true_and]
    exact (indexSolution_iff_mpcp P hn).symm
  · have hn : ¬NonemptyWords P := fun h ↦ he (nonemptyWordsB_iff.mpr h)
    simp [reduceMPCP, he, hn, universal_trivialUniversal]

/-! ### Computability of the reduction -/

section Primrec

variable {β : Type*} [Primcodable β]

private theorem primrec_boolIf {γ : Type*} [Primcodable γ]
    {f : β → Bool} {g h : β → γ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun x ↦ if f x then g x else h x :=
  (Primrec.cond hf hg hh).of_eq fun x ↦ by cases f x <;> rfl

private theorem primrec_getDefault {γ : Type*} [Primcodable γ]
    {f : β → Option γ} (hf : Primrec f) (v : γ) :
    Primrec fun x ↦ (f x).getD v :=
  (Primrec.option_casesOn hf (Primrec.const v) Primrec.snd.to₂).of_eq fun x ↦ by
    cases f x <;> rfl

private theorem primrec_isNone {γ : Type*} [Primcodable γ] {f : β → Option γ}
    (hf : Primrec f) : Primrec fun x ↦ (f x).isNone :=
  (Primrec.not.comp (Primrec.option_isSome.comp hf)).of_eq fun x ↦ by cases f x <;> rfl

private theorem primrec_entry : Primrec₂ entry :=
  (Primrec.succ.comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).to₂

private theorem primrec_tile : Primrec tile :=
  Primrec.fst.comp (Primrec.unpair.comp Primrec.pred)

private theorem primrec_offset : Primrec offset :=
  Primrec.snd.comp (Primrec.unpair.comp Primrec.pred)

private theorem primrec_trackValue (s : Bool) : Primrec (trackValue s) := by
  have h := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  cases s
  · exact Primrec.fst.comp h
  · exact Primrec.snd.comp h

private theorem primrec_active (m : Bool) : Primrec (active m) := by
  have h := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  cases m
  · exact Primrec.not.comp (Primrec.beq.comp (Primrec.fst.comp h) (Primrec.const 0))
  · exact Primrec.not.comp (Primrec.beq.comp (Primrec.snd.comp h) (Primrec.const 0))

private theorem primrec_starts {W : β → Words}
    (hW : ∀ s : Bool, Primrec₂ (fun (x : β) (i : ℕ) ↦ W x s i))
    (s : Bool) {a : β → ℕ} (ha : Primrec a) :
    Primrec fun x ↦ starts (W x) s (a x) :=
  Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp ha (Primrec.const 0)))
    (Primrec.beq.comp (Primrec.succ.comp (primrec_offset.comp ha))
      (Primrec.list_length.comp ((hW s).comp Primrec.id (primrec_tile.comp ha))))

private theorem primrec_nextEntry {W : β → Words}
    (hW : ∀ s : Bool, Primrec₂ (fun (x : β) (i : ℕ) ↦ W x s i))
    (s : Bool) {a : β → ℕ} {b : β → Option ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x ↦ nextEntry (W x) s (a x) (b x) := by
  have hstart := primrec_starts (W := fun x : β × ℕ ↦ W x.1)
    (fun z ↦ (hW z).comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right) s Primrec.snd
  exact Primrec.ite (Primrec.eq.comp ha (Primrec.const 0)) (primrec_isNone hb)
    (Primrec.ite (Primrec.eq.comp (primrec_offset.comp ha) (Primrec.const 0))
      (primrec_getDefault (Primrec.option_map hb
        (Primrec.or.comp (Primrec.beq.comp Primrec.snd (Primrec.const 0)) hstart).to₂) false)
      ((Primrec.eq.comp hb (Primrec.option_some.comp
        (primrec_entry.comp (primrec_tile.comp ha)
          (Primrec.pred.comp (primrec_offset.comp ha))))).decide))

private theorem primrec_emitted {W : β → Words}
    (hW : ∀ s : Bool, Primrec₂ (fun (x : β) (i : ℕ) ↦ W x s i))
    (s m : Bool) {a : β → ℕ} (ha : Primrec a) :
    Primrec fun x ↦ emitted (W x) s m (a x) := by
  have hi := primrec_tile.comp ha
  have hj := primrec_offset.comp ha
  cases m
  · exact Primrec.ite (Primrec.eq.comp ha (Primrec.const 0)) (Primrec.const (some 0))
      (Primrec.option_some.comp (Primrec.succ.comp
        (primrec_getDefault (Primrec.list_getElem?.comp
          (Primrec.list_reverse.comp ((hW s).comp Primrec.id hi)) hj) 0)))
  · have ht : PrimrecPred fun x : β ↦ offset (a x) = 0 :=
      Primrec.eq.comp hj (Primrec.const 0)
    have htail : Primrec fun x : β ↦
        if offset (a x) = 0 then some (tile (a x) + 1) else none :=
      Primrec.ite ht (Primrec.option_some.comp (Primrec.succ.comp hi)) (Primrec.const none)
    exact Primrec.ite (Primrec.eq.comp ha (Primrec.const 0)) (Primrec.const (some 0)) htail

private theorem primrec_both {f : β → Bool → Bool}
    (hl : Primrec fun x ↦ f x false) (hr : Primrec fun x ↦ f x true) :
    Primrec fun x ↦ both (f x) :=
  Primrec.and.comp hl hr

private theorem primrec_firstCell {W : β → Words}
    (hW : ∀ s : Bool, Primrec₂ (fun (x : β) (i : ℕ) ↦ W x s i))
    {a : β → ℕ} (ha : Primrec a) :
    Primrec fun x ↦ firstCell (W x) (a x) := by
  have h (s : Bool) :=
    Primrec.and.comp (primrec_starts (W := W) hW s ((primrec_trackValue s).comp ha))
      (Primrec.beq.comp (primrec_tile.comp ((primrec_trackValue s).comp ha)) (Primrec.const 0))
  exact Primrec.and.comp (primrec_both (h false) (h true))
    (primrec_both ((primrec_active false).comp ha) ((primrec_active true).comp ha))

private theorem primrec_atCell {W : β → Words}
    (hW : ∀ s : Bool, Primrec₂ (fun (x : β) (i : ℕ) ↦ W x s i))
    (s m : Bool) {a : β → ℕ} (ha : Primrec a) :
    Primrec fun x ↦ atCell (W x) s m (a x) :=
  primrec_emitted (W := W) hW s m ((primrec_trackValue s).comp ha)

private theorem primrec_adjacent {W : β → Words}
    (hW : ∀ s : Bool, Primrec₂ (fun (x : β) (i : ℕ) ↦ W x s i))
    (s : Bool) {a : β → ℕ} {b : β → Option ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x ↦ adjacent (W x) s (a x) (b x) := by
  have ht := primrec_nextEntry (W := W) hW s ((primrec_trackValue s).comp ha)
    (Primrec.option_map hb ((primrec_trackValue s).comp Primrec.snd).to₂)
  have hp := primrec_getDefault (Primrec.option_map hb (Primrec.beq.comp
    ((primrec_trackValue (!s)).comp Primrec.snd)
    (((primrec_trackValue (!s)).comp ha).comp Primrec.fst)).to₂) true
  have hm (m : Bool) := Primrec.or.comp
    (Primrec.not.comp (Primrec.and.comp ((primrec_active m).comp ha)
      (primrec_isNone (primrec_atCell (W := W) hW s m ha))))
    (primrec_getDefault (Primrec.option_map hb ((primrec_active m).comp Primrec.snd).to₂) false)
  exact Primrec.and.comp (Primrec.and.comp ht hp) (primrec_both (hm false) (hm true))

private theorem primrec_agree {W : β → Words}
    (hW : ∀ s : Bool, Primrec₂ (fun (x : β) (i : ℕ) ↦ W x s i))
    {a : β → ℕ} (ha : Primrec a) :
    Primrec fun x ↦ agree (W x) (a x) := by
  have hm (m : Bool) :=
    let h₀ := primrec_atCell (W := W) hW false m ha
    let h₁ := primrec_atCell (W := W) hW true m ha
    Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
      (Primrec.not.comp ((primrec_active m).comp ha)) (primrec_isNone h₀))
      (primrec_isNone h₁)) ((Primrec.eq.comp h₀ h₁).decide)
  exact primrec_both (hm false) (hm true)

private theorem primrec_diagonal {W : β → Words}
    (hW : ∀ s : Bool, Primrec₂ (fun (x : β) (i : ℕ) ↦ W x s i))
    {a b : β → ℕ} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x ↦ diagonal (W x) (a x) (b x) := by
  have hm (m : Bool) : Primrec fun x ↦
      !(active m (a x) && (atCell (W x) false m (a x)).isSome &&
        (atCell (W x) true m (a x)).isSome) || active m (b x) := by
    have h₀ : Primrec fun x ↦ (atCell (W x) false m (a x)).isSome :=
      Primrec.option_isSome.comp (primrec_atCell (W := W) hW false m ha)
    have h₁ : Primrec fun x ↦ (atCell (W x) true m (a x)).isSome :=
      Primrec.option_isSome.comp (primrec_atCell (W := W) hW true m ha)
    exact Primrec.or.comp
      (Primrec.not.comp (Primrec.and.comp (Primrec.and.comp ((primrec_active m).comp ha) h₀) h₁))
      ((primrec_active m).comp hb)
  exact primrec_both (hm false) (hm true)

private theorem primrec_checking (i : ℕ) : Primrec (fun a ↦ checking a i) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 3)
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)) (Primrec.const i)

private theorem primrec_single {f : β → Transition} (hf : Primrec f) :
    Primrec fun x ↦ [f x] :=
  Primrec.list_cons.comp hf (Primrec.const [])

private theorem primrec_edge {q q' : β → ℕ} {a : β → Option ℕ}
    (hq : Primrec q) (ha : Primrec a) (hq' : Primrec q') (d : Bool) :
    Primrec fun x ↦ (q x, a x, q' x, d) :=
  Primrec.pair hq (Primrec.pair ha (Primrec.pair hq' (Primrec.const d)))

private theorem primrec_searchEdges (q : ℕ) : Primrec (searchEdges q) := by
  have he {q' : ℕ → ℕ} (h : Primrec q') (d : Bool) :=
    primrec_edge (Primrec.const q) (Primrec.option_some.comp Primrec.id) h d
  exact Primrec.list_cons.comp (he (Primrec.const Search) false)
    (Primrec.list_cons.comp (he (Primrec.const Search) true)
      (Primrec.list_cons.comp (he (primrec_checking 0) false)
        (Primrec.list_cons.comp (he (primrec_checking 1) true)
          (primrec_single (he (primrec_checking 2) false)))))

private theorem primrec_edgeList {a : β → ℕ} {b : β → Option ℕ} {r d g : β → Bool}
    (ha : Primrec a) (hb : Primrec b) (hr : Primrec r) (hd : Primrec d) (hg : Primrec g) :
    Primrec fun x ↦ edgeList (a x) (b x) (r x) (d x) (g x) := by
  have he (i : ℕ) {q' : β → ℕ} (hq' : Primrec q') (d : Bool) :=
    primrec_single (primrec_edge ((primrec_checking i).comp ha) hb hq' d)
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (primrec_boolIf hr (Primrec.const []) (he 0 (Primrec.const Accept) true))
    (primrec_boolIf hd (Primrec.const []) (he 1 (Primrec.const Accept) false)))
    (he 2 ((primrec_checking 3).comp ha) true))
    (primrec_boolIf hg (Primrec.const []) (he 3 (Primrec.const Accept) false))

private theorem primrec_word_comp {γ : Type*} [Primcodable γ] {f : γ → β}
    {word : β → ℕ → List ℕ} (hw : Primrec₂ word) (hf : Primrec f) :
    Primrec₂ (fun (x : γ) (i : ℕ) ↦ word (f x) i) :=
  hw.comp₂ (hf.comp₂ Primrec₂.left) Primrec₂.right

set_option maxHeartbeats 800000 in
-- Elaborating the composition through both nested transition-list enumerations needs this budget.
private theorem primrec_checkAutomaton {wordsFor : β → Words}
    (hw : ∀ s : Bool, Primrec₂ (fun (x : β) (i : ℕ) ↦ wordsFor x s i))
    {k : β → ℕ} (hk : Primrec k) :
    Primrec fun x ↦ checkAutomaton (pictureChecks (wordsFor x) (k x)) := by
  let C (x : β) := pictureChecks (wordsFor x) (k x)
  have hp₁ : Primrec (Prod.fst : β × ℕ → β) := Primrec.fst
  have ha₁ : Primrec (Prod.snd : β × ℕ → ℕ) := Primrec.snd
  let wordsAt₁ (x : β × ℕ) := wordsFor x.1
  have hw₁ (s : Bool) : Primrec₂ (fun x i ↦ wordsAt₁ x s i) :=
    primrec_word_comp (hw s) hp₁
  have hn : Primrec fun x : β × ℕ ↦ checkEdges (C x.1) x.2 none := by
    have hb := (Primrec.const none : Primrec (fun _ : β × ℕ ↦ (none : Option ℕ)))
    have hr := primrec_adjacent (W := wordsAt₁) hw₁ false ha₁ hb
    have hd := primrec_adjacent (W := wordsAt₁) hw₁ true ha₁ hb
    have hg := primrec_agree (W := wordsAt₁) hw₁ ha₁
    have he := primrec_edgeList ha₁ hb (Primrec.and.comp hr hg) hd (Primrec.const true)
    exact he
  have hs : Primrec fun x : (β × ℕ) × ℕ ↦ checkEdges (C x.1.1) x.1.2 (some x.2) := by
    have hp₂ : Primrec (Prod.fst : (β × ℕ) × ℕ → β × ℕ) := Primrec.fst
    have ha := ha₁.comp hp₂
    have hb₀ : Primrec (Prod.snd : (β × ℕ) × ℕ → ℕ) := Primrec.snd
    have hb := Primrec.option_some.comp hb₀
    let wordsAt₂ (x : (β × ℕ) × ℕ) := wordsFor x.1.1
    have hw₂ (s : Bool) : Primrec₂ (fun x i ↦ wordsAt₂ x s i) :=
      primrec_word_comp (hw s) (hp₁.comp hp₂)
    have hr := primrec_adjacent (W := wordsAt₂) hw₂ false ha hb
    have hd := primrec_adjacent (W := wordsAt₂) hw₂ true ha hb
    have hg := primrec_agree (W := wordsAt₂) hw₂ ha
    have hdiag := primrec_diagonal (W := wordsAt₂) hw₂ ha hb₀
    have he := primrec_edgeList ha hb (Primrec.and.comp hr hg) hd hdiag
    exact he
  have htail := Primrec.list_flatMap (Primrec.list_range.comp (hk.comp hp₁)) hs.to₂
  have hfront := primrec_boolIf (primrec_firstCell (W := wordsAt₁) hw₁ ha₁) (Primrec.const [])
    (primrec_single (primrec_edge (Primrec.const Pass)
      (Primrec.option_some.comp ha₁) (Primrec.const Accept) false))
  have hbody := Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp hfront ((primrec_searchEdges Pass).comp ha₁))
    ((primrec_searchEdges Search).comp ha₁)) hn) htail
  have htrans := Primrec.list_flatMap (Primrec.list_range.comp hk) hbody.to₂
  have hstates := Primrec.nat_add.comp (Primrec.const 3)
    (Primrec.nat_mul.comp (Primrec.const 4) hk)
  exact (Primrec.of_equiv_symm (e := Automaton.codeEquiv)).comp
    (Primrec.pair hk (Primrec.pair hstates
      (Primrec.pair (Primrec.const Pass) (Primrec.pair (Primrec.const Accept) htrans))))

private theorem primrec_words {α : Type*} [Primcodable α] (s : Bool) :
    Primrec₂ (fun (P : List (Domino α)) i ↦ words P s i) := by
  have h : Primrec (fun p : List (Domino α) × ℕ ↦ dominoAt p.1 p.2) :=
    Primrec.list_getD ([], [])
  cases s
  · exact (Primrec.list_map (Primrec.fst.comp h) (Primrec.encode.comp Primrec.snd).to₂).to₂
  · exact (Primrec.list_map (Primrec.snd.comp h) (Primrec.encode.comp Primrec.snd).to₂).to₂

private theorem primrec_bound {α : Type*} [Primcodable α] :
    Primrec (alphabetBound : List (Domino α) → ℕ) := by
  have ht := Primrec.list_flatMap (Primrec.id : Primrec (id : List (Domino α) → List (Domino α)))
    (Primrec.fst.comp Primrec.snd).to₂
  have hb := Primrec.list_flatMap (Primrec.id : Primrec (id : List (Domino α) → List (Domino α)))
    (Primrec.snd.comp Primrec.snd).to₂
  have hs := Primrec.nat_add.comp (Primrec.list_length.comp ht) (Primrec.list_length.comp hb)
  have hr := primrec_entry.comp Primrec.list_length hs
  exact Primrec.succ.comp (Primrec₂.natPair.comp (Primrec₂.natPair.comp hr hr)
    (Primrec.const (Nat.pair 1 1)))

private theorem primrec_reduceMPCP {α : Type*} [Primcodable α] :
    Primrec (reduceMPCP : List (Domino α) → Automaton) := by
  have h : Primrec fun P : List (Domino α) ↦
      checkAutomaton (pictureChecks (words P) (alphabetBound P)) :=
    primrec_checkAutomaton (wordsFor := words) primrec_words primrec_bound
  exact primrec_boolIf primrec_nonemptyWordsB h (Primrec.const trivialUniversal)

end Primrec

/-- Universality of two-way nondeterministic two-dimensional automata is
undecidable: no multi-stack Turing machine decides whether a finite automaton
accepts every rectangular picture with at least one row and one column over its finite
alphabet. Both alphabet size and state count vary with the input description. Pictures have
at least one row and one column and a surrounding border of `#` cells. The head starts at `(1, 1)`,
moves only down or right within the bordered rectangle, and accepts by entering
the accepting state.

Source: Taylor J. Smith and Kai Salomaa, "Decision Problems for Restricted
Variants of Two-Dimensional Automata", CIAA 2019, LNCS 11601, pp. 222–234,
doi:10.1007/978-3-030-23679-3_18, Theorem 10 of arXiv:1904.11100v1;
Section 2 gives the model. -/
public theorem not_tm2Decidable_universal :
  ¬Cslib.Decidability.TM2Decidable universal
    := by
    intro h
    obtain ⟨α, _, _, hMPCP⟩ := exists_not_tm2Decidable_mpcp
    exact hMPCP (tm2Decidable_of_manyOneReducible
      ⟨reduceMPCP (α := α), primrec_reduceMPCP.to_comp, reduceMPCP_correct⟩ h.not)

end Cslib.TwoDimensionalAutomataWanted
