/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.FiniteStateConjugacy.Tableau
public import CSLibExt.Computability.Machines.Turing.SingleTape.Classes
public import CSLibExt.Computability.Machines.Turing.SingleTape.TapeView
import Mathlib.Tactic.Abel

/-!
# A plane of successive tape configurations

Column one is the initial head position, also for the empty input. The left and right blank
markers force the two infinite tails of the start row. Each subsequent row checks the tape
write and the unique arriving head. A transition to the halting state is forbidden at its
source, so an extension exists precisely for an infinite run.
-/

@[expose] public section

namespace Cslib.FiniteStateConjugacy

open Cslib.Turing Relation

/-- The blank lower half-plane, a start row with separate left blanks and right blanks
(`token none`), and running cells with their symbol and optional head state. -/
inductive Tile (Γ Q : Type) where
  | below
  | left
  | token (a : Option Γ)
  | run (a : Option Γ) (q : Option Q)
  deriving Fintype

namespace Machine

variable {Γ : Type} [Inhabited Γ] [Fintype Γ] (M : SingleTapeTM Γ)

/-- The finite alphabet associated with `M`. -/
abbrev Cell := Tile Γ M.State

/-- The input word between the two blank markers. -/
def marked (w : List Γ) : List (Cell M) :=
  .left :: w.map (fun a => .token (some a)) ++ [.token none]

/-- A start row with infinite blank tails and the input at columns one through its length. -/
def start (w : List Γ) (x : ℤ) : Cell M :=
  if x ≤ 0 then .left else .token w[(x - 1).toNat]?

/-- The cell at column `x` with the tape centered at `p`. Only a nonhalting state
places a head marker, and then only at column `p`. -/
def row (p : ℤ) (c : M.Cfg) (x : ℤ) : Cell M :=
  .run (c.BiTape.toTape.nth (x - p)) (if x = p then c.state else none)

/-- The state sent by a tile to a neighbor at signed displacement `d`. -/
def send (d : ℤ) : Cell M → Option M.State
  | .run a (some q) =>
    if BiTape.optionMoveOffset (M.tr q a).1.movement = d then (M.tr q a).2 else none
  | _ => none

/-- The new symbol at a running cell, unchanged unless the head is present. -/
def written (a : Option Γ) : Option M.State → Option Γ
  | none => a
  | some q => (M.tr q a).1.symbol

/-- At most one state arrives from the three possible sources, and `q` records the result. -/
def joins {Q : Type} (a b c q : Option Q) : Prop :=
  (b = none ∧ c = none ∧ q = a) ∨ (a = none ∧ c = none ∧ q = b) ∨ (a = none ∧ b = none ∧ q = c)

/-- For the first running row, return the initial state if the preceding start tile is a
left blank, and no state otherwise. This is used at each non-left-blank start tile. -/
def initialHead : Cell M → Option M.State
  | .left => some M.q₀
  | _ => none

/-- The local update. A left blank forces its predecessor, a right blank its successor.
A running head must have a nonhalting transition, and the cell above records the update. -/
def rule : Rule (Cell M) := fun l b r u => match b with
  | .below => True
  | .left => l = .left ∧ u = .run none none
  | .token a => (a = none → r = .token none) ∧ u = .run a (initialHead M l)
  | .run a h => (∀ q, h = some q → (M.tr q a).2 ≠ none) ∧
    ∃ q, u = .run (written M a h) q ∧ joins (send M 1 l) (send M 0 b) (send M (-1) r) q

private theorem marked_zero (w : List Γ) : (marked M w)[0]? = some .left := rfl

private theorem marked_get (w : List Γ) (i : ℕ) (hi : i ≤ w.length) :
    (marked M w)[i + 1]? = some (.token w[i]?) := by
  change (w.map (fun a => Tile.token (Q := M.State) (some a)) ++ [.token none])[i]? = _
  rcases hi.eq_or_lt with rfl | h
  · rw [List.getElem?_append_right (by simp), List.getElem?_eq_none le_rfl]
    simp
  rw [List.getElem?_append_left (by simpa using h), List.getElem?_map]
  simp [h]

private theorem spells_start (w : List Γ) (v : Point → Cell M)
    (hv : ∀ x, v (x, 0) = start M w x) : Spells v (marked M w) := by
  rintro (_ | i) c hc
  · rw [marked_zero] at hc
    simp [hv, start, ← Option.some.inj hc]
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hc
  simp [marked] at hi
  rw [marked_get M w i (by omega)] at hc
  rw [hv, ← Option.some.inj hc, start, ite_eq_right (by omega)]
  simp

private theorem forced_start (w : List Γ) {v : Point → Cell M} (hv : Legal (rule M) v)
    (hm : Spells v (marked M w)) (x : ℤ) : v (x, 0) = start M w x := by
  have hl (n : ℕ) : v (-(n : ℤ), 0) = .left := by
    induction n with
    | zero => simpa using hm 0 _ (marked_zero M w)
    | succ n ih =>
      have h := hv (-n) 0
      rw [ih] at h
      convert h.1 using 2
      congr 1
      omega
  have hr (n : ℕ) : v ((w.length : ℤ) + 1 + n, 0) = .token none := by
    induction n with
    | zero => simpa using hm (w.length + 1) _ (marked_get M w _ le_rfl)
    | succ n ih =>
      have h := hv ((w.length : ℤ) + 1 + n) 0
      rw [ih] at h
      simpa [add_assoc] using h.1 rfl
  unfold start
  split
  next hx => convert hl (-x).toNat using 2; congr 1; omega
  next hx =>
    by_cases h : (x - 1).toNat ≤ w.length
    · have he := hm _ _ (marked_get M w _ h)
      rw [show (((x - 1).toNat + 1 : ℕ) : ℤ) = x by omega] at he
      exact he
    rw [List.getElem?_eq_none (by omega)]
    convert hr (x - w.length - 1).toNat using 2
    congr 1
    omega

private theorem start_step (w : List Γ) (x : ℤ) (u : Cell M) :
    rule M (start M w (x - 1)) (start M w x) (start M w (x + 1)) u ↔
      u = row M 1 (M.initCfg w) x := by
  simp only [row, SingleTapeTM.initCfg, BiTape.nth_toTape_mk₁, start]
  by_cases h : x ≤ 0
  · simp [h, show x - 1 ≤ 0 by omega, rule, show ¬1 ≤ x by omega, show x ≠ 1 by omega]
  have htail : w[(x - 1).toNat]? = none → w[(x + 1 - 1).toNat]? = none := by
    intro hn
    have := List.getElem?_eq_none_iff.mp hn
    exact List.getElem?_eq_none (by omega)
  rw [ite_eq_right h, ite_eq_right (show ¬x + 1 ≤ 0 by omega), ite_eq_left (by omega : 0 ≤ x - 1)]
  by_cases hx : x = 1
  · subst x
    simpa [rule, initialHead] using
      (and_iff_right (show w[0]? = none → Tile.token (Q := M.State) w[1]? = .token none from
        fun hn => congrArg _ (htail hn)) (b := u = .run w[0]? (some M.q₀)))
  rw [ite_eq_right (show ¬x - 1 ≤ 0 by omega), ite_eq_right hx]
  simp only [rule, initialHead, Tile.token.injEq, and_iff_right htail]

/-- Head displacement prescribed by the current symbol and nonhalting state. -/
def displacement (q : M.State) (t : BiTape Γ) := BiTape.optionMoveOffset (M.tr q t.head).1.movement

/-- The configuration after one transition out of a running state, possibly into a halt. -/
def successor (q : M.State) (t : BiTape Γ) : M.Cfg :=
  ⟨(M.tr q t.head).2, (t.write (M.tr q t.head).1.symbol).optionMove (M.tr q t.head).1.movement⟩

private theorem send_row (q : M.State) (t : BiTape Γ) (p x d : ℤ) :
    send M d (row M p ⟨some q, t⟩ x) =
      if x = p ∧ displacement M q t = d then (successor M q t).state else none := by
  by_cases h : x = p
  · subst x
    simp [row, send, displacement, successor, BiTape.head_toTape]
  · simp [row, h, send]

private theorem joins_step {Q : Type} (s h : Option Q) (x p d : ℤ) (hd : -1 ≤ d ∧ d ≤ 1) :
    joins (if x - 1 = p ∧ d = 1 then s else none) (if x = p ∧ d = 0 then s else none)
      (if x + 1 = p ∧ d = -1 then s else none) h ↔ h = if x = p + d then s else none := by
  by_cases he : x = p + d
  · rcases show d = -1 ∨ d = 0 ∨ d = 1 by omega with rfl | rfl | rfl <;>
      subst x <;> simp [joins, show p - 1 ≠ p by omega, show p + -1 ≠ p by omega] <;> grind
  · rw [ite_eq_right (show ¬(x - 1 = p ∧ d = 1) by omega),
      ite_eq_right (show ¬(x = p ∧ d = 0) by omega),
      ite_eq_right (show ¬(x + 1 = p ∧ d = -1) by omega), ite_eq_right he]
    simp [joins]

/-- Specialize `BiTape.nth_toTape_write_optionMove` to the transition at a running head.
In absolute coordinates only the symbol at the old head can change. -/
private theorem tape_update (q : M.State) (t : BiTape Γ) (x p : ℤ) :
    (successor M q t).BiTape.toTape.nth (x - (p + displacement M q t)) =
      written M (t.toTape.nth (x - p)) (if x = p then some q else none) := by
  simp only [successor, displacement, BiTape.nth_toTape_write_optionMove]
  rw [show x - (p + BiTape.optionMoveOffset (M.tr q t.head).1.movement) +
    BiTape.optionMoveOffset (M.tr q t.head).1.movement = x - p by abel]
  by_cases h : x = p <;> simp [sub_eq_zero, h, written, BiTape.head_toTape]

/-- On a genuine running row the local relation checks for a nonhalting transition at the
head and forces exactly the cell of the successor configuration in every column. -/
theorem run_step (q : M.State) (t : BiTape Γ) (p x : ℤ) (u : Cell M) :
    rule M (row M p ⟨some q, t⟩ (x - 1)) (row M p ⟨some q, t⟩ x)
      (row M p ⟨some q, t⟩ (x + 1)) u ↔
    (x = p → (successor M q t).state ≠ none) ∧
      u = row M (p + displacement M q t) (successor M q t) x := by
  let c : M.Cfg := ⟨some q, t⟩
  change ((∀ q', (if x = p then some q else none) = some q' →
    (M.tr q' (t.toTape.nth (x - p))).2 ≠ none) ∧
    ∃ h, u = .run (written M (t.toTape.nth (x - p)) (if x = p then some q else none)) h ∧
      joins (send M 1 (row M p c (x - 1))) (send M 0 (row M p c x))
        (send M (-1) (row M p c (x + 1))) h) ↔ _
  unfold c
  have hj (h : Option M.State) := joins_step (successor M q t).state h x p
    (displacement M q t) (BiTape.optionMoveOffset_bound _)
  simp only [send_row, hj, exists_eq_right]
  apply and_congr
  · by_cases he : x = p <;> simp [he, successor, BiTape.head_toTape]
  · rw [row, tape_update]

private theorem never_halts (w : List Γ) {v : Point → Cell M} (hv : Legal (rule M) v)
    (hm : Spells v (marked M w)) : ¬M.HaltsOn w := by
  have reach (c : M.Cfg) (hc : ReflTransGen M.TransitionRelation (M.initCfg w) c) :
      c.state ≠ none ∧ ∃ p y : ℤ, ∀ x, v (x, y) = row M p c x := by
    induction hc with
    | refl =>
      refine ⟨by simp [SingleTapeTM.initCfg], 1, 1, fun x => ?_⟩
      have h := hv x 0
      simp only [forced_start M w hv hm, zero_add] at h
      exact (start_step M w x _).mp h
    | @tail c c' _ hstep ih =>
      obtain ⟨hne, p, y, hy⟩ := ih
      obtain ⟨_ | q, t⟩ := c
      · exact (hne rfl).elim
      change some (successor M q t) = some c' at hstep
      obtain rfl := Option.some.inj hstep
      have hu (x : ℤ) := hv x y
      simp only [hy] at hu
      exact ⟨((run_step M q t p p _).mp (hu p)).1 rfl, p + displacement M q t, y + 1,
        fun x => ((run_step M q t p x _).mp (hu x)).2⟩
  rintro ⟨c, hc, hs⟩
  exact (reach c hc).1 hs

private def advance : ℤ × M.Cfg → ℤ × M.Cfg
  | (p, ⟨none, t⟩) => (p, ⟨none, t⟩)
  | (p, ⟨some q, t⟩) => (p + displacement M q t, successor M q t)

private def traceAt (w : List Γ) : ℕ → ℤ × M.Cfg
  | 0 => (1, M.initCfg w)
  | n + 1 => advance M (traceAt w n)

private theorem trace_live (w : List Γ) (hn : ¬M.HaltsOn w) (n : ℕ) :
    (traceAt M w n).2.state ≠ none := by
  have reach : ReflTransGen M.TransitionRelation (M.initCfg w) (traceAt M w n).2 := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rw [traceAt]
      generalize he : traceAt M w n = u at ih ⊢
      obtain ⟨p, ⟨_ | q, t⟩⟩ := u
      · exact ih
      · exact ih.tail (M.step_some q t)
  exact fun h => hn ⟨_, reach, h⟩

private def plane (w : List Γ) (a : Point) : Cell M :=
  if a.2 < 0 then .below else if a.2 = 0 then start M w a.1 else
    let u := traceAt M w (a.2 - 1).toNat
    row M u.1 u.2 a.1

private theorem plane_zero (w : List Γ) (x : ℤ) : plane M w (x, 0) = start M w x := by
  simp [plane]

private theorem plane_run (w : List Γ) (x : ℤ) (n : ℕ) :
    plane M w (x, n + 1) = row M (traceAt M w n).1 (traceAt M w n).2 x := by
  simp [plane, show ¬(n : ℤ) + 1 < 0 by omega, show (n : ℤ) + 1 ≠ 0 by omega]

private theorem plane_legal (w : List Γ) (hn : ¬M.HaltsOn w) : Legal (rule M) (plane M w) := by
  intro x y
  rcases lt_trichotomy y 0 with h | rfl | h
  · simp [plane, h, rule]
  · rw [plane_zero, plane_zero, plane_zero, start_step, zero_add]
    exact plane_run M w x 0
  let n := (y - 1).toNat
  have hy : y = (n : ℤ) + 1 := by dsimp [n]; omega
  rw [hy, show (n : ℤ) + 1 + 1 = ((n + 1 : ℕ) : ℤ) + 1 by omega]
  simp only [plane_run]
  have hs := trace_live M w hn n
  have ht := trace_live M w hn (n + 1)
  rw [traceAt] at ht ⊢
  generalize he : traceAt M w n = u at hs ht ⊢
  obtain ⟨p, ⟨_ | q, t⟩⟩ := u
  · exact (hs rfl).elim
  exact (run_step M q t p x _).mpr ⟨fun _ => ht, rfl⟩

/-- The marked word has a legal plane exactly when the deterministic machine never halts.
The left marker puts the initial head at column one even for an empty word. -/
theorem plane_iff (w : List Γ) :
    (∃ v, Legal (rule M) v ∧ Spells v (marked M w)) ↔ ¬M.HaltsOn w := by
  constructor
  · rintro ⟨v, hv, hm⟩
    exact never_halts M w hv hm
  exact fun h => ⟨plane M w, plane_legal M w h, spells_start M w _ (plane_zero M w)⟩

/-- The marked projection belongs to the relation subspace if and only if `M` halts on `w`. -/
theorem halts_iff [DecidableEq (Cell M)] (w : List Γ) (z : Point) :
    project (marks (marked M w)) (cursor z) ∈ generated (relations (forbidden (rule M))) ↔
      M.HaltsOn w := by
  rw [extension_iff, tableau_iff, plane_iff, not_not]

end Machine
end Cslib.FiniteStateConjugacy
