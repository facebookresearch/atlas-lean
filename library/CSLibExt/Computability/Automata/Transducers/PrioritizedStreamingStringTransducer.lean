/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Automata.Transducers.Transducer
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Prioritized streaming string transducers

At each state, high-priority ε-moves precede moves reading the next letter, and those
precede low-priority ε-moves. A run may use an ordered ε-edge at most once until it
reads another letter. Register updates use the old valuation simultaneously. A run
can produce an output only after it consumes the entire input. Among such accepting
runs, the first differing choice decides priority, and a proper extension wins over
stopping. This is the PSST model of Chen et al.,
[Solving string constraints with regex-dependent functions](https://arxiv.org/abs/2111.04298v2),
§4.1, Definition 4.2. The regex compilation and its separate null convention are not
part of this model.
-/

@[expose] public section

namespace Cslib.Automata.PSST

/-- An expression is a word over register names and literal letters. -/
abbrev Expr (A X : Type*) := List (X ⊕ A)

/-- Substitute register contents and concatenate in expression order. -/
def evalExpr {A X : Type*} (v : X → List A) (e : Expr A X) : List A :=
  e.flatMap (fun x => x.elim v (fun a => [a]))

/-- A finite prioritized streaming string transducer. The assignment table is total as a
function, but only entries corresponding to listed transitions are used. -/
structure Machine (Q A X : Type*) where
  /-- The state alphabet is finite. -/
  statesFinite : Finite Q
  /-- The input and output alphabet is finite. -/
  alphabetFinite : Finite A
  /-- The register set is finite. -/
  registersFinite : Finite X
  /-- The state before reading any input. -/
  initial : Q
  /-- Target states on a letter, in decreasing priority. -/
  letter : Q → A → List Q
  /-- Target states of ε-edges preferred to letter edges. -/
  high : Q → List Q
  /-- Target states of ε-edges tried after letter edges. -/
  low : Q → List Q
  /-- No list of letter targets repeats the same edge. -/
  letterNodup : ∀ q a, (letter q a).Nodup
  /-- Each ordered ε-edge belongs to at most one position and one priority class. -/
  epsilonNodup : ∀ q, (high q ++ low q).Nodup
  /-- Simultaneous assignments; `none` denotes an ε-edge. -/
  update : Q → Option A → Q → X → Expr A X
  /-- Only states with an output expression can accept. -/
  output : Q → Option (Expr A X)

/-- A move stores its letter (if any) and target state. -/
abbrev Move (Q A : Type*) := Option A × Q

/-- The unconsumed input and the ordered pairs of states already used by ε-moves
in the current block. -/
structure Config (Q A X : Type*) where
  /-- Current state. -/
  state : Q
  /-- Still-unread letters. -/
  unread : List A
  /-- The ε-edges used since the most recent consumed letter, not the states visited. -/
  seen : Finset (Q × Q)
  /-- Current register valuation. -/
  value : X → List A

namespace Machine

variable {Q A X : Type*} [DecidableEq Q] (M : Machine Q A X)

/-- Start with empty registers and no used ε-edges. -/
def init (w : List A) : Config Q A X := ⟨M.initial, w, ∅, fun _ => []⟩

/-- Enabled moves in decreasing priority; a repeated ε-edge in this block is not enabled. -/
def enabled (c : Config Q A X) : List (Move Q A) :=
  let eps (qs : List Q) := (qs.filter fun q => decide ((c.state, q) ∉ c.seen)).map
    fun q => (none, q)
  let read := match c.unread with
    | [] => []
    | a :: _ => (M.letter c.state a).map fun q => (some a, q)
  eps (M.high c.state) ++ read ++ eps (M.low c.state)

/-- Take an enabled move. Reading a letter clears the ε-edge history; taking an ε-move
leaves the input alone. Every right-hand side is evaluated at the old valuation. -/
def advance (c : Config Q A X) (e : Move Q A) : Config Q A X :=
  let v := fun x => evalExpr c.value (M.update c.state e.1 e.2 x)
  match e.1 with
  | none => ⟨e.2, c.unread, insert (c.state, e.2) c.seen, v⟩
  | some _ => ⟨e.2, c.unread.tail, ∅, v⟩

/-- A terminating output exists only after the entire input was read. -/
def finish (c : Config Q A X) : Option (List A) :=
  match c.unread with
  | [] => (M.output c.state).map (evalExpr c.value)
  | _ :: _ => none

/-- Legal runs that finish with output `y`, without comparison to other runs. -/
inductive AcceptsFrom : Config Q A X → List (Move Q A) → List A → Prop where
  | stop {c y} : M.finish c = some y → AcceptsFrom c [] y
  | step {c e es y} : e ∈ M.enabled c → AcceptsFrom (M.advance c e) es y →
      AcceptsFrom c (e :: es) y

/-- The ε-move is unused, or the move reads the actual next letter. -/
theorem enabled_front {c : Config Q A X} {e : Move Q A} (h : e ∈ M.enabled c) :
    match e.1 with
    | none => (c.state, e.2) ∉ c.seen
    | some a => ∃ tail, c.unread = a :: tail := by
  rcases e with ⟨a, q⟩
  unfold enabled at h
  simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq] at h
  cases a with
  | none =>
    rcases h with (⟨x, ⟨_, hx⟩, _, rx⟩ | hm) | ⟨x, ⟨_, hx⟩, _, rx⟩
    · simpa [rx] using hx
    · cases he : c.unread with
      | nil => simp [he] at hm
      | cons a as => simp [he] at hm
    · simpa [rx] using hx
  | some a =>
    rcases h with (⟨_, _, hh, _⟩ | hm) | ⟨_, _, hh, _⟩
    · cases hh
    · cases he : c.unread with
      | nil => simp [he] at hm
      | cons b bs =>
        simp only [he, List.mem_map, Prod.mk.injEq, Option.some.injEq] at hm
        obtain ⟨_, _, rfl, _⟩ := hm
        exact ⟨bs, rfl⟩
    · cases hh

/-- A measure including the remaining input and the supply of unused ordered ε-edges. -/
def budget [Fintype Q] (c : Config Q A X) : Nat :=
  c.unread.length * (Fintype.card (Q × Q) + 1) + (Fintype.card (Q × Q) - c.seen.card)

/-- Every transition strictly uses up this budget, including ε-moves on empty input. -/
theorem budget_advance_lt [Fintype Q] {c : Config Q A X} {e : Move Q A}
    (he : e ∈ M.enabled c) : budget (M.advance c e) < budget c := by
  have hf := M.enabled_front he
  have hb := Finset.card_le_univ c.seen
  cases ha : e.1 with
  | none =>
    simp only [ha] at hf
    simp only [budget, advance, ha, Finset.card_insert_of_notMem hf]
    have hi := Finset.card_le_univ (insert (c.state, e.2) c.seen)
    rw [Finset.card_insert_of_notMem hf] at hi
    omega
  | some a =>
    simp only [ha] at hf
    obtain ⟨tail, ht⟩ := hf
    simp only [budget, advance, ha, ht, List.tail_cons, List.length_cons, Finset.card_empty,
      Nat.sub_zero, Nat.succ_mul]
    omega

/-- The list of enabled moves has no repeated edge. The three priority blocks remain disjoint
when moves whose source and target agree carry different input labels. -/
theorem enabled_nodup (c : Config Q A X) : (M.enabled c).Nodup := by
  let fresh (q : Q) := decide ((c.state, q) ∉ c.seen)
  let eps (qs : List Q) : List (Move Q A) := (qs.filter fresh).map (fun q => (none, q))
  have hE (l : List Q) (h : l.Nodup) : (eps l).Nodup := by
    rw [show eps l = (l.filter fresh).map (fun q => (none, q)) from rfl]
    exact (h.filter fresh).map (fun _ _ h => congrArg Prod.snd h)
  have h := List.nodup_append.mp (M.epsilonNodup c.state)
  have disj : ∀ e ∈ eps (M.high c.state), ∀ f ∈ eps (M.low c.state), e ≠ f := by
    intro e he f hf eq
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    exact h.2.2 q (List.mem_filter.mp hq).1 p (List.mem_filter.mp hp).1 (congrArg Prod.snd eq)
  cases hw : c.unread with
  | nil =>
    simp only [enabled, hw, List.append_nil]
    exact List.nodup_append.mpr ⟨hE _ h.1, hE _ h.2.1, disj⟩
  | cons a _ =>
    let read : List (Move Q A) := (M.letter c.state a).map fun q => (some a, q)
    simp only [enabled, hw]
    change (eps (M.high c.state) ++ read ++ eps (M.low c.state)).Nodup
    have hR : read.Nodup := (M.letterNodup _ _).map (fun _ _ e => congrArg Prod.snd e)
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hE _ h.1, hR, ?_⟩, hE _ h.2.1, ?_⟩
    · intro e he f hf eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
      cases eq
    · intro e he f hf eq
      rcases List.mem_append.mp he with he | he
      · exact disj e he f hf eq
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
        cases eq

/-- The length of every valid accepting run is bounded, including its ε-tail. -/
theorem AcceptsFrom.length_le [Fintype Q] {c : Config Q A X} {es : List (Move Q A)}
    {y : List A} (h : M.AcceptsFrom c es y) : es.length ≤ budget c := by
  induction h with
  | stop _ => exact Nat.zero_le _
  | step he _ ih => exact Nat.succ_le_of_lt (ih.trans_lt (M.budget_advance_lt he))

/-- List a run that stops at this configuration if it has an output. -/
def stops (c : Config Q A X) : List (List (Move Q A) × List A) :=
  (M.finish c).toList.map (fun y => ([], y))

/-- Enumerate accepting runs with at most `fuel` transitions in priority order. Each enabled
choice contributes its accepting subtree before moving to the next choice. Stopping is listed
last, so a proper extension always precedes its accepting prefix. A failing branch contributes
no run. -/
def acceptingRuns : Nat → Config Q A X → List (List (Move Q A) × List A)
  | 0, c => M.stops c
  | fuel + 1, c => (M.enabled c).flatMap (fun e =>
      (acceptingRuns fuel (M.advance c e)).map (fun z => (e :: z.1, z.2))) ++ M.stops c

omit [DecidableEq Q] in
private theorem mem_stops {c : Config Q A X} {es : List (Move Q A)} {y : List A} :
    (es, y) ∈ M.stops c ↔ es = [] ∧ M.finish c = some y := by
  unfold stops
  cases M.finish c <;> simp [eq_comm]

/-- The enumeration includes exactly the valid accepting runs within its transition budget. -/
theorem mem_acceptingRuns_iff {fuel : Nat} {c : Config Q A X} {es : List (Move Q A)} {y : List A} :
    (es, y) ∈ M.acceptingRuns fuel c ↔ M.AcceptsFrom c es y ∧ es.length ≤ fuel := by
  induction fuel generalizing c es y with
  | zero =>
    constructor
    · intro h
      obtain ⟨rfl, hf⟩ := M.mem_stops.mp h
      exact ⟨.stop hf, Nat.le_refl _⟩
    · rintro ⟨hr, hlen⟩
      cases hr with
      | stop hf => exact M.mem_stops.mpr ⟨rfl, hf⟩
      | step _ _ => simp at hlen
  | succ fuel ih =>
    simp only [acceptingRuns, List.mem_append, List.mem_flatMap, List.mem_map]
    constructor
    · rintro (⟨e, he, ⟨p, hp, hh⟩⟩ | hs)
      · obtain ⟨hr, ht⟩ := ih.mp hp
        cases hh
        exact ⟨.step he hr, Nat.succ_le_succ ht⟩
      · obtain ⟨rfl, hf⟩ := M.mem_stops.mp hs
        exact ⟨.stop hf, Nat.zero_le _⟩
    · rintro ⟨hr, ht⟩
      cases hr with
      | stop hf => exact Or.inr (M.mem_stops.mpr ⟨rfl, hf⟩)
      | @step c e es y he hs =>
        exact Or.inl ⟨e, he, (es, y), ih.mpr ⟨hs, Nat.le_of_succ_le_succ ht⟩, rfl⟩

/-- A higher-priority run either continues when the other stops or takes an earlier move
at their first difference. The comparison is used on runs from the same configuration. -/
inductive Higher : Config Q A X → List (Move Q A) → List (Move Q A) → Prop where
  | extension {c e es} : Higher c (e :: es) []
  | choice {c e f es fs} : List.Sublist [e, f] (M.enabled c) → Higher c (e :: es) (f :: fs)
  | common {c e es fs} : Higher (M.advance c e) es fs → Higher c (e :: es) (e :: fs)

/-- A run cannot have higher priority than itself. -/
theorem not_higher_self (c : Config Q A X) (es : List (Move Q A)) : ¬ M.Higher c es es := by
  induction es generalizing c with
  | nil => intro h; cases h
  | cons e es ih =>
    intro h
    cases h with
    | choice h =>
      have hn := h.nodup (M.enabled_nodup c)
      exact (List.nodup_cons.mp hn).1 List.mem_cons_self
    | common h => exact ih _ h

omit [DecidableEq Q] in
private theorem moves_in_list_order (l : List (Move Q A)) :
    l.Pairwise (fun e f => List.Sublist [e, f] l) := by
  induction l with
  | nil => exact .nil
  | cons e l ih =>
    refine List.pairwise_cons.mpr ⟨fun f hf => ?_, ih.imp (fun h => .cons _ h)⟩
    exact .cons_cons _ (List.singleton_sublist.mpr hf)

private theorem stops_pairwise (c : Config Q A X) :
    (M.stops c).Pairwise (fun u v => M.Higher c u.1 v.1) := by
  unfold stops
  cases M.finish c <;> simp

/-- Every earlier entry of the enumeration has higher priority than every later one. -/
theorem acceptingRuns_pairwise (fuel : Nat) (c : Config Q A X) :
    (M.acceptingRuns fuel c).Pairwise (fun u v => M.Higher c u.1 v.1) := by
  induction fuel generalizing c with
  | zero => exact M.stops_pairwise c
  | succ fuel ih =>
    rw [acceptingRuns, List.pairwise_append, List.pairwise_flatMap]
    refine ⟨⟨?_, ?_⟩, M.stops_pairwise c, ?_⟩
    · intro e _
      rw [List.pairwise_map]
      exact (ih (M.advance c e)).imp (fun h => .common h)
    · apply (moves_in_list_order (M.enabled c)).imp
      intro e f h u hu v hv
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      exact .choice h
    · intro u hu v hv
      obtain ⟨_, _, hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      have hv' := (M.mem_stops (es := v.1) (y := v.2)).mp hv
      rw [hv'.1]
      exact .extension

/-- All accepting runs, in decreasing priority, for a word; no arbitrary fuel cutoff. -/
def runs [Fintype Q] (w : List A) : List (List (Move Q A) × List A) :=
  M.acceptingRuns (budget (M.init w)) (M.init w)

/-- Completeness and soundness of the priority-ordered enumeration. -/
theorem mem_runs_iff [Fintype Q] {w : List A} {es : List (Move Q A)} {y : List A} :
    (es, y) ∈ M.runs w ↔ M.AcceptsFrom (M.init w) es y := by
  exact M.mem_acceptingRuns_iff.trans ⟨And.left, fun h => ⟨h, h.length_le⟩⟩

/-- Output of the highest-priority accepting run, or `none` if there is no accepting run. -/
def eval [Fintype Q] (w : List A) : Option (List A) := (M.runs w).head?.map Prod.snd

/-- The realized transduction uses the selected run, not the outputs of all accepting runs. -/
instance [Fintype Q] : Transducer (Machine Q A X) A A where
  Translates M w y := M.eval w = some y

/-- No output is defined exactly when there is no legal accepting run. -/
theorem eval_eq_none_iff [Fintype Q] (w : List A) :
    M.eval w = none ↔ ¬ ∃ es y, M.AcceptsFrom (M.init w) es y := by
  cases hw : M.runs w with
  | nil =>
    simp only [eval, hw, List.head?_nil, Option.map_none, true_iff]
    rintro ⟨es, y, h⟩
    have hp := M.mem_runs_iff.mpr h
    rw [hw] at hp
    exact List.not_mem_nil hp
  | cons run rest =>
    simp only [eval, hw, List.head?_cons, Option.map_some, reduceCtorEq, false_iff, not_not]
    exact ⟨run.1, run.2, M.mem_runs_iff.mp (by rw [hw]; exact List.mem_cons_self)⟩

end Machine

open scoped BigOperators

/-- Across all right-hand sides of a transition, an old register may occur at most once.
Literal letters are not counted. -/
def Machine.Copyless {Q A X : Type*} [Fintype X] [DecidableEq X] [DecidableEq A]
    (M : Machine Q A X) : Prop :=
  ∀ (q : Q) (a : Option A) (p : Q),
    (match a with
    | none => p ∈ M.high q ++ M.low q
    | some x => p ∈ M.letter q x) →
    ∀ x : X, (∑ z : X, (M.update q a p z).count (Sum.inl x)) ≤ 1

end Cslib.Automata.PSST
