/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IteratedWeakDominanceDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Card

/-!
# SAT reduces to iterated weak dominance

The constructed two-player games use only the integer utilities zero, one and two.
The distinguished strategy is the first row.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IteratedWeakDominance

open Cslib.Complexity.DenseSAT BitstringEncoding ComplexityTheory

private abbrev Bits := List Bool

private inductive Row where
  | goal
  | anchor
  | mark (j : ℕ)
  | lit (k : ℕ) (b : Bool)
  deriving DecidableEq

private inductive Col where
  | base
  | gate (j : ℕ)
  | test (j k : ℕ)
  deriving DecidableEq

private def count (w : Bits) := (decodeCNF w).length

private def rows (w : Bits) : List Row :=
  .goal :: .anchor :: ((List.range (count w)).map Row.mark ++
    (List.range w.length).flatMap fun k => [.lit k false, .lit k true])

private def cols (w : Bits) : List Col :=
  .base :: (List.range (count w)).flatMap fun j =>
    .gate j :: (List.range w.length).map (Col.test j)

private def slot (w : Bits) (j k : ℕ) : Option Bool :=
  ((decodeCNF w).getD j []).getD k none

private def rowPay : Row → Col → ℕ
  | .goal, .gate _ => 2
  | .goal, _ | .lit .., _ => 0
  | _, _ => 1

private def colPay (w : Bits) : Row → Col → ℕ
  | .anchor, .base => 1
  | .mark i, .gate j | .mark i, .test j _ => if i = j then 1 else 0
  | .lit v b, .test j k =>
    if v = k then
      match slot w j k with
      | some a => if b = a then 2 else 0
      | none => 1
    else 1
  | .lit .., _ => 1
  | _, _ => 0

private def cell (w : Bits) (r : Row) (c : Col) := ((rowPay r c, 0), (colPay w r c, 0))

private abbrev game (w : Bits) : IteratedWeakDominanceInstance :=
  ((rows w).length, (cols w).length, (rows w).map fun r => (cols w).map (cell w r), false, 0)

private theorem valid (w : Bits) : WellFormed (game w) := by
  refine ⟨Nat.succ_pos _, Nat.succ_pos _, List.length_map _, ?_, Nat.succ_pos _⟩
  intro l hl
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hl
  exact List.length_map _

private abbrev R (w : Bits) := Fin (rows w).length
private abbrev C (w : Bits) := Fin (cols w).length
private abbrev State (w : Bits) := Finset (R w) × Finset (C w)

private def row {w : Bits} (r : R w) := (rows w).get r
private def col {w : Bits} (c : C w) := (cols w).get c

private def goal (w : Bits) : R w := ⟨0, Nat.succ_pos _⟩
private def anchor (w : Bits) : R w := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
private def base (w : Bits) : C w := ⟨0, Nat.succ_pos _⟩

variable {w : Bits}

private theorem marker {j : ℕ} (hj : j < count w) : ∃ r : R w, row r = .mark j := by
  apply List.mem_iff_get.mp
  simp [rows, hj]

private theorem literal {k : ℕ} (hk : k < w.length) (b : Bool) :
    ∃ r : R w, row r = .lit k b := by
  apply List.mem_iff_get.mp
  cases b <;> simp [rows, hk]

private theorem gate {j : ℕ} (hj : j < count w) : ∃ c : C w, col c = .gate j := by
  apply List.mem_iff_get.mp
  simp [cols, hj]

private theorem testCol {j k : ℕ} (hj : j < count w) (hk : k < w.length) :
    ∃ c : C w, col c = .test j k := by
  apply List.mem_iff_get.mp
  simp [cols, hj, hk]

private theorem gateBound {j : ℕ} {c : C w} (hc : col c = .gate j) : j < count w := by
  have hm : col c ∈ cols w := List.get_mem _ _
  simpa [hc, cols] using hm

private theorem slot_some {j k : ℕ} (hj : j < count w) (b : Bool) :
    slot w j k = some b ↔ (decodeCNF w)[j][k]? = some (some b) := by
  rw [slot, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem?_getD]
  cases (decodeCNF w)[j][k]? <;> simp

private theorem entry_game (r : R w) (c : C w) :
    entry (game w) r c = cell w (row r) (col c) := by
  change (((rows w).map fun a => (cols w).map (cell w a)).getD r.val []).getD c.val _ = _
  simp [List.getD_eq_getElem?_getD, row, col]

private theorem row_dom (A : Finset (R w)) (B : Finset (C w)) (r : R w) :
    RowWeaklyDominated (game w) A B r ↔
      ∃ s ∈ A, (∀ c ∈ B, rowPay (row r) (col c) ≤ rowPay (row s) (col c)) ∧
        ∃ c ∈ B, rowPay (row r) (col c) < rowPay (row s) (col c) := by
  simp only [RowWeaklyDominated, rowUtility, entry_game, cell, Nat.cast_zero, sub_zero,
    Nat.cast_le, Nat.cast_lt]

private theorem col_dom (A : Finset (R w)) (B : Finset (C w)) (c : C w) :
    ColWeaklyDominated (game w) A B c ↔
      ∃ d ∈ B, (∀ r ∈ A, colPay w (row r) (col c) ≤ colPay w (row r) (col d)) ∧
        ∃ r ∈ A, colPay w (row r) (col c) < colPay w (row r) (col d) := by
  simp only [ColWeaklyDominated, colUtility, entry_game, cell, Nat.cast_zero, sub_zero,
    Nat.cast_le, Nat.cast_lt]

-- Delete a finite family one strategy at a time, keeping a prescribed subset.
private theorem prune {α β : Type} [DecidableEq α] (f : Finset α → β) (rel : β → β → Prop)
    (U V : Finset α) (h : V ⊆ U)
    (step : ∀ A, V ⊆ A → ∀ x ∈ A, x ∉ V → rel (f A) (f (A.erase x))) :
    Relation.ReflTransGen rel (f U) (f V) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases he : U ⊆ V
    · rw [Finset.Subset.antisymm he h]
    obtain ⟨x, hx, hn⟩ := Finset.not_subset.mp he
    exact .head (step U h x hx hn)
      (ih _ (Finset.erase_ssubset hx) (Finset.subset_erase.mpr ⟨h, hn⟩))

private def keep (a : Bits) : Row → Bool
  | .lit k b => a.getD k false == b
  | _ => true

private def other : Col → Bool
  | .gate _ => false
  | _ => true

private theorem dominates_gate {j k : ℕ} {b : Bool} (hs : slot w j k = some b)
    {a : Bits} (ha : a.getD k false = b) (r : Row) (hr : keep a r) :
    colPay w r (.gate j) ≤ colPay w r (.test j k) := by
  cases r with
  | lit v t =>
    by_cases he : v = k
    · subst v
      simp only [keep, ha, beq_iff_eq] at hr
      simp [colPay, hs, hr]
    · simp [colPay, he]
  | _ => simp [colPay]

private theorem forward {w a : Bits} (h : cnfSat (decodeCNF w) a) :
    IteratedWeakDominanceFeasible (game w) := by
  let A : Finset (R w) := Finset.univ.filter fun r => keep a (row r)
  let B : Finset (C w) := Finset.univ.filter fun c => other (col c)
  have ha : anchor w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hg : goal w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hb : base w ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hr : Relation.ReflTransGen (EliminationStep (game w)) (Finset.univ, Finset.univ)
      (A, Finset.univ) := by
    refine prune (fun X => (X, Finset.univ)) _ _ _ (Finset.subset_univ _) ?_
    intro X hx r hr hn
    refine .inl ⟨r, hr, (row_dom ..).mpr ⟨anchor w, hx ha, ?_⟩, rfl⟩
    have hz : ∀ c, rowPay (row r) c = 0 := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hn
      cases e : row r <;> simp [e, keep, rowPay] at hn ⊢
    change (∀ c ∈ _, rowPay (row r) (col c) ≤ rowPay .anchor (col c)) ∧
      ∃ c ∈ _, rowPay (row r) (col c) < rowPay .anchor (col c)
    exact ⟨fun c _ => by rw [hz]; exact Nat.zero_le _, base w, Finset.mem_univ _,
      by rw [hz]; exact Nat.zero_lt_one⟩
  have hc : Relation.ReflTransGen (EliminationStep (game w)) (A, Finset.univ) (A, B) := by
    refine prune (fun Y => (A, Y)) _ _ _ (Finset.subset_univ _) ?_
    intro Y hy c hc hn
    have he : ∃ j, col c = .gate j := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hn
      cases e : col c <;> simp [e, other] at hn ⊢
    obtain ⟨j, hj⟩ := he
    have hj' := gateBound hj
    have hm := List.getElem_mem (l := decodeCNF w) hj'
    obtain ⟨k, b, hk, hk'⟩ := h _ hm
    have hs := (slot_some hj' b).mpr hk
    have hkw : k < w.length := by
      have hl := length_le_of_mem_decodeAux w [] _ hm
      exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).choose (by simpa using hl)
    obtain ⟨d, hd⟩ := testCol hj' hkw
    obtain ⟨r, her⟩ := literal hkw b
    have hav : a.getD k false = b := by simp [List.getD_eq_getElem?_getD, hk']
    refine .inr ⟨c, hc, (col_dom ..).mpr ⟨d, hy ?_, ?_, r, ?_, ?_⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hd]; rfl⟩
    · intro s hs'
      rw [hj, hd]
      exact dominates_gate hs hav _ (Finset.mem_filter.mp hs').2
    · simp [A, her, keep, hk']
    · simp [her, hj, hd, colPay, hs]
  refine ⟨(A.erase (goal w), B), (hr.trans hc).tail (.inl ⟨goal w, hg,
    (row_dom ..).mpr ⟨anchor w, ha, ?_, base w, hb, Nat.zero_lt_one⟩, rfl⟩), ?_⟩
  · intro c hc
    have ho := (Finset.mem_filter.mp hc).2
    change rowPay .goal (col c) ≤ rowPay .anchor (col c)
    cases e : col c <;> simp [e, other, rowPay] at ho ⊢
  · change ∀ r ∈ A.erase (goal w), r.val ≠ 0
    exact fun r hr he => (Finset.mem_erase.mp hr).1 (Fin.ext he)

-- Prior choices survive in the record even if their strict witnesses are erased later.
private structure Record (S : State w) (p : ℕ → Bool → Prop) : Prop where
  safe : ∀ r, rowPay (row r) .base = 1 → r ∈ S.1
  fixed : base w ∈ S.2
  blocked : ∀ c ∈ S.2, ∀ j, col c = .gate j → goal w ∈ S.1
  consistent : ∀ k b, p k b → ¬p k (!b)
  absent : ∀ k b, p k b → ∀ r ∈ S.1, row r ≠ .lit k (!b)
  covered : ∀ c : C w, c ∉ S.2 → ∀ j, col c = .gate j →
    ∃ k b, slot w j k = some b ∧ p k b

variable {S : State w} {p : ℕ → Bool → Prop}

private theorem recordRow (h : Record S p) {r : R w}
    (hd : RowWeaklyDominated (game w) S.1 S.2 r) : Record (S.1.erase r, S.2) p := by
  obtain ⟨s, _, hw, c, _, hs⟩ := (row_dom ..).mp hd
  have hb := hw _ h.fixed
  change rowPay (row r) .base ≤ rowPay (row s) .base at hb
  refine ⟨?_, h.fixed, ?_, h.consistent, ?_, h.covered⟩
  · intro t ht
    refine Finset.mem_erase.mpr ⟨?_, h.safe t ht⟩
    rintro rfl
    cases et : row t <;> cases es : row s <;> simp [et, es, rowPay] at ht hb hs
  · intro d hd j hj
    refine Finset.mem_erase.mpr ⟨?_, h.blocked d hd j hj⟩
    intro he
    subst r
    have hx := hw d hd
    rw [hj] at hx
    change rowPay .goal (.gate j) ≤ rowPay (row s) (.gate j) at hx
    change rowPay .goal (col c) < rowPay (row s) (col c) at hs
    cases es : row s <;> simp [es, rowPay] at hx hs
  · exact fun k b hp t ht => h.absent k b hp t (Finset.mem_erase.mp ht).2

private theorem strict_lit {j k : ℕ} {r : Row}
    (hs : colPay w r (.gate j) < colPay w r (.test j k)) :
    ∃ b, slot w j k = some b ∧ r = .lit k b := by
  cases r with
  | lit v t =>
    by_cases he : v = k
    · subst v
      cases ha : slot w j k with
      | none => simp [colPay, ha] at hs
      | some b =>
        refine ⟨b, rfl, ?_⟩
        by_cases ht : t = b
        · rw [ht]
        · simp [colPay, ha, ht] at hs
    · simp [colPay, he] at hs
  | _ => simp [colPay] at hs

private theorem gateChoice (h : Record S p) {c : C w} {j : ℕ} (hj : col c = .gate j)
    (hd : ColWeaklyDominated (game w) S.1 S.2 c) :
    ∃ k b, slot w j k = some b ∧ ¬p k (!b) ∧ ∀ r ∈ S.1, row r ≠ .lit k (!b) := by
  obtain ⟨d, _, hw, r, hr, hs⟩ := (col_dom ..).mp hd
  obtain ⟨m, hm⟩ := marker (gateBound hj)
  have hh := hw m (h.safe m (by rw [hm]; rfl))
  rw [hm, hj] at hh
  rw [hj] at hs
  have htest : ∃ k, col d = .test j k := by
    cases he : col d with
    | base => simp [he, colPay] at hh
    | gate i =>
      by_cases e : j = i
      · simp [he, e] at hs
      · simp [he, colPay, e] at hh
    | test i k =>
      by_cases e : j = i
      · exact ⟨k, by rw [e]⟩
      · simp [he, colPay, e] at hh
  obtain ⟨k, hk⟩ := htest
  rw [hk] at hs
  obtain ⟨b, hb, he⟩ := strict_lit hs
  refine ⟨k, b, hb, ?_, ?_⟩
  · intro hp
    exact h.absent k (!b) hp r hr (by simpa using he)
  · intro t ht he'
    have hw' := hw t ht
    simp [hj, hk, he', colPay, hb] at hw'

private theorem recordCol (h : Record S p) {c : C w}
    (hd : ColWeaklyDominated (game w) S.1 S.2 c) : ∃ q, Record (S.1, S.2.erase c) q := by
  have hn : base w ≠ c := by
    rintro rfl
    obtain ⟨d, _, hw, r, _, hs⟩ := (col_dom ..).mp hd
    have ha := hw (anchor w) (h.safe _ rfl)
    change colPay w .anchor .base ≤ colPay w .anchor (col d) at ha
    change colPay w (row r) .base < colPay w (row r) (col d) at hs
    cases he : col d <;> simp [he, colPay] at ha hs
  have hf := Finset.mem_erase.mpr ⟨hn, h.fixed⟩
  have hbl : ∀ d ∈ S.2.erase c, ∀ j, col d = .gate j → goal w ∈ S.1 :=
    fun d hd => h.blocked d (Finset.mem_erase.mp hd).2
  by_cases hg : ∃ j, col c = .gate j
  · obtain ⟨j, hj⟩ := hg
    obtain ⟨k, b, hb, hp, ha⟩ := gateChoice h hj hd
    refine ⟨fun v t => p v t ∨ v = k ∧ t = b, h.safe, hf, hbl, ?_, ?_, ?_⟩
    · intro v t ht hu
      rcases ht with ht | ⟨rfl, rfl⟩
      · rcases hu with hu | ⟨rfl, rfl⟩
        · exact h.consistent v t ht hu
        · exact hp (by simpa using ht)
      · exact hu.elim hp (fun hx => (Bool.not_ne_self _ hx.2))
    · intro v t ht
      rcases ht with ht | ⟨rfl, rfl⟩
      · exact h.absent v t ht
      · exact ha
    · intro d hd i hi
      by_cases he : d = c
      · subst d
        have : i = j := Col.gate.inj (hi.symm.trans hj)
        exact ⟨k, b, this.symm ▸ hb, Or.inr ⟨rfl, rfl⟩⟩
      obtain ⟨v, t, hv, ht⟩ := h.covered d (fun hm => hd (Finset.mem_erase.mpr ⟨he, hm⟩)) i hi
      exact ⟨v, t, hv, Or.inl ht⟩
  · refine ⟨p, h.safe, hf, hbl, h.consistent, h.absent, ?_⟩
    intro d hd i hi
    have he : d ≠ c := fun e => hg ⟨i, e ▸ hi⟩
    exact h.covered d (fun hm => hd (Finset.mem_erase.mpr ⟨he, hm⟩)) i hi

private theorem recorded (hr : Relation.ReflTransGen (EliminationStep (game w))
    (Finset.univ, Finset.univ) S) : ∃ p, Record S p := by
  induction hr with
  | refl =>
    refine ⟨fun _ _ => False, fun _ _ => Finset.mem_univ _, Finset.mem_univ _,
      fun _ _ _ _ => Finset.mem_univ _, by simp, by simp, ?_⟩
    simp
  | tail _ hs ih =>
    obtain ⟨p, hp⟩ := ih
    rcases hs with ⟨r, _, hd, rfl⟩ | ⟨c, _, hd, rfl⟩
    · exact ⟨p, recordRow hp hd⟩
    · exact recordCol hp hd

private theorem backward {w : Bits} (h : IteratedWeakDominanceFeasible (game w)) :
    SAT w := by
  classical
  obtain ⟨S, hr, he⟩ := h
  change ∀ r ∈ S.1, r.val ≠ 0 at he
  obtain ⟨p, hp⟩ := recorded hr
  refine ⟨(List.range w.length).map (fun k => decide (p k true)), ?_⟩
  intro l hl
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hl
  obtain ⟨c, hc⟩ := gate (w := w) j.isLt
  have hn : c ∉ S.2 := fun h => he _ (hp.blocked c h _ hc) rfl
  obtain ⟨k, b, hs, hb⟩ := hp.covered c hn _ hc
  have hk := (slot_some (w := w) j.isLt b).mp hs
  refine ⟨k, b, hk, ?_⟩
  have hkw : k < w.length := by
    have hm := length_le_of_mem_decodeAux w [] _ (List.get_mem (decodeCNF w) j)
    exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).choose (by simpa using hm)
  have hv : decide (p k true) = b := by
    cases b
    · exact decide_eq_false (hp.consistent _ _ hb)
    · exact decide_eq_true hb
  simp [hkw, hv]

section Polynomial

open Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyDecode)

-- One bit per slot, set exactly on literals of the indicated sign. Terminate the
-- last frame even if it is incomplete; this extra frame is not a clause.
private def flags (b : Bool) (l : Clause) : Bits := l.map fun t => t == some b

private def flagStep (b : Bool) : Option Bool → Bool → Option Bool × Bits
  | none, x => (some x, [])
  | some false, false => (none, [false])
  | some false, true => (none, [true, false])
  | some true, y => (none, [true, (!y) == b])

private def flagTable (b : Bool) := scan (flagStep b) (fun _ => [false]) none

private def frames (l : List Bits) : Bits := (l.map delimit).flatten

private theorem flagTable_spec (b : Bool) (s : Bits) (l : Clause) :
    ∃ z, (flags b l.reverse).flatMap (fun t => [true, t]) ++ flagTable b s =
      frames (((decodeAux s l).map (flags b)) ++ [z]) := by
  induction s, l using decodeAux.induct with
  | case1 s l ih =>
    obtain ⟨z, hz⟩ := ih
    have ht : flagTable b s = frames ((decodeAux s []).map (flags b) ++ [z]) := by
      simpa [flags] using hz
    refine ⟨z, ?_⟩
    change _ ++ (false :: flagTable b s) = _
    rw [decodeAux, ht]
    simp [frames, Converter.delimit_eq]
  | case2 s l ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z, ?_⟩
    change _ ++ (true :: false :: flagTable b s) = _
    rw [decodeAux, ← hz]
    simp [flags]
  | case3 y s l ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z, ?_⟩
    change _ ++ (true :: ((!y) == b) :: flagTable b s) = _
    rw [decodeAux, ← hz]
    simp [flags]
  | case4 s l h₁ h₂ h₃ =>
    refine ⟨flags b l.reverse, ?_⟩
    rw [decodeAux.eq_4 s l h₁ h₂ h₃]
    have ht : flagTable b s = [false] := by
      rcases s with _ | ⟨x, _ | ⟨y, s⟩⟩
      · rfl
      · rfl
      · cases x <;> cases y <;> simp_all
    simp [ht, frames, Converter.delimit_eq]

private theorem flags_complete (b : Bool) (w : Bits) :
    ∃ z, flagTable b w = frames ((decodeCNF w).map (flags b) ++ [z]) := by
  simpa [flags, decodeCNF] using flagTable_spec b w []

private def hit (w : Bits) (j k : ℕ) (b : Bool) : Bool :=
  (frameAt (encodeNat k) (bitEncode (frameAt (encodeNat j) (flagTable b w)))).headD false

private theorem at_frames (l : List Bits) (n : ℕ) :
    frameAt (encodeNat n) (frames l) = l.getD n [] := by
  simp [frames, frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]

private theorem hit_spec {j : ℕ} (hj : j < count w) (k : ℕ) (b : Bool) :
    hit w j k b = (slot w j k == some b) := by
  obtain ⟨z, hz⟩ := flags_complete b w
  have hj' : j < (decodeCNF w).length := hj
  have hat : frameAt (encodeNat j) (flagTable b w) = flags b (decodeCNF w)[j] := by
    rw [hz, at_frames, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [hj']), List.getElem?_map,
      List.getElem?_eq_getElem hj']
    rfl
  rw [hit, hat, slot, List.getD_eq_getElem _ _ hj']
  change (frameAt (encodeNat k) (frames ((flags b (decodeCNF w)[j]).map bitEncode))).headD _ = _
  rw [at_frames]
  simp only [flags, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (decodeCNF w)[j][k]? <;> rfl

private theorem polyCount : IsPolyTime fun w => (frameMarks (flagTable false w)).tail :=
  ((polyScan _ _ _).comp (polyScan _ _ _)).comp polyTail

private theorem count_eq (w : Bits) : (frameMarks (flagTable false w)).tail.length = count w := by
  obtain ⟨z, hz⟩ := flags_complete false w
  rw [hz, frames, frameMarks_frames]
  simp [count]

private theorem polyHit {x j k : Bits → Bits} (hx : IsPolyTime x) (hj : IsPolyTime j)
    (hk : IsPolyTime k) (b : Bool) :
    IsPolyTime fun s => hit (x s) (j s).length (k s).length b := by
  have ht : IsPolyTime (flagTable b) := polyScan _ _ _
  exact polyHead (polyFrameAt (hk.comp polyLength)
    ((polyFrameAt (hj.comp polyLength) (hx.comp ht)).comp polyEncode))

-- The context of a tabulation keeps the input, and each index is a unary prefix.
private theorem tab {n : Bits → Bits} (hn : IsPolyTime n) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => (List.range (n s).length).flatMap (f s) := by
  have hi : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  simpa only [List.length_replicate] using
    polyTabulate hn hi (f := fun i s => f s i.length) hf

private theorem tabClauses {x : Bits → Bits} (hx : IsPolyTime x) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => (List.range (count (x s))).flatMap (f s) := by
  simpa only [Function.comp_def, count_eq] using tab (hx.comp polyCount) hf

private theorem polyRows {f : Bits → Row → Bits}
    (hg : IsPolyTime fun s => f s .goal) (ha : IsPolyTime fun s => f s .anchor)
    (hm : IsPolyTime fun s => f (afterFrame s) (.mark (firstFrame s).length))
    (hl : ∀ b, IsPolyTime fun s => f (afterFrame s) (.lit (firstFrame s).length b)) :
    IsPolyTime fun s => (rows s).flatMap (f s) := by
  have hi : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  simp only [rows, List.flatMap_cons, List.flatMap_append, List.flatMap_map, List.flatMap_assoc,
    List.flatMap_nil, List.append_nil]
  exact polyAppend hg (polyAppend ha (polyAppend
    (tabClauses hi (f := fun s j => f s (.mark j)) hm)
    (tab hi (f := fun s k => f s (.lit k false) ++ f s (.lit k true))
      (polyAppend (hl false) (hl true)))))

private theorem polyCols {x : Bits → Bits} (hx : IsPolyTime x) {f : Bits → Col → Bits}
    (hb : IsPolyTime fun s => f s .base)
    (hg : IsPolyTime fun s => f (afterFrame s) (.gate (firstFrame s).length))
    (ht : IsPolyTime fun s => f (afterFrame (afterFrame s))
      (.test (firstFrame (afterFrame s)).length (firstFrame s).length)) :
    IsPolyTime fun s => (cols (x s)).flatMap (f s) := by
  simp only [cols, List.flatMap_cons, List.flatMap_assoc, List.flatMap_map]
  refine polyAppend hb (tabClauses hx (f := fun s j => f s (.gate j) ++
    (List.range (x s).length).flatMap (fun k => f s (.test j k))) ?_)
  exact polyAppend hg (tab (polyAfterFrame.comp hx)
    (f := fun s k => f (afterFrame s) (.test (firstFrame s).length k)) ht)

private def payoffBits (p q : ℕ) : Bits :=
  delimit (bitEncode (((p, 0), (q, 0)) : (ℕ × ℕ) × (ℕ × ℕ)))

private def emit (w : Bits) : Row → Col → Bits
  | .lit v b, .test j k =>
    if v = k then
      if hit w j k b then payoffBits 0 2
      else if hit w j k (!b) then payoffBits 0 0 else payoffBits 0 1
    else payoffBits 0 1
  | r, c => payoffBits (rowPay r c) (colPay w r c)

private theorem emit_eq (w : Bits) (r : Row) (c : Col) (hc : c ∈ cols w) :
    emit w r c = delimit (bitEncode (cell w r c)) := by
  cases r <;> cases c <;> try rfl
  rename_i v b j k
  have hj : j < count w := by
    have h : j < count w ∧ k < w.length := by simpa [cols] using hc
    exact h.1
  by_cases e : v = k
  · cases b <;> cases h : slot w j k with
    | none => simp [emit, hit_spec hj, h, cell, rowPay, colPay, e, payoffBits]
    | some a => cases a <;> simp [emit, hit_spec hj, h, cell, rowPay, colPay, e, payoffBits]
  · simp [emit, cell, rowPay, colPay, e, payoffBits]

private theorem polyChoose {i j : Bits → Bits} (hi : IsPolyTime i) (hj : IsPolyTime j)
    {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => if (i s).length = (j s).length then f s else g s := by
  simpa only [Function.comp_def, decode_encodeNat, decide_eq_true_eq] using
    polyIte (polyNatEq (hi.comp polyLength) (hj.comp polyLength)) hf hg

private def emitRow (s : Bits) (r : Row) := delimit ((cols s).flatMap (emit s r))

private theorem polyTable : IsPolyTime fun s => (rows s).flatMap (emitRow s) := by
  have hi : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have h₂ := polyAfterFrame.comp polyAfterFrame
  have h₃ := h₂.comp polyAfterFrame
  have hj := polyAfterFrame.comp polyFirstFrame
  have hv := h₂.comp polyFirstFrame
  apply polyRows
  · exact (polyCols hi (f := fun s => emit s .goal) (polyConst (payoffBits 0 0))
      (polyConst (payoffBits 2 0)) (polyConst (payoffBits 0 0))).comp polyDelimit
  · exact (polyCols hi (f := fun s => emit s .anchor) (polyConst (payoffBits 1 1))
      (polyConst (payoffBits 1 0)) (polyConst (payoffBits 1 0))).comp polyDelimit
  · refine (polyCols polyAfterFrame
      (f := fun s => emit (afterFrame s) (.mark (firstFrame s).length))
      (polyConst (payoffBits 1 0)) ?_ ?_).comp polyDelimit
    · have h := polyChoose hj polyFirstFrame (polyConst (payoffBits 1 1))
        (polyConst (payoffBits 1 0))
      convert h using 2 with s
      simp only [Function.comp_apply, emit, rowPay, colPay]
      split <;> rfl
    · have h := polyChoose hv hj (polyConst (payoffBits 1 1)) (polyConst (payoffBits 1 0))
      convert h using 2 with s
      simp only [Function.comp_apply, emit, rowPay, colPay]
      split <;> rfl
  · intro b
    refine (polyCols polyAfterFrame
      (f := fun s => emit (afterFrame s) (.lit (firstFrame s).length b))
      (polyConst (payoffBits 0 1)) (polyConst (payoffBits 0 1)) ?_).comp polyDelimit
    exact polyChoose hv polyFirstFrame (polyIte (polyHit h₃ hj polyFirstFrame b)
      (polyConst (payoffBits 0 2)) (polyIte (polyHit h₃ hj polyFirstFrame (!b))
        (polyConst (payoffBits 0 0)) (polyConst (payoffBits 0 1)))) (polyConst (payoffBits 0 1))

private theorem table_eq (w : Bits) : (rows w).flatMap (emitRow w) = bitEncode (game w).2.2.1 := by
  rw [Converter.bitEncode_eq_flatMap]
  change _ = ((rows w).map fun r => (cols w).map (cell w r)).flatMap _
  rw [List.flatMap_map]
  refine List.flatMap_congr fun r _ => ?_
  rw [emitRow, Converter.bitEncode_eq_flatMap, List.flatMap_map]
  exact congrArg delimit (List.flatMap_congr (emit_eq w r))

private theorem polyDimension {α : Type} {l : Bits → List α}
    (h : IsPolyTime fun s => (l s).flatMap (fun _ => [false])) :
    IsPolyTime fun s => encodeNat (l s).length := by
  have he (xs : List α) : (xs.flatMap fun _ => [false]).length = xs.length := by
    induction xs <;> simp_all
  simpa only [Function.comp_def, he] using h.comp polyLength

private theorem polyGame : IsPolyTime fun w => bitEncode (game w) := by
  have hi : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have ht : IsPolyTime fun w => bitEncode (game w).2.2.1 := by
    simpa only [table_eq] using polyTable
  have hr := polyDimension (l := rows) (polyRows (f := fun _ _ => [false]) (polyConst _)
    (polyConst _) (polyConst _) (fun _ => polyConst _))
  have hc := polyDimension (l := cols) (polyCols hi (f := fun _ _ => [false]) (polyConst _)
    (polyConst _) (polyConst _))
  exact polyPack hr (polyPack hc (polyPack ht (polyConst (bitEncode (false, (0 : ℕ))))))

end Polynomial

/-- **SAT reduces to IWD-STRATEGY-ELIMINATION (two players, dominance by pure strategies).** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Conitzer and Sandholm (2005), Theorem 1. -/
public theorem satDec_polyManyOneRed_iteratedWeakDominance :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec iteratedWeakDominanceDec := by
  apply (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
  refine ⟨_, polyGame, fun w => ?_⟩
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, iteratedWeakDominanceDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => ⟨valid w, forward h⟩, fun ⟨_, h⟩ => backward h⟩

end MetaMathlibExt.Complexity.NPComplete.IteratedWeakDominance
