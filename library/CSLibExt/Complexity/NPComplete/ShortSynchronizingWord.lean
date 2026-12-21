/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SAT reduces to SHORT SYNCHRONIZING WORD

Source:
D. Eppstein, "Reset sequences for monotonic automata", SIAM Journal on Computing 19(3) (1990),
500-510, doi:10.1137/0219033, Theorem 8 (given an automaton and an integer `m`, deciding
whether the automaton has a reset sequence of length at most `m` is NP-complete).
-/
module

import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Cslib.Foundations.Semantics.FLTS.Basic
public import Mathlib.Data.Fintype.Card
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord

/-!
# SAT reduces to SHORT SYNCHRONIZING WORD

INSTANCE: a deterministic finite automaton `(S, Σ, δ)` and an integer `m`.
QUESTION: does the automaton have a reset sequence of length at most `m`, that is, a word `τ`
with `|τ| ≤ m` and `|δ(τ, S)| = 1`, so that `τ` leaves the automaton in one particular state no
matter which state it started at?

The states are `Fin n` and the letters are `Fin k`. The automaton is given by its transition
table: row `q` lists `δ(q, a)` for `a = 0, …, k - 1`. Start and accepting states play no role in
the question, so the instance has none, and the automaton is a CSLib functional labelled
transition system `Cslib.FLTS (Fin n) (Fin k)` (a deterministic transition function). Its
extended transition function `Cslib.FLTS.mtr` reads a word from left to right, as the source's
`δ(τ, s)` does (`δ(τ₁τ₂, s) = δ(τ₂, δ(τ₁, s))`). The bound `m` uses the canonical binary
encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The reduction uses three-coloring. A letter assigns a color to one vertex. A state for each
vertex forces us to assign it a color, and the length bound leaves no room for repeats. For
each edge and color another state requires a different color at one endpoint. A satisfied
requirement goes to state zero, which is absorbing; otherwise its state stays put.
-/

/-- An instance: the number of states `n` (states `Fin n`), the alphabet size `k` (letters
`Fin k`), a transition table as a list of lists of naturals (row `q` lists `δ(q, a)` for each
letter `a`), and the bound `m`. The table need not be complete: `automaton` reads a missing
row or entry as `0` and any entry modulo `n`. One row per state, one entry per letter and
entries below `n` belong to `WellFormed`. -/
abbrev ShortSynchronizingWordInstance := ℕ × ℕ × List (List ℕ) × ℕ

/-- Well-formedness of an instance: the table has one row per state, every row has one entry
per letter, and every entry is a state (below `n`). -/
def WellFormed (i : ShortSynchronizingWordInstance) : Prop :=
  i.2.2.1.length = i.1 ∧ ∀ row ∈ i.2.2.1, row.length = i.2.1 ∧ ∀ s ∈ row, s < i.1

/-- The automaton as a functional labelled transition system: `δ(q, a)` is row `q`, entry `a`
of the table. On well-formed instances every entry is below `n`, so the reduction modulo `n`
(which only makes the value a state) leaves it unchanged. -/
def automaton (i : ShortSynchronizingWordInstance) : Cslib.FLTS (Fin i.1) (Fin i.2.1) where
  tr q a := ⟨((i.2.2.1.getD q.val []).getD a.val 0) % i.1, Nat.mod_lt _ q.pos⟩

/-- Some word `τ` with `|τ| ≤ m` is a reset sequence: the set `δ(τ, S)` of the states reached
from all states `s ∈ S` has exactly one element. -/
def ShortSynchronizingWordFeasible (i : ShortSynchronizingWordInstance) : Prop :=
  ∃ τ : List (Fin i.2.1), τ.length ≤ i.2.2.2 ∧
    (Finset.univ.image fun s : Fin i.1 => (automaton i).mtr s τ).card = 1

open Classical in
/-- SHORT SYNCHRONIZING WORD as a decision problem over bitstrings. -/
noncomputable def shortSynchronizingWordDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ShortSynchronizingWordInstance) x with
  | some i => decide (WellFormed i ∧ ShortSynchronizingWordFeasible i)
  | none => false

open Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding

/-! ### From vertex and edge requirements to states -/

private abbrev Request := ℕ × ℕ × Option ℕ

private def requests (n : ℕ) (es : List (ℕ × ℕ)) : List Request :=
  (List.range n).map (fun v => (v, v, none)) ++
    (List.range 3).flatMap fun d => es.map fun e => (e.1, e.2, some d)

private abbrev Hit (r : Request) (a : ℕ) : Prop :=
  (a / 3 = r.1 ∨ a / 3 = r.2.1) ∧ r.2.2 ≠ some (a % 3)

private def row (n q : ℕ) (r : Request) : List ℕ :=
  (List.range (3 * n)).map fun a => if Hit r a then 0 else q

private abbrev instanceOf (n : ℕ) (rs : List Request) : ShortSynchronizingWordInstance :=
  (rs.length + 1, 3 * n, row n 0 default ::
    (List.range rs.length).map (fun i => row n (i + 1) (rs.getD i default)), n)

private theorem wellFormed (n : ℕ) (rs : List Request) : WellFormed (instanceOf n rs) := by
  have h (q : ℕ) (hq : q ≤ rs.length) (r : Request) :
      (row n q r).length = 3 * n ∧ ∀ s ∈ row n q r, s < rs.length + 1 := by
    refine ⟨by simp [row], ?_⟩
    intro s hs
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs
    split <;> omega
  refine ⟨by simp, ?_⟩
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact h 0 (Nat.zero_le _) _
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  exact h _ (List.mem_range.mp hi) _

private theorem sink (n : ℕ) (rs : List Request) (w : List (Fin (3 * n))) :
    (automaton (instanceOf n rs)).mtr 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ht : (automaton (instanceOf n rs)).tr 0 a = 0 := by
      apply Fin.ext
      have ha := a.isLt
      simp [automaton, instanceOf, row, List.getD, ha]
    change (automaton (instanceOf n rs)).mtr ((automaton (instanceOf n rs)).tr 0 a) w = 0
    rw [ht, ih]

private theorem reset (n : ℕ) (rs : List Request) (i : ℕ) (hi : i < rs.length)
    (w : List (Fin (3 * n))) :
    (automaton (instanceOf n rs)).mtr ⟨i + 1, Nat.succ_lt_succ hi⟩ w = 0 ↔
      ∃ a ∈ w, Hit rs[i] a.val := by
  induction w with
  | nil => simp [Fin.ext_iff]
  | cons a w ih =>
    let q : Fin (rs.length + 1) := ⟨i + 1, Nat.succ_lt_succ hi⟩
    change (automaton (instanceOf n rs)).mtr ((automaton (instanceOf n rs)).tr q a) w = 0 ↔ _
    have ha := a.isLt
    by_cases h : Hit rs[i] a.val
    · have ht : (automaton (instanceOf n rs)).tr q a = 0 := by
        apply Fin.ext
        simp [automaton, instanceOf, row, q, List.getD, hi, ha, ite_eq_left h]
      rw [ht, sink]
      exact iff_of_true rfl ⟨a, by simp, h⟩
    · have ht : (automaton (instanceOf n rs)).tr q a = q := by
        apply Fin.ext
        simp [automaton, instanceOf, row, q, List.getD, hi, ha, h,
          Nat.mod_eq_of_lt (Nat.succ_lt_succ hi)]
      rw [ht, ih]
      simp [h]

private theorem feasible (n : ℕ) (rs : List Request) :
    ShortSynchronizingWordFeasible (instanceOf n rs) ↔
      ∃ w : List (Fin (3 * n)), w.length ≤ n ∧ ∀ r ∈ rs, ∃ a ∈ w, Hit r a.val := by
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  let f : Fin (rs.length + 1) → Fin (rs.length + 1) :=
    fun s => (automaton (instanceOf n rs)).mtr s w
  have hz : f 0 = 0 := sink n rs w
  change (Finset.univ.image f).card = 1 ↔ _
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨z, he⟩ r hr
    have hall (s) : f s = z := Finset.mem_singleton.mp
      (he ▸ Finset.mem_image_of_mem f (Finset.mem_univ s) : f s ∈ ({z} : Finset _))
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact (reset n rs i hi w).mp ((hall _).trans ((hall 0).symm.trans hz))
  · intro hw
    refine ⟨0, Finset.ext fun x => ?_⟩
    rw [Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨⟨_ | i, hi⟩, _, rfl⟩
      · exact hz
      · exact (reset n rs i (Nat.lt_of_succ_lt_succ hi) w).mpr
          (hw _ (List.getElem_mem _))
    · rintro rfl
      exact ⟨0, Finset.mem_univ _, hz⟩

private theorem coloring (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ShortSynchronizingWordFeasible (instanceOf n (requests n es)) ↔ ∃ c, ColProper c es := by
  rw [feasible]
  constructor
  · rintro ⟨w, hw, hit⟩
    let v : Fin (3 * n) → ℕ := fun a => a.val / 3
    have cover (i : ℕ) (hi : i < n) : ∃ a ∈ w, v a = i := by
      obtain ⟨a, ha, h⟩ := hit (i, i, none) (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
      exact ⟨a, ha, h.1.elim id id⟩
    have sub : Finset.range n ⊆ w.toFinset.image v := by
      intro i hi
      obtain ⟨a, ha, h⟩ := cover i (Finset.mem_range.mp hi)
      exact Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, h⟩
    have inj : Set.InjOn v (↑w.toFinset) := by
      apply Finset.card_image_iff.mp
      exact le_antisymm Finset.card_image_le (w.toFinset_card_le.trans
        (hw.trans ((Finset.card_range n).symm.le.trans (Finset.card_le_card sub))))
    choose pick hp hv using cover
    let c (i : ℕ) : Fin 3 := if hi : i < n then ⟨(pick i hi).val % 3, by omega⟩ else 0
    have hc (a : Fin (3 * n)) (ha : a ∈ w) : (c (v a)).val = a.val % 3 := by
      have h : v a < n := by unfold v; omega
      have he : pick (v a) h = a := inj (List.mem_toFinset.mpr (hp _ h))
        (List.mem_toFinset.mpr ha) (hv _ h)
      simp [c, h, he]
    refine ⟨c, ?_⟩
    intro e he hcol
    obtain ⟨a, ha, hm, hn⟩ := hit (e.1, e.2, some (c e.1).val)
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (c e.1).isLt,
        List.mem_map.mpr ⟨e, he, rfl⟩⟩))
    apply hn
    have h := hc a ha
    change v a = e.1 ∨ v a = e.2 at hm
    rcases hm with h₁ | h₂
    · rw [h₁] at h
      exact congrArg some h
    · rw [h₂, ← hcol] at h
      exact congrArg some h
  · rintro ⟨c, hc⟩
    let letter (i : Fin n) : Fin (3 * n) := ⟨3 * i.val + (c i.val).val, by omega⟩
    refine ⟨(List.finRange n).map letter, by simp, ?_⟩
    have h (i : ℕ) (hi : i < n) : ∃ a ∈ (List.finRange n).map letter,
        a.val / 3 = i ∧ a.val % 3 = (c i).val := by
      refine ⟨letter ⟨i, hi⟩, List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩, ?_⟩
      simp only [letter]; omega
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      obtain ⟨a, ha, he, _⟩ := h i (List.mem_range.mp hi)
      exact ⟨a, ha, Or.inl he, by simp⟩
    · obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      by_cases h₁ : (c e.1).val = d
      · obtain ⟨a, ha, hv, hcol⟩ := h e.2 (hb e he).2
        refine ⟨a, ha, Or.inr hv, ?_⟩
        exact fun heq => hc e he (Fin.ext (h₁.trans ((Option.some.inj heq).trans hcol)))
      · obtain ⟨a, ha, hv, hcol⟩ := h e.1 (hb e he).1
        exact ⟨a, ha, Or.inl hv, fun heq => h₁ (hcol.symm.trans (Option.some.inj heq).symm)⟩

/-! ### Reading the graph and framing the requests -/

open MetaMathlibExt.ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (delimit_append frameMarks frameMarks_frames)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private def unary (i : ℕ) := List.replicate i false

private def binary (x : List Bool) := encodeNat x.length

private theorem polyBinary : IsPolyTime binary := by
  have h := CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame
  have he (x : List Bool) : firstFrame (delimit x) = x := by
    simpa only [List.append_nil] using firstFrame_delimit x []
  unfold binary
  simpa only [Function.comp_def, he] using h

private def mask (d : Option ℕ) : List Bool :=
  [decide (d ≠ some 0), decide (d ≠ some 1), decide (d ≠ some 2)]

private def payload (r : Request) : List Bool :=
  delimit (unary r.1) ++ (delimit (unary r.2.1) ++ mask r.2.2)

private def frames (rs : List Request) : List Bool := rs.flatMap (delimit ∘ payload)

private def countStep (active b : Bool) : Bool × List Bool :=
  (active && b, if active && b then [false] else [])

private def vertices := scan countStep (fun _ => []) true

private theorem vertices_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    vertices (encodeE n es) = unary n := by
  have stop (x : List Bool) : scan countStep (fun _ => []) false x = [] := by
    induction x <;> simp_all [scan, countStep]
  rw [encodeE_eq]
  induction n with
  | zero => simp [vertices, scan, countStep, stop, unary]
  | succ n ih =>
    rw [List.replicate_succ, unary, List.replicate_succ]
    exact congrArg (false :: ·) ih

-- Skip the vertex count. The two unary endpoints each give a nested frame; append the
-- three allowed-color bits at the end of the second endpoint and close the outer frame.
private def edgeStep (d : ℕ) : Option Bool → Bool → Option Bool × List Bool
  | none, b => (if b then none else some false, [])
  | some p, true => (some p, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, false => (some false, [true, false] ++ delimit (mask (some d)))

private def edges (d : ℕ) := scan (edgeStep d) (fun _ => []) none

private theorem edges_encode (d n : ℕ) (es : List (ℕ × ℕ)) :
    edges d (encodeE n es) = frames (es.map fun e => (e.1, e.2, some d)) := by
  let run := scan (edgeStep d) (fun _ => [])
  have field (p : Bool) (i : ℕ) (x y : List Bool)
      (h : run (some p) (false :: x) = [true, false] ++ y) :
      run (some p) (List.replicate i true ++ false :: x) =
        (delimit (unary i)).flatMap (fun b => [true, b]) ++ y := by
    induction i with
    | zero => exact h
    | succ i ih =>
      simp only [unary, List.replicate_succ, List.cons_append, delimit, List.flatMap_cons]
      change [true, true, true, false] ++ run (some p) _ = _
      rw [ih]
      rfl
  have skip : edges d (encodeE n es) = run (some false) (edgeBits es) := by
    rw [encodeE_eq]
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; exact ih
  rw [skip]
  clear skip
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h : edgeBits (e :: es) = List.replicate e.1 true ++
        false :: (List.replicate e.2 true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [h, field false _ _ (run (some true) _) rfl,
      field true _ _ (delimit (mask (some d)) ++ run (some false) (edgeBits es))
        (by simp [run, scan, edgeStep]), ih]
    simp only [frames, List.map_cons, List.flatMap_cons, Function.comp_apply, payload,
      delimit_append, List.append_assoc]

private def requestBits (x : List Bool) :=
  ((List.range (vertices x).length).flatMap fun i => delimit (payload (i, i, none))) ++
    (edges 0 x ++ (edges 1 x ++ edges 2 x))

private theorem requestBits_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    requestBits (encodeE n es) = frames (requests n es) := by
  simp [requestBits, vertices_encode, edges_encode, requests, frames, unary,
    show List.range 3 = [0, 1, 2] by rfl, List.flatMap_map, Function.comp_def]

private theorem polyRequests : IsPolyTime requestBits := by
  have hv : IsPolyTime vertices := polyScan _ _ _
  have he (d) : IsPolyTime (edges d) := polyScan _ _ _
  have h := polyTabulate hv (polyConst [])
    (f := fun i _ => delimit (delimit i ++ (delimit i ++ mask none)))
    ((polyPack polyFirstFrame (polyPack polyFirstFrame (polyConst _))).comp polyDelimit)
  exact polyAppend h (polyAppend (he 0) (polyAppend (he 1) (he 2)))

/-! ### Emitting three consecutive entries per vertex -/

private def triple (v ctx : List Bool) : List Bool :=
  let r := afterFrame ctx
  let matchesVertex := decide (decodeNat (binary v) = decodeNat (binary (firstFrame r))) ||
    decide (decodeNat (binary v) = decodeNat (binary (firstFrame (afterFrame r))))
  let colors := afterFrame (afterFrame r)
  let cell := fun b => if matchesVertex && b then delimit [] else delimit (firstFrame ctx)
  cell (colors.headD false) ++
    (cell (colors.tail.headD false) ++ cell (colors.tail.tail.headD false))

private theorem polyTriple : IsPolyTime fun s => triple (firstFrame s) (afterFrame s) := by
  have v := polyFirstFrame.comp polyBinary
  have r := polyAfterFrame.comp polyAfterFrame
  have m := IsPolyTime.combine Bool.or (polyNatEq v ((r.comp polyFirstFrame).comp polyBinary))
    (polyNatEq v (((r.comp polyAfterFrame).comp polyFirstFrame).comp polyBinary))
  have colors := (r.comp polyAfterFrame).comp polyAfterFrame
  have cell {b : List Bool → List Bool} (hb : IsPolyTime b) :=
    polyIte (IsPolyTime.combine Bool.and m (polyHead hb)) (polyConst (delimit []))
      ((polyAfterFrame.comp polyFirstFrame).comp polyDelimit)
  exact polyAppend (cell colors) (polyAppend (cell (colors.comp polyTail))
    (cell ((colors.comp polyTail).comp polyTail)))

private def rowBits (n q r : List Bool) : List Bool :=
  (List.range n.length).flatMap fun v => triple (unary v) (delimit q ++ r)

private theorem polyRow {n q r : List Bool → List Bool} (hn : IsPolyTime n)
    (hq : IsPolyTime q) (hr : IsPolyTime r) :
    IsPolyTime fun s => rowBits (n s) (q s) (r s) :=
  polyTabulate hn (polyPack hq hr) (f := triple) polyTriple

private theorem rowBits_eq (n q : ℕ) (r : Request) :
    rowBits (unary n) (encodeNat q) (payload r) = bitEncode (row n q r) := by
  let f (a : ℕ) := if Hit r a then 0 else q
  have one (v : ℕ) : triple (unary v) (delimit (encodeNat q) ++ payload r) =
      delimit (bitEncode (f (3 * v))) ++ (delimit (bitEncode (f (3 * v + 1))) ++
        delimit (bitEncode (f (3 * v + 2)))) := by
    have he (p : Prop) [Decidable p] :
        delimit (bitEncode (if p then 0 else q)) =
          if p then delimit [] else delimit (encodeNat q) := by split <;> rfl
    simp only [triple, payload, firstFrame_delimit, afterFrame_delimit, binary, unary,
      List.length_replicate, decode_encodeNat, mask, List.tail_cons, List.headD_cons,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, f, Hit, he,
      show 3 * v / 3 = v by omega, show 3 * v % 3 = 0 by omega,
      show (3 * v + 1) / 3 = v by omega, show (3 * v + 1) % 3 = 1 by omega,
      show (3 * v + 2) / 3 = v by omega, show (3 * v + 2) % 3 = 2 by omega]
  rw [rowBits, row, bitEncode_eq_flatMap, List.flatMap_map]
  simp only [unary, List.length_replicate]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_succ,
      List.range_succ, List.range_succ]
    simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    exact congrArg (_ ++ ·) (one n)

/-! ### The full transition table and instance -/

private def tableBits (n rs : List Bool) :=
  delimit (rowBits n [] (payload default)) ++
    (List.range (frameMarks rs).length).flatMap fun i =>
      delimit (rowBits n (binary (false :: unary i)) (frameAt (binary (unary i)) rs))

private theorem polyTable {n rs : List Bool → List Bool} (hn : IsPolyTime n)
    (hr : IsPolyTime rs) : IsPolyTime fun s => tableBits (n s) (rs s) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hq := (polyAppend (polyConst [false]) polyFirstFrame).comp polyBinary
  have hrow := polyRow (polyAfterFrame.comp polyFirstFrame) hq
    (polyFrameAt (polyFirstFrame.comp polyBinary) (polyAfterFrame.comp polyAfterFrame))
  have h := polyTabulate (hr.comp hm) (polyPack hn hr)
    (f := fun i ctx => delimit (rowBits (firstFrame ctx) (binary (false :: i))
      (frameAt (binary i) (afterFrame ctx)))) (hrow.comp polyDelimit)
  simp only [firstFrame_delimit, afterFrame_delimit] at h
  exact polyAppend ((polyRow hn (polyConst []) (polyConst (payload default))).comp polyDelimit) h

private theorem frames_eq (rs : List Request) :
    frames rs = ((rs.map payload).map delimit).flatten := by
  simp [frames, List.flatMap_def]

private theorem count_eq (rs : List Request) : (frameMarks (frames rs)).length = rs.length := by
  rw [frames_eq, frameMarks_frames, List.length_replicate, List.length_map]

private theorem tableBits_eq (n : ℕ) (rs : List Request) :
    tableBits (unary n) (frames rs) = bitEncode (instanceOf n rs).2.2.1 := by
  rw [tableBits, count_eq, bitEncode_eq_flatMap]
  simp only [List.flatMap_cons, List.flatMap_map]
  congr 1
  · exact congrArg delimit (rowBits_eq n 0 default)
  apply List.flatMap_congr
  intro i hi
  have h := List.mem_range.mp hi
  have ha : frameAt (binary (unary i)) (frames rs) = payload (rs.getD i default) := by
    rw [frames_eq, frameAt, undelimitBlocks_flatten_delimit]
    simp [binary, unary, decode_encodeNat, List.getD, h]
  rw [ha, show binary (false :: unary i) = encodeNat (i + 1) by simp [binary, unary],
    rowBits_eq]

private def convertGraph (x : List Bool) :=
  let n := vertices x
  let rs := requestBits x
  delimit (binary (false :: frameMarks rs)) ++
    (delimit (binary (n ++ (n ++ n))) ++ (delimit (tableBits n rs) ++ binary n))

private theorem polyConvert : IsPolyTime convertGraph := by
  have hn : IsPolyTime vertices := polyScan _ _ _
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  exact polyPack ((polyAppend (polyConst [false]) (polyRequests.comp hm)).comp polyBinary)
    (polyPack ((polyAppend hn (polyAppend hn hn)).comp polyBinary)
      (polyPack (polyTable hn polyRequests) (hn.comp polyBinary)))

private theorem convertGraph_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    convertGraph (encodeE n es) = bitEncode (instanceOf n (requests n es)) := by
  have ht : binary (unary n ++ (unary n ++ unary n)) = encodeNat (3 * n) := by
    unfold binary
    congr 1
    simp only [unary, List.length_append, List.length_replicate]
    omega
  simp only [convertGraph, vertices_encode, requestBits_encode, tableBits_eq, ht]
  simp only [binary, List.length_cons, count_eq, show (unary n).length = n by simp [unary]]
  rfl

/-- **SAT reduces to SHORT SYNCHRONIZING WORD.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Eppstein (1990), Theorem 8. -/
public theorem satDec_polyManyOneRed_shortSynchronizingWord :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec shortSynchronizingWordDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvert, ?_⟩
  intro x
  have image : ∃ n es, reduceCol x = encodeE n es ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    unfold reduceCol
    split
    · rename_i φ _
      exact ⟨_, _, rfl, fun e he => (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)⟩
    · unfold noCol
      exact ⟨_, _, rfl, by decide⟩
  obtain ⟨n, es, he, good⟩ := image
  have bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(good e h).1, (good e h).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, convertGraph_eq, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, and_iff_right bounds, colorable_iff_exists_colProper good]
  simp only [shortSynchronizingWordDec, bitDecode_bitEncode, decide_eq_true_eq, wellFormed,
    true_and, coloring n es bounds]

end MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord
