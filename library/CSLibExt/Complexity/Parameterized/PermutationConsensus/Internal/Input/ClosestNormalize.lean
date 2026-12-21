/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PairSplit
public import CSLibExt.Computability.CookLevin
public import Mathlib.Tactic.DeriveFintype
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools

@[expose] public section

/-! # Raw decoding and normalization of a list of natural-number rows and a threshold -/

namespace Cslib.Complexity.ClosestNormalize

open Turing Function Computability
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PolynomialEncoding FramedCNF

set_option autoImplicit false

/- The existing raw instance format, with no restrictions on row count or shape. -/
abbrev Raw := List (List ℕ) × ℕ

/- Split the pair frame, decode all rows, and decode the total binary threshold payload. -/
def decodeRaw (x : List Bool) : Option Raw :=
  (undelimit x).bind fun p => (bitDecode (α := List (List ℕ)) p.1).map
    fun rows => (rows, decodeNat p.2)

private theorem decode_pair {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] (x : List Bool) :
    bitDecode (α := α × β) x = (match undelimit x with
      | none => none
      | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
        | some a, some b => some (a, b)
        | _, _ => none) := rfl

/- The factored decoder is identical to the existing raw decoder, even on malformed input. -/
theorem decodeRaw_eq (x : List Bool) : decodeRaw x = bitDecode (α := Raw) x := by
  rw [decode_pair]
  unfold decodeRaw
  cases undelimit x with
  | none => rfl
  | some p =>
    obtain ⟨p, r⟩ := p
    have hnat (l : List Bool) : bitDecode (α := ℕ) l = some (decodeNat l) := rfl
    cases hp : bitDecode (α := List (List ℕ)) p <;> simp [hp, hnat]

private theorem frame_length {x p r : List Bool} (h : undelimit x = some (p, r)) :
    x.length = 2 * p.length + 1 + r.length := by
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h, List.length_append, length_delimit]

/- The canonical nested row word is at most three times the raw row word's size. -/
theorem rows_encode_length_le {x : List Bool} {rows : List (List ℕ)}
    (h : bitDecode x = some rows) : (bitEncode rows).length ≤ 3 * x.length := by
  have empty {rows : List (List ℕ)} (h : bitDecode [] = some rows) : rows = [] := by
    change some [] = some rows at h
    exact (Option.some.inj h).symm
  have aux : ∀ n, ∀ {x : List Bool} {rows : List (List ℕ)}, x.length ≤ n →
      bitDecode x = some rows → (bitEncode rows).length ≤ 3 * x.length := by
    intro n
    induction n with
    | zero =>
      intro x rows hx hr
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx)
      rw [empty hr]
      decide
    | succ n ih =>
      intro x rows hx hr
      cases x with
      | nil => rw [empty hr]; decide
      | cons b x =>
        cases hs : undelimit (b :: x) with
        | none =>
          rw [decode_list_none_of_undelimit_none (by simp) hs] at hr
          contradiction
        | some pr =>
          obtain ⟨p, r⟩ := pr
          have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hs
          rw [he, decode_list_delimit] at hr
          obtain ⟨a, ha, ht⟩ := Option.bind_eq_some_iff.mp hr
          obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.mp ht
          have h₁ := decoded_list_nat_encode_length_le ha
          have h₃ := frame_length hs
          have h₂ := ih (by omega) has
          change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
          rw [List.length_append, length_delimit]
          omega
  exact aux x.length le_rfl h

/- Both output words and the preserved number of rows are bounded in the raw input size. -/
theorem output_length_le {x : List Bool} {rows : List (List ℕ)} {d : ℕ}
    (h : bitDecode x = some (rows, d)) :
    (bitEncode rows).length + (encodeNat d).length ≤ 2 * x.length ∧ rows.length ≤ x.length := by
  obtain ⟨p, r, hx, hp, hr⟩ := decoded_pair_parts h
  have hrows := rows_encode_length_le hp
  have hcount := decoded_list_length_le hp
  change some (decodeNat r) = some d at hr
  obtain rfl := Option.some.inj hr
  have hd := length_normalizeNat_le r
  rw [normalizeNat_eq_encode_decode] at hd
  rw [hx, List.length_append, length_delimit]
  omega

/- Work tapes for the two canonical outputs and the existing component workspaces. -/
inductive K
  | rowsRaw | splitBuffer | acc | rowsOut
  | nat (k : NormalizeMachine.K) | row (k : ListNatMachine.K)
  deriving DecidableEq

instance : Fintype K where
  elems := {K.rowsRaw, .splitBuffer, .acc, .rowsOut} ∪ Finset.univ.image K.nat ∪
    Finset.univ.image K.row
  complete k := by cases k <;> simp

/- The pair splitter is invoked at the top level and once per row. -/
inductive Split | outer | element
  deriving DecidableEq

instance : Fintype Split where
  elems := {.outer, .element}
  complete s := by cases s <;> simp

/- Control of the two frame splits, threshold normalizer, and row loop. -/
inductive Lab
  | split (which : Split) (l : PairSplit.Lab)
  | nat (l : NormalizeMachine.Lab) | row (l : ListNatMachine.Lab)
  | loop | emit | finish | good | bad
  deriving DecidableEq, Fintype

/- The top-level input doubles as the threshold normalizer's input. -/
abbrev inputStack : K := .nat .input

/- Success places the canonical natural threshold on this stack. -/
abbrev thresholdStack : K := .nat .output

/- Entry point of the raw-instance normalizer. -/
abbrev start : Lab := .split .outer .read

def splitKey : Split → PairSplit.K → K
  | .outer, .input => inputStack
  | .outer, .left => .rowsRaw
  | .element, .input => .rowsRaw
  | .element, .left => .row .input
  | _, .scratch => .splitBuffer

def splitEmb (s : Split) : SEmb (fun _ : PairSplit.K => Bool) (fun _ : K => Bool) where
  e := splitKey s
  inj a b h := by cases s <;> cases a <;> cases b <;> simp_all [splitKey]
  ι _ := Equiv.refl Bool

def natEmb : SEmb (fun _ : NormalizeMachine.K => Bool) (fun _ : K => Bool) where
  e := K.nat
  inj _ _ h := K.nat.inj h
  ι _ := Equiv.refl Bool

def rowEmb : SEmb (fun _ : ListNatMachine.K => Bool) (fun _ : K => Bool) where
  e := K.row
  inj _ _ h := K.row.inj h
  ι _ := Equiv.refl Bool

def splitLabel (s : Split) : PairSplit.Lab → Lab
  | .good => match s with
    | .outer => .nat (.read none)
    | .element => .row .loop
  | .bad => .bad
  | l => .split s l

def natLabel : NormalizeMachine.Lab → Lab
  | .done => .loop
  | l => .nat l

def rowLabel : ListNatMachine.Lab → Lab
  | .good => .emit
  | .bad => .bad
  | l => .row l

/- A homogeneous Boolean-stack program. It never loops on a decoded natural's value. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .split s l => mapS (splitEmb s) (splitLabel s) (PairSplit.prog l)
  | .nat l => mapS natEmb natLabel (NormalizeMachine.prog l)
  | .row l => mapS rowEmb rowLabel (ListNatMachine.prog l)
  | .loop => .peek .rowsRaw (fun _ b => b.isSome) <|
      .branch id (.goto fun _ => .split .element .read) (.goto fun _ => .finish)
  | .emit => emitFrame (.row .output) .acc some id .emit .loop
  | .finish => moveB .acc .rowsOut some id .finish .good
  | .good | .bad => .halt

/- Stand-alone version: record acceptance in the local Boolean just before halting. -/
def haltProg : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .good => .load (fun _ => true) .halt
  | .bad => .load (fun _ => false) .halt
  | l => prog l

private theorem embeds_split (s : Split) :
    Embeds (splitEmb s) (splitLabel s) PairSplit.prog prog := by
  intro l
  cases l with
  | read | copy => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

private theorem embeds_nat : Embeds natEmb natLabel NormalizeMachine.prog prog := by
  intro l
  cases l with
  | read | copy => exact Or.inl rfl
  | done => exact Or.inr rfl

private theorem embeds_row : Embeds rowEmb rowLabel ListNatMachine.prog prog := by
  intro l
  cases l with
  | loop | block | back | nat | emit | finish => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

/- Exact clean workspace layout for the row loop and its component calls. -/
def st (x acc out n d p q : List Bool) : K → List Bool
  | .rowsRaw => x
  | .splitBuffer => []
  | .acc => acc
  | .rowsOut => out
  | .nat k => NormalizeMachine.st n [] d k
  | .row k => ListNatMachine.st p [] q (NormalizeMachine.st [] [] []) k

/- All stacks other than the designated raw input are initially empty. -/
abbrev initialStacks (x : List Bool) : K → List Bool := st [] [] [] x [] [] []

/- On success both outputs are in canonical order and all private stacks are empty. -/
abbrev outputStacks (rows : List (List ℕ)) (d : ℕ) : K → List Bool :=
  st [] [] (bitEncode rows) [] (encodeNat d) [] []

private theorem split_outer (p r : List Bool) (v : Bool) :
    ∃ v', RunLe prog (2 * p.length + 2)
      ⟨some start, v, initialStacks (delimit p ++ r)⟩
      ⟨some (.nat (.read none)), v', st p [] [] r [] [] []⟩ := by
  obtain ⟨v', hr⟩ := PairSplit.run_delimit p r [] v
  refine ⟨v', ClosestValidityTools.embed_to (embeds_split .outer) (hr.le le_rfl) ?_ ?_ ?_⟩
  · intro k; cases k <;> simp [splitEmb, splitKey, initialStacks, st, PairSplit.st,
      NormalizeMachine.st]
  · intro k; cases k <;> simp [splitEmb, splitKey, st, PairSplit.st, NormalizeMachine.st]
  · intro k hk
    cases k with
    | rowsRaw => exact (hk .left rfl).elim
    | nat k => cases k <;> first | rfl | exact (hk .input rfl).elim
    | splitBuffer | acc | rowsOut | row k => rfl

private theorem split_outer_failed {x : List Bool} (h : undelimit x = none) (v : Bool) :
    ∃ v' S, RunLe prog (x.length + 1) ⟨some start, v, initialStacks x⟩ ⟨some .bad, v', S⟩ := by
  obtain ⟨v', t, hr⟩ := PairSplit.run_none h [] v
  obtain ⟨S, run, _, _⟩ := runLe_embed (splitLabel .outer) (embeds_split .outer) hr
    (S' := initialStacks x) (by
      intro k; cases k <;> simp [splitEmb, splitKey, initialStacks, st, PairSplit.st,
        NormalizeMachine.st])
  exact ⟨v', S, run⟩

private theorem normalize_threshold (p r : List Bool) (v : Bool) :
    ∃ v', RunLe prog (2 * r.length + 3)
      ⟨some (.nat (.read none)), v, st p [] [] r [] [] []⟩
      ⟨some .loop, v', st p [] [] [] (encodeNat (decodeNat r)) [] []⟩ := by
  obtain ⟨v', hr⟩ := normalizeNat_run_frame r [] v
  refine ⟨v', ClosestValidityTools.embed_to embeds_nat hr ?_ ?_ ?_⟩
  · intro k; simp [natEmb, st]
  · intro k; simp [natEmb, st, normalizeNat_eq_encode_decode]
  · intro k hk
    cases k with
    | nat k => exact (hk k rfl).elim
    | rowsRaw | splitBuffer | acc | rowsOut | row k => rfl

private theorem split_row (p r a o d : List Bool) (v : Bool) :
    ∃ v', RunLe prog (2 * p.length + 2)
      ⟨some (.split .element .read), v, st (delimit p ++ r) a o [] d [] []⟩
      ⟨some (.row .loop), v', st r a o [] d p []⟩ := by
  obtain ⟨v', hr⟩ := PairSplit.run_delimit p r [] v
  refine ⟨v', ClosestValidityTools.embed_to (embeds_split .element) (hr.le le_rfl) ?_ ?_ ?_⟩
  · intro k; cases k <;> simp [splitEmb, splitKey, st, PairSplit.st, ListNatMachine.st]
  · intro k; cases k <;> simp [splitEmb, splitKey, st, PairSplit.st, ListNatMachine.st]
  · intro k hk
    cases k with
    | rowsRaw => exact (hk .input rfl).elim
    | row k => cases k <;> first | rfl | exact (hk .left rfl).elim
    | splitBuffer | acc | rowsOut | nat k => rfl

private theorem split_row_failed {x : List Bool} (h : undelimit x = none) (a o d : List Bool)
    (v : Bool) : ∃ v' S, RunLe prog (x.length + 1)
      ⟨some (.split .element .read), v, st x a o [] d [] []⟩ ⟨some .bad, v', S⟩ := by
  obtain ⟨v', t, hr⟩ := PairSplit.run_none h [] v
  obtain ⟨S, run, _, _⟩ := runLe_embed (splitLabel .element) (embeds_split .element) hr
    (S' := st x a o [] d [] []) (by
      intro k; cases k <;> simp [splitEmb, splitKey, st, PairSplit.st, ListNatMachine.st])
  exact ⟨v', S, run⟩

private theorem normalize_row {p : List Bool} {row : List ℕ} (h : bitDecode p = some row)
    (r a o d : List Bool) (v : Bool) : ∃ v', RunLe prog (11 * p.length + 2)
      ⟨some (.row .loop), v, st r a o [] d p []⟩
      ⟨some .emit, v', st r a o [] d [] (bitEncode row)⟩ := by
  obtain ⟨v', hr⟩ := ListNatMachine.run_some h [] v
  refine ⟨v', ClosestValidityTools.embed_to embeds_row hr ?_ ?_ ?_⟩
  · intro k; simp [rowEmb, st]
  · intro k; simp [rowEmb, st]
  · intro k hk
    cases k with
    | row k => exact (hk k rfl).elim
    | rowsRaw | splitBuffer | acc | rowsOut | nat k => rfl

private theorem normalize_row_failed {p : List Bool} (h : bitDecode (α := List ℕ) p = none)
    (r a o d : List Bool) (v : Bool) : ∃ v' S, RunLe prog (8 * p.length + 2)
      ⟨some (.row .loop), v, st r a o [] d p []⟩ ⟨some .bad, v', S⟩ := by
  obtain ⟨v', t, hr⟩ := ListNatMachine.run_none h [] [] v
  obtain ⟨S, run, _, _⟩ := runLe_embed rowLabel embeds_row hr
    (S' := st r a o [] d p []) (by intro k; simp [rowEmb, st])
  exact ⟨v', S, run⟩

private theorem emit_row (p r a o d : List Bool) (v : Bool) :
    RunLe prog (p.length + 1) ⟨some .emit, v, st r a o [] d [] p⟩
      ⟨some .loop, false, st r ((delimit p).reverse ++ a) o [] d [] []⟩ := by
  obtain ⟨S, hr, hs, ha, hf⟩ := emitFrame_run (M := prog) (a := K.row .output) (b := K.acc)
    (d := some) (g := id) (self := Lab.emit) (next := Lab.loop) rfl (by decide) id (fun _ => rfl)
    p [] v (st r a o [] d [] p) rfl (by simp [st, ListNatMachine.st])
  have he : S = st r ((delimit p).reverse ++ a) o [] d [] [] := by
    funext k
    cases k with
    | acc => simpa [st] using ha
    | row k =>
      cases k <;> first | exact hs | exact hf _ (by simp) (by simp)
    | rowsRaw | splitBuffer | rowsOut | nat k => exact hf _ (by simp) (by simp)
  exact (he ▸ hr).le le_rfl

private theorem finish_rows (a o d : List Bool) (v : Bool) :
    ∃ v', RunLe prog (a.length + 1) ⟨some .finish, v, st [] a o [] d [] []⟩
      ⟨some .good, v', st [] [] (a.reverse ++ o) [] d [] []⟩ := by
  obtain ⟨v', S, hr, hs, ha, hf⟩ := moveB_run (M := prog) (a := K.acc) (b := K.rowsOut)
    (d := some) (g := id) (self := Lab.finish) (next := Lab.good) rfl (by decide)
    a a [] v (st [] a o [] d [] []) (by simp [st]) rfl rfl
  have he : S = st [] [] (a.reverse ++ o) [] d [] [] := by
    funext k
    cases k with
    | acc => exact hs
    | rowsOut => simpa [st] using ha
    | rowsRaw | splitBuffer | row k | nat k => exact hf _ (by simp) (by simp)
  exact ⟨v', (he ▸ hr).le le_rfl⟩

/- Every raw list of rows either reaches `bad`, or reaches `finish` with canonical frames in
reverse order followed by the previous accumulator. No row-size restriction is imposed. -/
theorem run_rows (x a o d : List Bool) (v : Bool) :
    ∃ v' S, RunLe prog (8 * x.length + 1)
      ⟨some .loop, v, st x a o [] d [] []⟩
      ⟨some (if (bitDecode (α := List (List ℕ)) x).isSome then .finish else .bad), v', S⟩ ∧
      ∀ rows : List (List ℕ), bitDecode x = some rows →
        S = st [] ((bitEncode rows).reverse ++ a) o [] d [] [] := by
  cases x with
  | nil =>
    have h : bitDecode (α := List (List ℕ)) [] = some [] := rfl
    refine ⟨false, st [] a o [] d [] [], ?_, ?_⟩
    · simpa only [h, Option.isSome_some, ite_true, List.length_nil, Nat.mul_zero, Nat.zero_add]
        using (Run.single (M := prog) (l := Lab.loop) (v := v) (S := st [] a o [] d [] [])
          (d := ⟨some .finish, false, st [] a o [] d [] []⟩) rfl).le le_rfl
    · intro rows hr
      rw [h] at hr
      obtain rfl := Option.some.inj hr
      rfl
  | cons b x =>
    let y := b :: x
    have first : RunLe prog 1 ⟨some .loop, v, st y a o [] d [] []⟩
        ⟨some (.split .element .read), true, st y a o [] d [] []⟩ := (Run.single rfl).le le_rfl
    cases h : undelimit y with
    | none =>
      obtain ⟨v', S, hr⟩ := split_row_failed h a o d true
      have hb : bitDecode (α := List (List ℕ)) y = none :=
        decode_list_none_of_undelimit_none (by simp [y]) h
      refine ⟨v', S, ?_, ?_⟩
      · rw [hb]
        exact (first.trans hr).mono (by simp [y]; omega)
      · intro rows hh
        change bitDecode y = some rows at hh
        rw [hb] at hh
        contradiction
    | some pr =>
      obtain ⟨p, r⟩ := pr
      have hy := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h
      have hlen : (b :: x).length = 2 * p.length + 1 + r.length := frame_length h
      have hdec : r.length < (b :: x).length := by omega
      obtain ⟨v₁, split⟩ := split_row p r a o d true
      have pref := first.trans (hy ▸ split : RunLe prog (2 * p.length + 2)
        ⟨some (.split .element .read), true, st y a o [] d [] []⟩
        ⟨some (.row .loop), v₁, st r a o [] d p []⟩)
      have hstep : bitDecode (α := List (List ℕ)) y =
          (bitDecode (α := List ℕ) p).bind fun row =>
            (bitDecode (α := List (List ℕ)) r).map (row :: ·) := by
        rw [hy, decode_list_delimit]
      cases hp : bitDecode (α := List ℕ) p with
      | none =>
        obtain ⟨v', S, hr⟩ := normalize_row_failed hp r a o d v₁
        have hb : bitDecode (α := List (List ℕ)) y = none := by rw [hstep, hp]; rfl
        refine ⟨v', S, ?_, ?_⟩
        · rw [hb]
          exact (pref.trans hr).mono (by omega)
        · intro rows hh
          change bitDecode y = some rows at hh
          rw [hb] at hh
          contradiction
      | some row =>
        obtain ⟨v₂, norm⟩ := normalize_row hp r a o d v₁
        have emit := emit_row (bitEncode row) r a o d v₂
        let next := (delimit (bitEncode row)).reverse ++ a
        obtain ⟨v₃, S, hr, hS⟩ := run_rows r next o d false
        have hcanon := decoded_list_nat_encode_length_le hp
        have hm := ((pref.trans norm).trans emit).trans hr
        have hb : bitDecode (α := List (List ℕ)) y =
            (bitDecode (α := List (List ℕ)) r).map (row :: ·) := by rw [hstep, hp]; rfl
        have hlab : (bitDecode (α := List (List ℕ)) y).isSome =
            (bitDecode (α := List (List ℕ)) r).isSome := by rw [hb, Option.isSome_map]
        refine ⟨v₃, S, ?_, ?_⟩
        · rw [hlab]
          exact hm.mono (by omega)
        · intro rows hrows
          rw [hb] at hrows
          obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp hrows
          rw [hS rs hrs]
          have he : bitEncode (row :: rs) = delimit (bitEncode row) ++ bitEncode rs := rfl
          rw [he, List.reverse_append, List.append_assoc]
termination_by x.length
decreasing_by exact hdec

/- All raw inputs reach the correct success/failure label in linear time. On success the
canonical row list and threshold are on separate stacks and all private stacks are empty. -/
theorem run (x : List Bool) (v : Bool) :
    ∃ v' S, RunLe prog (8 * x.length + 5) ⟨some start, v, initialStacks x⟩
      ⟨some (if (decodeRaw x).isSome then .good else .bad), v', S⟩ ∧
      ∀ rows d, decodeRaw x = some (rows, d) → S = outputStacks rows d := by
  cases hx : undelimit x with
  | none =>
    obtain ⟨v', S, hr⟩ := split_outer_failed hx v
    have he : decodeRaw x = none := by simp [decodeRaw, hx]
    exact ⟨v', S, by simpa [he] using hr.mono (B' := 8 * x.length + 5) (by omega), by simp [he]⟩
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hx
    have hlen := frame_length hx
    obtain ⟨v₁, hr⟩ := split_outer p r v
    obtain ⟨v₂, hn⟩ := normalize_threshold p r v₁
    let d := encodeNat (decodeNat r)
    have pref : RunLe prog (2 * p.length + 2 + (2 * r.length + 3))
        ⟨some start, v, initialStacks x⟩ ⟨some .loop, v₂, st p [] [] [] d [] []⟩ := by
      rw [he]
      exact hr.trans hn
    obtain ⟨v₃, S, hrows, hS⟩ := run_rows p [] [] d v₂
    cases hp : bitDecode (α := List (List ℕ)) p with
    | none =>
      have hb : decodeRaw x = none := by simp [decodeRaw, hx, hp]
      simp only [hp, Option.isSome_none, Bool.false_eq_true, ite_false] at hrows
      refine ⟨v₃, S, ?_, by simp [hb]⟩
      simpa [hb] using (pref.trans hrows).mono (B' := 8 * x.length + 5) (by omega)
    | some rows =>
      have hb : decodeRaw x = some (rows, decodeNat r) := by simp [decodeRaw, hx, hp]
      have hs := hS rows hp
      have hl := rows_encode_length_le hp
      simp only [List.append_nil] at hs
      simp only [hp, Option.isSome_some, ite_true, hs] at hrows
      obtain ⟨v₄, hfinish⟩ := finish_rows (bitEncode rows).reverse [] d v₃
      simp only [List.reverse_reverse, List.append_nil] at hfinish
      refine ⟨v₄, outputStacks rows (decodeNat r), ?_, ?_⟩
      · simpa [hb, List.length_reverse] using
          ((pref.trans hrows).trans hfinish).mono (B' := 8 * x.length + 5)
            (by simp only [List.length_reverse]; omega)
      · intro rows' d' ht
        rw [hb] at ht
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht)
        rfl

/- Embed the normalizer as a callable component. Both outcomes preserve stacks outside its
workspace; on success all its private stacks are clear and the two outputs are canonical. -/
theorem run_embedded {J L : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → L) {M : L → TM2.Stmt Γ L Bool}
    (he : Embeds E φ prog M) (x : List Bool) (v : Bool) (S : ∀ j, List (Γ j))
    (hs : Agree E (initialStacks x) S) :
    ∃ v' T, RunLe M (8 * x.length + 5) ⟨some (φ start), v, S⟩
      ⟨some (φ (if (bitDecode (α := Raw) x).isSome then .good else .bad)), v', T⟩ ∧
      Frame E S T ∧ ∀ rows d, bitDecode (α := Raw) x = some (rows, d) →
        Agree E (outputStacks rows d) T := by
  obtain ⟨v', U, hr, hu⟩ := run x v
  rw [decodeRaw_eq] at hr hu
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed φ he hr hs
  exact ⟨v', T, ht, hf, fun rows d h => hu rows d h ▸ ha⟩

def idEmb : SEmb (fun _ : K => Bool) (fun _ : K => Bool) :=
  ⟨id, injective_id, fun _ => Equiv.refl Bool⟩

private theorem mapS_id (s : TM2.Stmt (fun _ : K => Bool) Lab Bool) :
    mapS idEmb id s = s := by
  unfold idEmb
  induction s <;> simp [mapS, *]

private theorem embeds_halt : Embeds idEmb id prog haltProg := by
  intro l
  cases l <;> first | exact Or.inr rfl | exact Or.inl (mapS_id _).symm

/- Starting from any raw input, the stand-alone program halts with its exact decoder success bit.
On failure partial private frames may remain; on success all stacks except the outputs are empty. -/
theorem run_halt (x : List Bool) (v : Bool) :
    ∃ S, RunLe haltProg (8 * x.length + 6) ⟨some start, v, initialStacks x⟩
      ⟨none, (bitDecode (α := Raw) x).isSome, S⟩ ∧
      ∀ rows d, bitDecode (α := Raw) x = some (rows, d) → S = outputStacks rows d := by
  obtain ⟨v', S, hr, _, hS⟩ := run_embedded idEmb id embeds_halt x v (initialStacks x)
    (by intro j; simp [idEmb])
  refine ⟨S, ?_, ?_⟩
  · have hlast : RunLe haltProg 1
        ⟨some (if (bitDecode (α := Raw) x).isSome then .good else .bad), v', S⟩
        ⟨none, (bitDecode (α := Raw) x).isSome, S⟩ := by
      cases h : (bitDecode (α := Raw) x).isSome <;> exact (Run.single rfl).le le_rfl
    exact (hr.trans hlast).mono (by omega)
  · intro rows d h
    funext j
    simpa [idEmb] using hS rows d h j

end Cslib.Complexity.ClosestNormalize
