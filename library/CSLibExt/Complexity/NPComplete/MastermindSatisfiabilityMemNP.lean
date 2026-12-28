/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2

/-!
# MASTERMIND SATISFIABILITY belongs to NP

This module proves `mastermindSatisfiability_mem_NP`. A position of a guess `g` against a code
`s` is black when the two colors agree there. The color matches of `g` and `s` are the black
positions plus `∑ⱼ min(a'ⱼ, b'ⱼ)`, where `a'ⱼ` and `b'ⱼ` count the non-black positions where `g`,
respectively `s`, has color `j` (`colorMatches_eq`). So a scored guess `(g, b, w)` has score
`(b, w)` exactly when it has `b` black positions and `w = ∑ⱼ min(a'ⱼ, b'ⱼ)`.

A certificate lists the code and, for each guess `g`,

* one row for each position: the colors of `g` and of the code there, whether the position is
  selected, and whether it is black;
* the selected positions again, as a list of Booleans;
* the colors of `g`, in increasing order, each with `b'ⱼ`, the non-black positions of the code
  with color `j`, and the selected positions of `g` with color `j`;
* for each guess of the instance, whether it is `g`.

The check `check` asks that the selected positions are non-black, that for each color `j` of `g`
at most `b'ⱼ` of them have color `j`, and exactly `b'ⱼ` unless all `a'ⱼ` non-black positions of
color `j` are selected, so that `min(a'ⱼ, b'ⱼ)` positions of color `j` are selected; then `w`
positions are selected exactly when `w = ∑ⱼ min(a'ⱼ, b'ⱼ)`. It also asks that `b` positions are
black and that each guess equals exactly one guess of the instance, so that the guesses are
distinct (`check_sound`). The certificate of a solution selects, color by color, the first
non-black positions (`select`) and passes (`check_complete`). An instance without guesses needs
no certificate.

`checkRaw` reads the check on the raw input with the loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`. All counts are frame counts compared with binary
numbers (`frameLt`, `frameCountEq`): the frame transformer `trueMarks`, an instance of
`Cslib.Complexity.PolynomialEncoding.StreamScan.blocks`, writes one frame for each frame whose
last bit is `true`. The colors of a guess are checked against each other with `chainToRaw`, the
last one against the frame of `(κ, 0, [], [])`.

The raw-check layer (`checkRaw`, `checkRaw_eq`, `polyCheckRaw` and the verifier) follows
`ConjunctiveBooleanQueryMemNP.lean`. The helpers copied or adapted from other modules, and those
that stand in for public declarations of shared modules that are not on main yet, are gathered in
one section below, each with its source, except the verifier `verify` and `polyVerify`, which stay
next to the raw check they call. The other helpers are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (blocks blocks_frame polyAppend polyDelimit unframeBits polyBlocks)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Color matches as black positions and matches off them -/

-- The non-black positions of `g` with color `j`.
private abbrev offG {ℓ κ : ℕ} (g : List ℕ) (s : Fin ℓ → Fin κ) (j : ℕ) : Finset (Fin ℓ) :=
  Finset.univ.filter fun i : Fin ℓ => g.getD i 0 = j ∧ g.getD i 0 ≠ s i

-- The non-black positions of the code `s` with color `j`.
private abbrev offS {ℓ κ : ℕ} (g : List ℕ) (s : Fin ℓ → Fin κ) (j : ℕ) : Finset (Fin ℓ) :=
  Finset.univ.filter fun i : Fin ℓ => (s i : ℕ) = j ∧ g.getD i 0 ≠ s i

/-- **Color matches.** The color matches of `g` and `s` are the black positions and, for each
color, the minimum of the non-black positions of `g` and of `s` with that color. -/
private theorem colorMatches_eq {ℓ κ : ℕ} (g : List ℕ) (s : Fin ℓ → Fin κ) :
    colorMatches g s = blackPegs g s +
      ∑ j : Fin κ, min (offG g s j).card (offS g s j).card := by
  classical
  have hsplit : ∀ j : Fin κ,
      min (Finset.univ.filter fun i : Fin ℓ => g.getD i 0 = j).card
          (Finset.univ.filter fun i : Fin ℓ => s i = j).card =
        (Finset.univ.filter fun i : Fin ℓ => g.getD i 0 = s i ∧ s i = j).card +
          min (offG g s j).card (offS g s j).card := by
    intro j
    have hg : (Finset.univ.filter fun i : Fin ℓ => g.getD i 0 = j).card =
        (Finset.univ.filter fun i : Fin ℓ => g.getD i 0 = s i ∧ s i = j).card +
          (offG g s j).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro h
          by_cases hb : g.getD i 0 = s i
          · exact Or.inl ⟨hb, Fin.ext (hb.symm.trans h)⟩
          · exact Or.inr ⟨h, hb⟩
        · rintro (⟨hb, hj⟩ | ⟨h, -⟩)
          · rw [hb, hj]
          · exact h
      · rw [Finset.disjoint_filter]
        rintro i - ⟨hb, -⟩ ⟨-, hn⟩
        exact hn hb
    have hs : (Finset.univ.filter fun i : Fin ℓ => s i = j).card =
        (Finset.univ.filter fun i : Fin ℓ => g.getD i 0 = s i ∧ s i = j).card +
          (offS g s j).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro h
          by_cases hb : g.getD i 0 = s i
          · exact Or.inl ⟨hb, h⟩
          · exact Or.inr ⟨by rw [h], hb⟩
        · rintro (⟨-, hj⟩ | ⟨h, -⟩)
          · exact hj
          · exact Fin.ext h
      · rw [Finset.disjoint_filter]
        rintro i - ⟨hb, -⟩ ⟨-, hn⟩
        exact hn hb
    rw [hg, hs, min_add_add_left]
  have hblack : ∑ j : Fin κ,
      (Finset.univ.filter fun i : Fin ℓ => g.getD i 0 = s i ∧ s i = j).card = blackPegs g s := by
    rw [blackPegs, Finset.card_eq_sum_card_fiberwise (f := s) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.filter_filter]
  rw [colorMatches, Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, hblack]

/-! ### Counting with lists -/

-- The Booleans `true` of a mapped list, as positions.
private theorem count_map_eq_card {α : Type} (R : List α) (f : α → Bool) :
    (R.map f).count true = (Finset.univ.filter fun i : Fin R.length => f R[i] = true).card := by
  conv_lhs => rw [← List.ofFn_getElem (xs := R)]
  rw [List.map_ofFn, List.count_ofFn]
  rfl

-- A lockstep check of equality with a map gives the map.
private theorem eq_map_of_zip {α β : Type} [BEq α] [LawfulBEq α] (f : β → α) :
    ∀ (l : List α) (R : List β), l.length = R.length →
      ((l.zip R).all fun p => p.1 == f p.2) = true → l = R.map f
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, r :: R, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.map_cons, h.1, eq_map_of_zip f l R (by simpa using hl) h.2]

/-! ### The certificate -/

-- A row for a position of a guess: the colors of the guess and of the code there, whether the
-- position is selected, and whether it is black.
private abbrev Row := ℕ × ℕ × Bool × Bool

-- A color `(c, β, B, M)` of a guess: the color `c`, the number `β` of non-black positions where
-- the code has color `c`, those positions, and the selected positions where the guess has color
-- `c`.
private abbrev Color := ℕ × ℕ × List Bool × List Bool

-- The certificate for one guess: its rows, its selected positions, its colors, and for each guess
-- of the instance whether it is this guess.
private abbrev GuessCert := List Row × List Bool × List Color × List Bool

-- A certificate: the code, and one certificate for each guess.
private abbrev Certificate := List ℕ × List GuessCert

/-! ### Helpers copied or adapted from other modules, and stand-ins

Each helper of this section is copied or adapted from another module, as its comment says, or
stands in for a public declaration with the same name and statement of a shared module that is
not on main yet. -/

-- The private `ofFn_getD` of `OWFImpliesPNeNP.lean` has the same statement.
private theorem ofFn_getD_eq {α : Type} {ℓ : ℕ} (l : List α) (d : α) (hl : l.length = ℓ) :
    List.ofFn (fun i : Fin ℓ => l.getD i d) = l := by
  subst hl
  simp

-- Stands in for a public lemma of a shared module.
private theorem all_zip_map_self {α β : Type} (l : List α) (g : α → β) (P : α → β → Bool) :
    ((l.zip (l.map g)).all fun q => P q.1 q.2) = l.all fun a => P a (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.all_cons, ih]

-- Strictly increasing keys from a lockstep check against the tail.
private theorem isChain_map_of_all_zip_tail {α : Type} (f : α → ℕ) :
    ∀ {l : List α}, ((l.zip l.tail).all fun q => decide (f q.1 < f q.2)) = true →
      (l.map f).IsChain (· < ·)
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: l, h => by
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact .cons_cons h.1 (isChain_map_of_all_zip_tail f (l := b :: l) h.2)

-- Stands in for a public lemma of a shared module.
private theorem decide_length_eq_and_all_zip_beq {α : Type} [DecidableEq α] (l l' : List α) :
    (decide (l.length = l'.length) && (l.zip l').all fun q => q.1 == q.2) = decide (l = l') := by
  induction l generalizing l' with
  | nil => cases l' <;> simp
  | cons a l ih =>
    cases l' with
    | nil => simp
    | cons b l' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons,
        List.cons.injEq]
      by_cases h : a = b <;> simp [h, ih]

-- (Copy of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.)
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- (Copy of the private `length_encode_list_le` of `EdgeMatchingPuzzle.lean`.)
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (M : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ M) :
    (bitEncode l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

-- A raw list that decodes is the concatenation of the frames of raw payloads, one for each
-- element. (Copy of the private `list_parts` of `EdgeMatchingPuzzle.lean` and of
-- `BoundedOccurrenceThreeSat.lean`, the forward direction of the private `bitDecode_list_iff` of
-- `KAnonymityMemNP.lean`.)
private theorem list_parts {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hps, List.mapM_eq_some_iff_forall₂.mp hm⟩

-- Stands in for a public lemma of a shared module.
private theorem eq_flatten_of_bitDecode_bools {y B : List Bool}
    (h : bitDecode (α := List Bool) y = some B) : y = (B.map fun b => delimit [b]).flatten := by
  obtain ⟨ps, rfl, hps⟩ := list_parts h
  clear h
  induction hps with
  | nil => rfl
  | cons hba _ ih => simp [bool_eq_of_decode hba, ih]

-- A raw list that decodes is empty exactly when the list is.
private theorem isEmpty_decode {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) : r.isEmpty = decide (as = []) := by
  obtain ⟨ps, rfl, hps⟩ := list_parts h
  cases hps with
  | nil => rfl
  | @cons p a ps as _ _ =>
    have hne : (delimit p ++ (ps.map delimit).flatten).isEmpty = false := by cases p <;> rfl
    simp only [List.map_cons, List.flatten_cons, hne]
    simp

-- One frame `[false]` for each frame whose payload ends in `true`. Stands in for a public
-- definition of a shared module, as do the next five lemmas.
private def trueMarks : List Bool → List Bool :=
  blocks [] (fun _ => []) (fun o => if o = some true then [false] else [])

private theorem isPolyTime_trueMarks : IsPolyTime trueMarks := polyBlocks _ _ _

private theorem trueMarks_flatten_delimit (ps : List (List Bool)) :
    trueMarks (ps.map delimit).flatten =
      List.replicate (ps.countP fun p => p.getLast? = some true) false := by
  induction ps with
  | nil => simp [trueMarks]
  | cons p ps ih =>
    rw [List.map_cons, List.flatten_cons, trueMarks, blocks_frame, ← trueMarks, ih,
      List.countP_cons]
    by_cases hp : p.getLast? = some true <;> simp [hp, List.replicate_succ]

private theorem trueMarks_of_bitDecode_bools {y B : List Bool}
    (h : bitDecode (α := List Bool) y = some B) :
    trueMarks y = List.replicate (B.count true) false := by
  rw [eq_flatten_of_bitDecode_bools h]
  have he : (B.map fun b => delimit [b]).flatten = ((B.map fun b => [b]).map delimit).flatten := by
    rw [List.map_map]
    rfl
  rw [he, trueMarks_flatten_delimit, List.countP_map, List.count_eq_countP]
  congr 2
  funext b
  cases b <;> rfl

private theorem bitEncode_replicate_zero (n : ℕ) :
    bitEncode (List.replicate n (0 : ℕ)) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change delimit (bitEncode (0 : ℕ)) ++ bitEncode (List.replicate n (0 : ℕ)) = _
    rw [ih]
    rfl

private theorem frameLt_replicate (n : ℕ) (j : List Bool) :
    frameLt j (List.replicate n false) = decide (decodeNat j < n) := by
  have hc : bitDecode (α := List ℕ) (List.replicate n false) = some (List.replicate n 0) := by
    rw [← bitEncode_replicate_zero, bitDecode_bitEncode]
  rw [frameLt_decode hc, List.length_replicate]

private theorem frameCountEq_replicate (n : ℕ) (d : List Bool) :
    frameCountEq d (List.replicate n false) = decide (n = decodeNat d) := by
  have hc : bitDecode (α := List ℕ) (List.replicate n false) = some (List.replicate n 0) := by
    rw [← bitEncode_replicate_zero, bitDecode_bitEncode]
  rw [frameCountEq_decode hc, List.length_replicate]

-- The marks of raw rows: one frame for each black row.
private theorem marks_rows {y : List Bool} {R : List Row} (h : bitDecode y = some R) :
    trueMarks y = List.replicate ((R.map fun r => r.2.2.2).count true) false := by
  obtain ⟨ps, rfl, hps⟩ := list_parts h
  rw [trueMarks_flatten_delimit]
  congr 1
  clear h
  induction hps with
  | nil => rfl
  | @cons p r ps R hp _ ih =>
    obtain ⟨g, s, u, e⟩ := r
    obtain ⟨q₁, t₁, rfl, -, ht₁⟩ := decoded_pair_parts hp
    obtain ⟨q₂, t₂, rfl, -, ht₂⟩ := decoded_pair_parts ht₁
    obtain ⟨q₃, t₃, rfl, -, ht₃⟩ := decoded_pair_parts ht₂
    rw [bool_eq_of_decode ht₃]
    cases e <;> simp [ih, List.getLast?_append]

-- Consecutive entries of `L`, the last one followed by `z`, pass `Q`; `false` for the empty
-- list. Stands in for a public definition of a shared module, as do `chainToRaw`, `chainToRaw_eq`
-- and `polyChainToRaw`.
private def chainTo {α : Type} (Q : α → α → Bool) (L : List α) (z : α) : Bool :=
  decide (L.length = (L.tail ++ [z]).length) && (L.zip (L.tail ++ [z])).all fun q => Q q.1 q.2

-- Consecutive frames of `xs`, the last one followed by the frame `δ(z)`, pass `P` with the
-- context `c`.
private def chainToRaw (P : List Bool → List Bool → List Bool → Bool) (c xs z : List Bool) :
    Bool :=
  all2 P c xs (afterFrame xs ++ delimit z)

private theorem chainToRaw_eq {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → List Bool → Bool} {Q : α → α → Bool} {c xs z : List Bool}
    {L : List α} {zv : α} (hxs : bitDecode (α := List α) xs = some L)
    (hz : bitDecode (α := α) z = some zv)
    (hPQ : ∀ b b' a a', bitDecode (α := α) b = some a → bitDecode (α := α) b' = some a' →
      P c b b' = Q a a') :
    chainToRaw P c xs z = chainTo Q L zv := by
  obtain ⟨bs, rfl, hf⟩ := list_parts hxs
  have hshift : afterFrame (bs.map delimit).flatten ++ delimit z =
      ((bs.tail ++ [z]).map delimit).flatten := by
    cases bs <;> simp
  have hft : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) (bs.tail ++ [z])
      (L.tail ++ [zv]) := by
    refine List.rel_append ?_ (List.Forall₂.cons hz List.Forall₂.nil)
    cases hf with
    | nil => exact List.Forall₂.nil
    | cons _ h => exact h
  have hdec : ∀ {bs : List (List Bool)} {L : List α},
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs L →
        bitDecode (α := List α) (bs.map delimit).flatten = some L := fun h => by
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.2 h
  rw [chainToRaw, hshift, all2_decode (hdec hf) (hdec hft) hPQ]
  rfl

private theorem polyChainToRaw {P : List Bool → List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s =>
      P (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)))
    {C X Z : List Bool → List Bool} (hC : IsPolyTime C) (hX : IsPolyTime X) (hZ : IsPolyTime Z) :
    IsPolyTime fun s => chainToRaw P (C s) (X s) (Z s) :=
  polyAll2 hP hC hX (polyAppend (hX.comp polyAfterFrame) (hZ.comp polyDelimit))

-- The colors `D`, followed by `(κ, 0, [], [])`, pass `chainTo` exactly when they increase
-- strictly and are below `κ`; no colors pass too.
private theorem chainTo_colors (κ : ℕ) : ∀ D : List Color,
    (D.isEmpty || chainTo (fun e e' : Color => decide (e.1 < e'.1)) D (κ, 0, [], [])) =
      (((D.zip D.tail).all fun p => decide (p.1.1 < p.2.1)) && D.all fun e => decide (e.1 < κ))
  | [] => rfl
  | [a] => by simp [chainTo]
  | a :: b :: D => by
    have ih := chainTo_colors κ (b :: D)
    have hc : chainTo (fun e e' : Color => decide (e.1 < e'.1)) (a :: b :: D) (κ, 0, [], []) =
        (decide (a.1 < b.1) &&
          chainTo (fun e e' : Color => decide (e.1 < e'.1)) (b :: D) (κ, 0, [], [])) := by
      simp [chainTo]
    simp only [List.isEmpty_cons, Bool.false_or] at ih ⊢
    rw [hc, ih]
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons]
    by_cases hab : a.1 < b.1
    · by_cases hbk : b.1 < κ
      · simp [hab, hbk, hab.trans hbk]
      · simp [hab, hbk]
    · simp [hab]

/-! ### The check on decoded instances -/

-- A row is black when its two colors agree, is not both selected and black, and has a guess color
-- among the colors `D`.
private def rowOk (D : List Color) (r : Row) : Bool :=
  (r.2.2.2 == (r.1 == r.2.1)) && (!r.2.2.1 || !r.2.2.2) && D.any fun e => e.1 == r.1

-- A color `(c, β, B, M)` against the rows `R`: `B` marks the non-black positions where the code
-- has color `c`, `β` of them; `M` marks the selected positions where the guess has color `c`, at
-- most `β` of them, and exactly `β` unless `M` marks every non-black position where the guess has
-- color `c`.
private def colorOk (R : List Row) (e : Color) : Bool :=
  decide (R.length = e.2.2.1.length) &&
    ((R.zip e.2.2.1).all fun q => q.2 == (q.1.2.1 == e.1 && !q.1.2.2.2)) &&
    decide (e.2.2.1.count true = e.2.1) &&
    decide (R.length = e.2.2.2.length) &&
    ((R.zip e.2.2.2).all fun q => q.2 == (q.1.2.2.1 && q.1.1 == e.1)) &&
    decide (e.2.2.2.count true ≤ e.2.1) &&
    (decide (e.2.2.2.count true = e.2.1) ||
      (R.zip e.2.2.2).all fun q => !(q.1.1 == e.1 && !q.1.2.2.2) || q.2)

-- The check of a scored guess `q = (g, b, w)` with its certificate `C = (R, U, D, d)`, against
-- the code `s` and the guesses `G` of the instance: the rows carry the colors of `g` and `s`; `b`
-- rows are black; `U` lists the selected rows, `w` of them; the colors `D` increase strictly, are
-- below `κ` and pass `colorOk`; and `d` marks the guesses equal to `g`, exactly one of them.
private def guessOk (κ : ℕ) (s : List ℕ) (G : List (List ℕ × ℕ × ℕ)) (q : List ℕ × ℕ × ℕ)
    (C : GuessCert) : Bool :=
  decide (q.1.length = C.1.length) && ((q.1.zip C.1).all fun p => p.1 == p.2.1) &&
    decide (s.length = C.1.length) && ((s.zip C.1).all fun p => p.1 == p.2.2.1) &&
    C.1.all (rowOk C.2.2.1) && decide ((C.1.map fun r => r.2.2.2).count true = q.2.1) &&
    decide (C.2.1.length = C.1.length) && ((C.2.1.zip C.1).all fun p => p.1 == p.2.2.2.1) &&
    decide (C.2.1.count true = q.2.2) &&
    ((C.2.2.1.zip C.2.2.1.tail).all fun p => decide (p.1.1 < p.2.1)) &&
    C.2.2.1.all (fun e => decide (e.1 < κ)) && C.2.2.1.all (colorOk C.1) &&
    decide (G.length = C.2.2.2.length) &&
    ((G.zip C.2.2.2).all fun p => p.2 == (p.1.1 == q.1)) && decide (C.2.2.2.count true = 1)

-- The check of a certificate `(s, Cs)` against a decoded instance `(κ, ℓ, G)`.
private def check (i : MastermindSatisfiabilityInstance) (T : Certificate) : Bool :=
  decide (1 < i.1) &&
    (i.2.2.all fun q => decide (q.1.length = i.2.1) && q.1.all fun c => decide (c < i.1)) &&
    (i.2.2.isEmpty ||
      (decide (T.1.length = i.2.1) && T.1.all (fun c => decide (c < i.1)) &&
        decide (i.2.2.length = T.2.length) &&
        (i.2.2.zip T.2).all fun p => guessOk i.1 T.1 i.2.2 p.1 p.2))

/-! ### Soundness -/

/-- **Rows give the score.** Rows that pass `rowOk` against colors that pass `colorOk` give the
score of their guess colors under their code colors: the black rows, and the selected rows. -/
private theorem score_of_rows {κ ℓ : ℕ} (R : List Row) (D : List Color) (hR : R.length = ℓ)
    (σ : Fin ℓ → Fin κ) (hσ : ∀ i : Fin ℓ, (σ i : ℕ) = (R.getD i default).2.1)
    (hrow : R.all (rowOk D) = true)
    (hchain : ((D.zip D.tail).all fun p => decide (p.1.1 < p.2.1)) = true)
    (hDκ : (D.all fun e => decide (e.1 < κ)) = true) (hD : D.all (colorOk R) = true) :
    score (R.map Prod.fst) σ =
      ((R.map fun r => r.2.2.2).count true, (R.map fun r => r.2.2.1).count true) := by
  classical
  subst hR
  have hσi : ∀ i : Fin R.length, (σ i : ℕ) = R[i].2.1 := fun i => by
    rw [hσ, List.getD_eq_getElem _ _ i.2]
    rfl
  have hgi : ∀ i : Fin R.length, (R.map Prod.fst).getD i 0 = R[i].1 := fun i => by simp
  have hrowi : ∀ i : Fin R.length, rowOk D R[i] = true := fun i =>
    List.all_eq_true.1 hrow _ (List.getElem_mem _)
  have hEi : ∀ i : Fin R.length, R[i].2.2.2 = true ↔ R[i].1 = R[i].2.1 := fun i => by
    have := hrowi i
    simp only [rowOk, Bool.and_eq_true, beq_iff_eq] at this
    rw [this.1.1]
    simp
  have hUE : ∀ i : Fin R.length, R[i].2.2.1 = true → R[i].2.2.2 = false := fun i hu => by
    have := hrowi i
    simp only [rowOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this.1.2 with h | h
    · rw [hu] at h
      exact absurd h (by decide)
    · exact h
  have hcov : ∀ i : Fin R.length, R[i].1 ∈ D.map Prod.fst := fun i => by
    have := hrowi i
    simp only [rowOk, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at this
    obtain ⟨e, he, hce⟩ := this.2
    exact List.mem_map.2 ⟨e, he, hce⟩
  have hblack : blackPegs (R.map Prod.fst) σ = (R.map fun r => r.2.2.2).count true := by
    rw [count_map_eq_card, blackPegs]
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [hgi, hσi, hEi]
  have hoffG : ∀ c : ℕ, offG (R.map Prod.fst) σ c = Finset.univ.filter fun i : Fin R.length =>
      R[i].1 = c ∧ R[i].2.2.2 = false := fun c => by
    apply Finset.filter_congr
    intro i _
    simp only [hgi, hσi, Bool.eq_false_iff, ne_eq, hEi]
  have hoffS : ∀ c : ℕ, offS (R.map Prod.fst) σ c = Finset.univ.filter fun i : Fin R.length =>
      R[i].2.1 = c ∧ R[i].2.2.2 = false := fun c => by
    apply Finset.filter_congr
    intro i _
    simp only [hgi, hσi, Bool.eq_false_iff, ne_eq, hEi]
  have hcol : ∀ e ∈ D, (Finset.univ.filter fun i : Fin R.length =>
      R[i].2.2.1 = true ∧ R[i].1 = e.1).card =
        min (offG (R.map Prod.fst) σ e.1).card (offS (R.map Prod.fst) σ e.1).card := by
    intro e he
    obtain ⟨c, β, B, M⟩ := e
    have hok := List.all_eq_true.1 hD _ he
    simp only [colorOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨hBl, hBz⟩, hBc⟩, hMl⟩, hMz⟩, hMβ⟩, hMor⟩ := hok
    have hB : B = R.map fun r => r.2.1 == c && !r.2.2.2 :=
      eq_map_of_zip _ B R hBl.symm (by rw [← List.zip_swap, List.all_map]; exact hBz)
    have hM : M = R.map fun r => r.2.2.1 && r.1 == c :=
      eq_map_of_zip _ M R hMl.symm (by rw [← List.zip_swap, List.all_map]; exact hMz)
    subst hB hM hBc
    have hβ : (R.map fun r => r.2.1 == c && !r.2.2.2).count true =
        (offS (R.map Prod.fst) σ c).card := by
      rw [count_map_eq_card, hoffS]
      congr 1
    have hm : (R.map fun r => r.2.2.1 && r.1 == c).count true =
        (Finset.univ.filter fun i : Fin R.length => R[i].2.2.1 = true ∧ R[i].1 = c).card := by
      rw [count_map_eq_card]
      congr 1
    have hle : (Finset.univ.filter fun i : Fin R.length =>
        R[i].2.2.1 = true ∧ R[i].1 = c).card ≤ (offG (R.map Prod.fst) σ c).card := by
      apply Finset.card_le_card
      rw [hoffG]
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨hu, hc⟩
      exact ⟨hc, hUE i hu⟩
    have hge : (R.map fun r => r.2.2.1 && r.1 == c).count true =
        (R.map fun r => r.2.1 == c && !r.2.2.2).count true ∨
        (offG (R.map Prod.fst) σ c).card ≤ (Finset.univ.filter fun i : Fin R.length =>
          R[i].2.2.1 = true ∧ R[i].1 = c).card := by
      rcases hMor with heq | hall
      · exact Or.inl heq
      · right
        rw [all_zip_map_self R (fun r => r.2.2.1 && r.1 == c)
          (fun r b => !(r.1 == c && !r.2.2.2) || b), List.all_eq_true] at hall
        apply Finset.card_le_card
        rw [hoffG]
        intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨hc, he⟩
        have := hall _ (List.getElem_mem i.2)
        simp only [Bool.not_and, Bool.not_not, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true, beq_eq_false_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at this
        rcases this with (h1 | h1) | ⟨h1, -⟩
        · exact absurd hc h1
        · exact absurd (h1.symm.trans he) (by decide)
        · exact ⟨h1, hc⟩
    dsimp only
    omega
  have hnodup : (D.map Prod.fst).Nodup :=
    ((isChain_map_of_all_zip_tail Prod.fst hchain).pairwise).nodup
  have hpart : (R.map fun r => r.2.2.1).count true = ∑ c ∈ (D.map Prod.fst).toFinset,
      (Finset.univ.filter fun i : Fin R.length => R[i].2.2.1 = true ∧ R[i].1 = c).card := by
    rw [count_map_eq_card, Finset.card_eq_sum_card_fiberwise
      (f := fun i : Fin R.length => R[i].1) (t := (D.map Prod.fst).toFinset)
      (fun i _ => List.mem_toFinset.2 (hcov i))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.filter_filter]
  have hκsum : ∑ j : Fin κ, min (offG (R.map Prod.fst) σ j).card (offS (R.map Prod.fst) σ j).card =
      ∑ c ∈ (D.map Prod.fst).toFinset,
        min (offG (R.map Prod.fst) σ c).card (offS (R.map Prod.fst) σ c).card := by
    rw [Fin.sum_univ_eq_sum_range
      (fun c => min (offG (R.map Prod.fst) σ c).card (offS (R.map Prod.fst) σ c).card) κ]
    symm
    apply Finset.sum_subset
    · intro c hc
      rw [List.mem_toFinset] at hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
      exact Finset.mem_range.2 (of_decide_eq_true (List.all_eq_true.1 hDκ e he))
    · intro c _ hc
      have h0 : offG (R.map Prod.fst) σ c = ∅ := by
        rw [hoffG, Finset.filter_eq_empty_iff]
        rintro i - ⟨hic, -⟩
        exact hc (List.mem_toFinset.2 (hic ▸ hcov i))
      rw [h0, Finset.card_empty, Nat.zero_min]
  have hsum : ∑ j : Fin κ, min (offG (R.map Prod.fst) σ j).card (offS (R.map Prod.fst) σ j).card =
      (R.map fun r => r.2.2.1).count true := by
    rw [hκsum, hpart]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
    exact (hcol e he).symm
  rw [score, colorMatches_eq, hsum, hblack, Nat.add_sub_cancel_left]

/-- **One guess.** A scored guess `(g, b, w)` that passes `guessOk` against the code `s` has
score `(b, w)` under `s`. -/
private theorem guess_score {κ ℓ : ℕ} {s : List ℕ} {G : List (List ℕ × ℕ × ℕ)}
    {q : List ℕ × ℕ × ℕ} {C : GuessCert} (h : guessOk κ s G q C = true) (hℓ : q.1.length = ℓ)
    (σ : Fin ℓ → Fin κ) (hσ : ∀ i : Fin ℓ, (σ i : ℕ) = s.getD i 0) : score q.1 σ = q.2 := by
  obtain ⟨g, b, w⟩ := q
  obtain ⟨R, U, D, d⟩ := C
  simp only [guessOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgl, hgz⟩, hsl⟩, hsz⟩, hrow⟩, hb⟩, hUl⟩, hUz⟩, hw⟩, hchain⟩, hDκ⟩,
    hD⟩, -⟩, -⟩, -⟩ := h
  dsimp only at hℓ hgl hgz hsl hsz hrow hb hUl hUz hw hchain hDκ hD ⊢
  have hRℓ : R.length = ℓ := hgl ▸ hℓ
  have hgR : g = R.map Prod.fst := eq_map_of_zip Prod.fst g R hgl hgz
  have hsR : s = R.map fun r => r.2.1 := eq_map_of_zip _ s R hsl hsz
  have hUR : U = R.map fun r => r.2.2.1 := eq_map_of_zip _ U R hUl hUz
  subst hgR hsR hUR
  have hσR : ∀ i : Fin ℓ, (σ i : ℕ) = (R.getD i default).2.1 := fun i => by
    have hi : (i : ℕ) < R.length := hRℓ ▸ i.2
    rw [hσ, List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
    simp
  rw [score_of_rows R D hRℓ σ hσR hrow hchain hDκ hD, hb, hw]

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : MastermindSatisfiabilityInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ MastermindSatisfiabilityFeasible i := by
  classical
  obtain ⟨κ, ℓ, G⟩ := i
  obtain ⟨s, Cs⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.isEmpty_iff,
    List.all_eq_true] at h
  obtain ⟨⟨hκ, hG⟩, hrest⟩ := h
  rcases hrest with hnil | ⟨⟨⟨hs, hsκ⟩, hlen⟩, hall⟩
  · subst hnil
    exact ⟨⟨hκ, List.nodup_nil, by simp⟩, ⟨fun _ => ⟨0, by omega⟩, by simp⟩⟩
  · have hcert : ∀ q ∈ G, ∃ C, (q, C) ∈ G.zip Cs := fun q hq => by
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hq
      refine ⟨Cs[n]'(hlen ▸ hn), ?_⟩
      rw [List.mem_iff_getElem]
      exact ⟨n, by simp [hn, ← hlen], by simp⟩
    have hσ : ∀ j : Fin ℓ, s.getD j 0 < κ := fun j => by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hsκ _ (List.getElem_mem _)
    let σ : Fin ℓ → Fin κ := fun j => ⟨s.getD j 0, hσ j⟩
    refine ⟨⟨hκ, List.nodup_iff_count_le_one.2 fun x => ?_, fun q hq => ?_⟩, ⟨σ, fun q hq => ?_⟩⟩
    · by_cases hx : x ∈ G.map Prod.fst
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        obtain ⟨C, hC⟩ := hcert q hq
        have hok := hall _ hC
        simp only [guessOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨-, hdl⟩, hdz⟩, hd1⟩ := hok
        have hd : C.2.2.2 = G.map fun p => p.1 == q.1 :=
          eq_map_of_zip _ _ G hdl.symm (by rw [← List.zip_swap, List.all_map]; exact hdz)
        have hc : (G.map Prod.fst).count q.1 = (G.map fun p => p.1 == q.1).count true := by
          simp only [List.count_eq_countP, List.countP_map]
          rfl
        rw [hc, ← hd, hd1]
      · rw [List.count_eq_zero.2 hx]
        exact Nat.zero_le _
    · have := hG q hq
      simpa using this
    · obtain ⟨C, hC⟩ := hcert q hq
      exact guess_score (hall _ hC) (by simpa using (hG q hq).1) σ fun j => rfl

/-! ### Completeness -/

-- Select, from left to right, the non-black positions `(c, false)` while the budget `f c` of
-- their color lasts.
private def select : List (ℕ × Bool) → (ℕ → ℕ) → List Bool
  | [], _ => []
  | p :: L, f =>
    if p.2 = false ∧ 0 < f p.1 then true :: select L (Function.update f p.1 (f p.1 - 1))
    else false :: select L f

private theorem length_select : ∀ (L : List (ℕ × Bool)) (f : ℕ → ℕ),
    (select L f).length = L.length
  | [], _ => rfl
  | p :: L, f => by
    rw [select]
    split_ifs <;> simp [length_select]

-- Selected positions are not black.
private theorem select_not_black : ∀ (L : List (ℕ × Bool)) (f : ℕ → ℕ),
    ∀ q ∈ L.zip (select L f), q.2 = true → q.1.2 = false
  | [], _ => by simp [select]
  | p :: L, f => by
    rw [select]
    split_ifs with h
    · intro q hq hq2
      rw [List.zip_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact h.1
      · exact select_not_black L _ q hq hq2
    · intro q hq hq2
      rw [List.zip_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · simp at hq2
      · exact select_not_black L f q hq hq2

-- Of each color `c`, `min (a, f c)` positions are selected, where `a` counts the non-black
-- positions of color `c`.
private theorem countP_select : ∀ (L : List (ℕ × Bool)) (f : ℕ → ℕ) (c : ℕ),
    (L.zip (select L f)).countP (fun q => q.2 && q.1.1 == c) =
      min (L.countP fun p => p.1 == c && !p.2) (f c)
  | [], f, c => by simp [select]
  | p :: L, f, c => by
    rw [select]
    split_ifs with h
    · rw [List.zip_cons_cons, List.countP_cons, List.countP_cons, countP_select L _ c]
      by_cases hc : p.1 = c
      · subst hc
        simp only [Function.update_self, h.1, beq_self_eq_true, Bool.not_false, Bool.and_self,
          ite_true]
        omega
      · have hc' : (p.1 == c) = false := by simpa using hc
        simp only [Function.update_of_ne (Ne.symm hc), hc', Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ite_false, Nat.add_zero]
    · rw [List.zip_cons_cons, List.countP_cons, List.countP_cons, countP_select L f c]
      simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]
      by_cases hc : p.1 = c ∧ p.2 = false
      · obtain ⟨hc, hb⟩ := hc
        subst hc
        have h0 : f p.1 = 0 := by
          by_contra h0
          exact h ⟨hb, Nat.pos_of_ne_zero h0⟩
        simp [hb, h0]
      · have : (p.1 == c && !p.2) = false := by
          cases hp : p.2 <;> simp_all
        simp [this]

-- The certificate for a guess `g` under the code `σ`, with the guesses `G`: the colors of `g`
-- in increasing order, and the positions selected color by color from left to right.
private def guessCert {ℓ κ : ℕ} (G : List (List ℕ × ℕ × ℕ)) (σ : Fin ℓ → Fin κ) (g : List ℕ) :
    GuessCert :=
  let black : Fin ℓ → Bool := fun i => g.getD i 0 == (σ i : ℕ)
  let budget : ℕ → ℕ := fun c =>
    (Finset.univ.filter fun i => (σ i : ℕ) = c ∧ black i = false).card
  let sel := select (List.ofFn fun i => (g.getD i 0, black i)) budget
  let R : List Row := List.ofFn fun i => (g.getD i 0, (σ i : ℕ), sel.getD i false, black i)
  (R, R.map (fun r => r.2.2.1),
    (g.toFinset.sort (· ≤ ·)).map (fun c =>
      (c, (R.map fun r => r.2.1 == c && !r.2.2.2).count true,
        R.map (fun r => r.2.1 == c && !r.2.2.2), R.map fun r => r.2.2.1 && r.1 == c)),
    G.map fun p => p.1 == g)

-- The certificate of a code `σ`.
private def certOf {ℓ κ : ℕ} (G : List (List ℕ × ℕ × ℕ)) (σ : Fin ℓ → Fin κ) : Certificate :=
  (List.ofFn fun i => (σ i : ℕ), G.map fun q => guessCert G σ q.1)

private theorem zip_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (h : Fin n → β) :
    (List.ofFn f).zip (List.ofFn h) = List.ofFn fun i => (f i, h i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ, ih]

private theorem all_zip_map_left {α β : Type} [BEq α] [LawfulBEq α] (R : List β) (f : β → α) :
    (((R.map f).zip R).all fun p => p.1 == f p.2) = true := by
  induction R with
  | nil => rfl
  | cons r R ih => simpa using ih

private theorem all_zip_map_right {α β : Type} [BEq α] [LawfulBEq α] (R : List β) (f : β → α) :
    ((R.zip (R.map f)).all fun p => p.2 == f p.1) = true := by
  induction R with
  | nil => rfl
  | cons r R ih => simpa using ih

private theorem all_zip_tail_of_pairwise {α : Type} {P : α → α → Prop} [DecidableRel P] :
    ∀ {l : List α}, l.Pairwise P → ((l.zip l.tail).all fun p => decide (P p.1 p.2)) = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    have hb := all_zip_tail_of_pairwise (l := b :: l) h.of_cons
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq] at hb ⊢
    exact ⟨List.rel_of_pairwise_cons h (List.mem_cons_self ..), hb⟩

/-- **One guess, completeness.** Under a code `σ` that gives the guess `(g, b, w)` its score
`(b, w)`, the certificate `guessCert` passes `guessOk`. -/
private theorem guessOk_cert {κ ℓ : ℕ} {G : List (List ℕ × ℕ × ℕ)} (σ : Fin ℓ → Fin κ)
    (hnodup : (G.map Prod.fst).Nodup) {q : List ℕ × ℕ × ℕ} (hq : q ∈ G)
    (hlen : q.1.length = ℓ) (hcol : ∀ c ∈ q.1, c < κ) (hscore : score q.1 σ = q.2) :
    guessOk κ (List.ofFn fun i => (σ i : ℕ)) G q (guessCert G σ q.1) = true := by
  classical
  obtain ⟨g, b, w⟩ := q
  dsimp only at hq hlen hcol hscore ⊢
  let black : Fin ℓ → Bool := fun i => g.getD i 0 == (σ i : ℕ)
  let budget : ℕ → ℕ := fun c =>
    (Finset.univ.filter fun i => (σ i : ℕ) = c ∧ black i = false).card
  let L : List (ℕ × Bool) := List.ofFn fun i => (g.getD i 0, black i)
  let sel := select L budget
  let R : List Row := List.ofFn fun i => (g.getD i 0, (σ i : ℕ), sel.getD i false, black i)
  let F : ℕ → Color := fun c =>
    (c, (R.map fun r => r.2.1 == c && !r.2.2.2).count true,
      R.map (fun r => r.2.1 == c && !r.2.2.2), R.map fun r => r.2.2.1 && r.1 == c)
  let D : List Color := (g.toFinset.sort (· ≤ ·)).map F
  have hcert : guessCert G σ g = (R, R.map (fun r => r.2.2.1), D, G.map fun p => p.1 == g) :=
    rfl
  rw [hcert]
  have hRlen : R.length = ℓ := List.length_ofFn
  have hsel : List.ofFn (fun i : Fin ℓ => sel.getD i false) = sel :=
    ofFn_getD_eq sel false (by simp [sel, L, length_select])
  have hzip : L.zip sel = List.ofFn fun i => ((g.getD i 0, black i), sel.getD i false) := by
    conv_lhs => rw [← hsel]
    exact zip_ofFn _ _
  have hUE : ∀ i : Fin ℓ, sel.getD i false = true → black i = false := fun i hi =>
    select_not_black L budget ((g.getD i 0, black i), sel.getD i false)
      (hzip ▸ List.mem_ofFn.2 ⟨i, rfl⟩) hi
  have hgR : R.map Prod.fst = g := by
    simp only [R, List.map_ofFn, Function.comp_def]
    exact ofFn_getD_eq g 0 hlen
  have hsR : R.map (fun r => r.2.1) = List.ofFn fun i => (σ i : ℕ) := by
    simp only [R, List.map_ofFn, Function.comp_def]
  have hmemD : ∀ i : Fin ℓ, F (g.getD i 0) ∈ D := fun i => by
    refine List.mem_map_of_mem ?_
    rw [Finset.mem_sort, List.mem_toFinset, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hrow : R.all (rowOk D) = true := by
    rw [List.all_eq_true]
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
    simp only [rowOk, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true]
    refine ⟨⟨rfl, ?_⟩, ⟨F (g.getD i 0), hmemD i, rfl⟩⟩
    cases hs : sel.getD i false
    · exact Or.inl rfl
    · exact Or.inr (hUE i hs)
  have hchain : ((D.zip D.tail).all fun p => decide (p.1.1 < p.2.1)) = true :=
    all_zip_tail_of_pairwise (P := fun e e' : Color => e.1 < e'.1)
      (List.pairwise_map.2 (Finset.sortedLT_sort g.toFinset).pairwise)
  have hDκ : (D.all fun e => decide (e.1 < κ)) = true := by
    rw [List.all_eq_true]
    intro e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    rw [Finset.mem_sort, List.mem_toFinset] at hc
    exact decide_eq_true (hcol c hc)
  -- Counts over the rows, as positions.
  have hcB : ∀ c, (R.map fun r => r.2.1 == c && !r.2.2.2).count true = budget c := fun c => by
    simp only [R, List.map_ofFn, Function.comp_def, List.count_ofFn, budget]
    congr 1
  have hcM : ∀ c, (R.map fun r => r.2.2.1 && r.1 == c).count true =
      (Finset.univ.filter fun i : Fin ℓ => sel.getD i false = true ∧ g.getD i 0 = c).card :=
    fun c => by
      simp only [R, List.map_ofFn, Function.comp_def, List.count_ofFn]
      congr 1
  have hsel_c : ∀ c, (Finset.univ.filter fun i : Fin ℓ =>
      sel.getD i false = true ∧ g.getD i 0 = c).card =
      min (Finset.univ.filter fun i : Fin ℓ => g.getD i 0 = c ∧ black i = false).card
        (budget c) := fun c => by
    have h := countP_select L budget c
    rw [hzip, List.countP_ofFn] at h
    simp only [L, List.countP_ofFn] at h
    simpa using h
  have hD : D.all (colorOk R) = true := by
    rw [List.all_eq_true]
    intro e he
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 he
    simp only [F, colorOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      List.length_map, true_and, all_zip_map_right]
    rw [hcB, hcM, hsel_c]
    refine ⟨Nat.min_le_right _ _, ?_⟩
    by_cases hmin : (Finset.univ.filter fun i : Fin ℓ =>
        g.getD i 0 = c ∧ black i = false).card ≤ budget c
    · right
      rw [all_zip_map_self R (fun r => r.2.2.1 && r.1 == c)
        (fun r b => !(r.1 == c && !r.2.2.2) || b), List.all_eq_true]
      intro r hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
      have hsub : (Finset.univ.filter fun i : Fin ℓ =>
          sel.getD i false = true ∧ g.getD i 0 = c) ⊆
          Finset.univ.filter fun i : Fin ℓ => g.getD i 0 = c ∧ black i = false := by
        intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun hj => ⟨hj.2, hUE j hj.1⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hsel_c, min_eq_left hmin])
      have hi : g.getD i 0 = c ∧ black i = false →
          sel.getD i false = true ∧ g.getD i 0 = c := fun h => by
        have : i ∈ Finset.univ.filter fun i : Fin ℓ => g.getD i 0 = c ∧ black i = false :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
        rw [← heq] at this
        exact (Finset.mem_filter.1 this).2
      change (!((g.getD i 0) == c && !(black i)) || ((sel.getD i false) && (g.getD i 0) == c)) =
        true
      by_cases h : g.getD i 0 = c ∧ black i = false
      · have := hi h
        rw [this.1, this.2]
        simp
      · have : (g.getD i 0 == c && !black i) = false := by
          cases hb : black i <;> simp_all
        rw [this]
        rfl
    · left
      omega
  -- The two counts, from the score.
  have hσR : ∀ i : Fin ℓ, (σ i : ℕ) = (R.getD i default).2.1 := fun i => by
    rw [List.getD_eq_getElem _ _ (by simp [R])]
    simp [R]
  have hs := score_of_rows R D hRlen σ hσR hrow hchain hDκ hD
  rw [hgR, hscore, Prod.ext_iff] at hs
  obtain ⟨hb, hw⟩ := hs
  simp only [guessOk, Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.length_ofFn]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by rw [hlen, hRlen], ?_⟩, by rw [hRlen]⟩, ?_⟩, hrow⟩, hb.symm⟩, trivial⟩,
    all_zip_map_left R _⟩, hw.symm⟩, hchain⟩, hDκ⟩, hD⟩, trivial⟩, all_zip_map_right G _⟩, ?_⟩
  · conv_lhs => rw [← hgR]
    exact all_zip_map_left R _
  · rw [← hsR]
    exact all_zip_map_left R _
  · have hc : (G.map Prod.fst).count g = (G.map fun p => p.1 == g).count true := by
      simp only [List.count_eq_countP, List.countP_map]
      rfl
    rw [← hc]
    exact List.count_eq_one_of_mem hnodup (List.mem_map_of_mem hq)

/-- **Completeness.** A well-formed instance with guesses, under a code that gives every guess
its score, passes the certificate of the code. -/
private theorem check_complete {κ ℓ : ℕ} {G : List (List ℕ × ℕ × ℕ)}
    (hw : WellFormed (κ, ℓ, G)) (σ : Fin ℓ → Fin κ) (hσ : ∀ q ∈ G, score q.1 σ = q.2) :
    check (κ, ℓ, G) (certOf G σ) = true := by
  obtain ⟨hκ, hnodup, hG⟩ := hw
  simp only [check, certOf, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.all_eq_true, List.length_ofFn, List.length_map]
  refine ⟨⟨hκ, fun q hq => ?_⟩, Or.inr ⟨⟨⟨trivial, fun c hc => ?_⟩, trivial⟩, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hG q hq
    simpa [h1] using h2
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact (σ i).2
  · rw [← List.all_eq_true, all_zip_map_self G (fun q => guessCert G σ q.1)
      (fun q C => guessOk κ (List.ofFn fun i => (σ i : ℕ)) G q C), List.all_eq_true]
    intro q hq
    exact guessOk_cert σ hnodup hq (hG q hq).1 (hG q hq).2 (hσ q hq)

/-! ### The check on raw bit strings

A raw row `r = δ(g) δ(s) δ([u]) [e]` has its guess color `firstFrame r`, its code color
`firstFrame (afterFrame r)`, its selected bit in `firstFrame (afterFrame (afterFrame r))` and its
black bit in `afterFrame (afterFrame (afterFrame r))`. -/

-- The raw number `a` is the guess color of the raw row `r`, read on `δ(c) δ(a) r`.
private def copyGRaw (_ a r : List Bool) : Bool := decide (decodeNat a = decodeNat (firstFrame r))

-- The raw number `a` is the code color of the raw row `r`, read on `δ(c) δ(a) r`.
private def copySRaw (_ a r : List Bool) : Bool :=
  decide (decodeNat a = decodeNat (firstFrame (afterFrame r)))

-- The raw bit `u` is the selected bit of the raw row `r`, read on `δ(c) δ(u) r`.
private def copyURaw (_ u r : List Bool) : Bool :=
  u.headD false == (firstFrame (afterFrame (afterFrame r))).headD false

-- The raw color `e` has the color `c`, read on `δ(c) e`.
private def colorIsRaw (c e : List Bool) : Bool := decide (decodeNat (firstFrame e) = decodeNat c)

-- A raw row `r` against the raw colors `D`, read on `δ(D) r`.
private def rowRaw (D r : List Bool) : Bool :=
  ((afterFrame (afterFrame (afterFrame r))).headD false ==
      decide (decodeNat (firstFrame r) = decodeNat (firstFrame (afterFrame r)))) &&
    (!(firstFrame (afterFrame (afterFrame r))).headD false ||
      !(afterFrame (afterFrame (afterFrame r))).headD false) &&
    anyF colorIsRaw (firstFrame r) D

-- The bit `b` marks a non-black position of the raw row `r` where the code has color `c`, read on
-- `δ(c) δ(r) b`.
private def bRaw (c r b : List Bool) : Bool :=
  b.headD false ==
    (decide (decodeNat (firstFrame (afterFrame r)) = decodeNat c) &&
      !(afterFrame (afterFrame (afterFrame r))).headD false)

-- The bit `b` marks a selected position of the raw row `r` where the guess has color `c`, read on
-- `δ(c) δ(r) b`.
private def mRaw (c r b : List Bool) : Bool :=
  b.headD false == ((firstFrame (afterFrame (afterFrame r))).headD false &&
    decide (decodeNat (firstFrame r) = decodeNat c))

-- The bit `b` marks the raw row `r` when it is a non-black position where the guess has color `c`,
-- read on `δ(c) δ(r) b`.
private def fullRaw (c r b : List Bool) : Bool :=
  !(decide (decodeNat (firstFrame r) = decodeNat c) &&
    !(afterFrame (afterFrame (afterFrame r))).headD false) ||
    b.headD false

-- A raw color `e = δ(c) δ(β) δ(B) M` against the raw rows `R`, read on `δ(R) e`.
private def colorRaw (R e : List Bool) : Bool :=
  all2 bRaw (firstFrame e) R (firstFrame (afterFrame (afterFrame e))) &&
    frameCountEq (firstFrame (afterFrame e)) (trueMarks (firstFrame (afterFrame (afterFrame e)))) &&
    all2 mRaw (firstFrame e) R (afterFrame (afterFrame (afterFrame e))) &&
    !frameLt (firstFrame (afterFrame e)) (trueMarks (afterFrame (afterFrame (afterFrame e)))) &&
    (frameCountEq (firstFrame (afterFrame e))
        (trueMarks (afterFrame (afterFrame (afterFrame e)))) ||
      all2 fullRaw (firstFrame e) R (afterFrame (afterFrame (afterFrame e))))

-- The bit `b` says whether the raw guess `g` equals the raw scored guess `q`, read on
-- `δ(g) δ(q) b`.
private def dRaw (g q b : List Bool) : Bool :=
  b.headD false == all2 (fun _ a b => decide (decodeNat a = decodeNat b)) [] (firstFrame q) g

-- The raw check of a raw scored guess `q = δ(g) δ(b) w` with its raw certificate
-- `C = δ(R) δ(U) δ(D) d`, read on `δ(δ(x) s) δ(q) C` for the raw instance `x` and the raw code `s`.
private def guessRaw (ctx q C : List Bool) : Bool :=
  all2 copyGRaw [] (firstFrame q) (firstFrame C) &&
    all2 copySRaw [] (afterFrame ctx) (firstFrame C) &&
    allF rowRaw (firstFrame (afterFrame (afterFrame C))) (firstFrame C) &&
    frameCountEq (firstFrame (afterFrame q)) (trueMarks (firstFrame C)) &&
    all2 copyURaw [] (firstFrame (afterFrame C)) (firstFrame C) &&
    frameCountEq (afterFrame (afterFrame q)) (trueMarks (firstFrame (afterFrame C))) &&
    ((firstFrame (afterFrame (afterFrame C))).isEmpty ||
      chainToRaw (fun _ e e' => decide (decodeNat (firstFrame e) < decodeNat (firstFrame e'))) []
        (firstFrame (afterFrame (afterFrame C)))
        (delimit (normalizeNat (firstFrame (firstFrame ctx))) ++ [false, false])) &&
    allF colorRaw (firstFrame C) (firstFrame (afterFrame (afterFrame C))) &&
    all2 dRaw (firstFrame q) (afterFrame (afterFrame (firstFrame ctx)))
      (afterFrame (afterFrame (afterFrame C))) &&
    frameCountEq (bitEncode (1 : ℕ)) (trueMarks (afterFrame (afterFrame (afterFrame C))))

-- The check on a raw instance `x = δ(κ) δ(ℓ) G` and a raw certificate `w = δ(s) Cs`.
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat (bitEncode (1 : ℕ)) < decodeNat (firstFrame x)) &&
    allF (fun y q => frameCountEq (firstFrame (afterFrame y)) (firstFrame q) &&
        allF (fun k a => decide (decodeNat a < decodeNat k)) (firstFrame y) (firstFrame q))
      x (afterFrame (afterFrame x)) &&
    ((afterFrame (afterFrame x)).isEmpty ||
      (frameCountEq (firstFrame (afterFrame x)) (firstFrame w) &&
        allF (fun k a => decide (decodeNat a < decodeNat k)) (firstFrame x) (firstFrame w) &&
        all2 guessRaw (delimit x ++ firstFrame w) (afterFrame (afterFrame x)) (afterFrame w)))

/-! ### The raw check reads the decoded instance -/

-- The fields of a raw row.
private theorem row_fields {r : List Bool} {row : Row} (h : bitDecode r = some row) :
    decodeNat (firstFrame r) = row.1 ∧ decodeNat (firstFrame (afterFrame r)) = row.2.1 ∧
      (firstFrame (afterFrame (afterFrame r))).headD false = row.2.2.1 ∧
      (afterFrame (afterFrame (afterFrame r))).headD false = row.2.2.2 := by
  obtain ⟨g, s, u, e⟩ := row
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h₄
  refine ⟨Option.some.inj h₁, Option.some.inj h₃, ?_, ?_⟩
  · rw [bool_eq_of_decode h₅]
    rfl
  · rw [bool_eq_of_decode h₆]
    rfl

private theorem rowRaw_eq {Dr r : List Bool} {D : List Color} {row : Row}
    (hD : bitDecode Dr = some D) (hr : bitDecode r = some row) :
    rowRaw Dr r = rowOk D row := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := row_fields hr
  rw [rowRaw, rowOk, h₁, h₂, h₃, h₄,
    anyF_decode hD (Q := fun e => e.1 == row.1) fun e col he => by
      rw [colorIsRaw, h₁, Option.some.inj (decode_pair_fields he).1, beq_eq_decide],
    beq_eq_decide (a := row.1)]

private theorem colorRaw_eq {Rr e : List Bool} {R : List Row} {col : Color}
    (hR : bitDecode Rr = some R) (he : bitDecode e = some col) :
    colorRaw Rr e = colorOk R col := by
  obtain ⟨c, β, B, M⟩ := col
  obtain ⟨hc, he₁⟩ := decode_pair_fields he
  obtain ⟨hβ, he₂⟩ := decode_pair_fields he₁
  obtain ⟨hB, hM⟩ := decode_pair_fields he₂
  have ec : decodeNat (firstFrame e) = c := Option.some.inj hc
  have eβ : decodeNat (firstFrame (afterFrame e)) = β := Option.some.inj hβ
  have h₁ : all2 bRaw (firstFrame e) Rr (firstFrame (afterFrame (afterFrame e))) =
      (decide (R.length = B.length) &&
        (R.zip B).all fun q => q.2 == (q.1.2.1 == c && !q.1.2.2.2)) :=
    all2_decode (P := bRaw) (Q := fun r b => b == (r.2.1 == c && !r.2.2.2)) hR hB
      fun x y r b hx hy => by
        obtain ⟨-, h₂, -, h₄⟩ := row_fields hx
        rw [bRaw, h₂, h₄, ec, bool_eq_of_decode hy, List.headD_cons,
          beq_eq_decide (a := r.2.1)]
  have h₂ : all2 mRaw (firstFrame e) Rr (afterFrame (afterFrame (afterFrame e))) =
      (decide (R.length = M.length) && (R.zip M).all fun q => q.2 == (q.1.2.2.1 && q.1.1 == c)) :=
    all2_decode (P := mRaw) (Q := fun r b => b == (r.2.2.1 && r.1 == c)) hR hM
      fun x y r b hx hy => by
        obtain ⟨h₁, -, h₃, -⟩ := row_fields hx
        rw [mRaw, h₁, h₃, ec, bool_eq_of_decode hy, List.headD_cons,
          beq_eq_decide (a := r.1)]
  have h₃ : all2 fullRaw (firstFrame e) Rr (afterFrame (afterFrame (afterFrame e))) =
      (decide (R.length = M.length) &&
        (R.zip M).all fun q => !(q.1.1 == c && !q.1.2.2.2) || q.2) :=
    all2_decode (P := fullRaw) (Q := fun r b => !(r.1 == c && !r.2.2.2) || b) hR hM
      fun x y r b hx hy => by
        obtain ⟨h₁, -, -, h₄⟩ := row_fields hx
        rw [fullRaw, h₁, h₄, ec, bool_eq_of_decode hy, List.headD_cons,
          beq_eq_decide (a := r.1)]
  rw [colorRaw, colorOk, h₁, h₂, h₃, trueMarks_of_bitDecode_bools hB,
    trueMarks_of_bitDecode_bools hM, frameCountEq_replicate, frameCountEq_replicate,
    frameLt_replicate, eβ]
  simp only [← decide_not, Nat.not_lt]
  cases decide (R.length = M.length) <;> simp [Bool.and_assoc]

-- The raw colors `Dr`, followed by the frame of `(κ, 0, [], [])`, or no colors: they increase
-- strictly and are below `κ`.
private theorem chain_eq {Dr K : List Bool} {D : List Color} {κ : ℕ} (hD : bitDecode Dr = some D)
    (hK : decodeNat K = κ) :
    (Dr.isEmpty ||
      chainToRaw (fun _ e e' => decide (decodeNat (firstFrame e) < decodeNat (firstFrame e'))) []
        Dr (delimit (normalizeNat K) ++ [false, false])) =
      (((D.zip D.tail).all fun p => decide (p.1.1 < p.2.1)) &&
        D.all fun e => decide (e.1 < κ)) := by
  have hz : bitDecode (α := Color) (delimit (normalizeNat K) ++ [false, false]) =
      some (κ, 0, [], []) := by
    have he : delimit (normalizeNat K) ++ [false, false] = bitEncode ((κ, 0, [], []) : Color) := by
      rw [normalizeNat_eq_encode_decode, hK]
      rfl
    rw [he, bitDecode_bitEncode]
  have hE : decide (D = []) = D.isEmpty := by cases D <;> rfl
  rw [isEmpty_decode hD, hE, chainToRaw_eq (Q := fun e e' : Color => decide (e.1 < e'.1)) hD hz
    fun b b' a a' hb hb' => by
      rw [Option.some.inj (decode_pair_fields hb).1, Option.some.inj (decode_pair_fields hb').1],
    chainTo_colors]

private theorem all2_eqRaw {a b : List Bool} {l l' : List ℕ} (ha : bitDecode a = some l)
    (hb : bitDecode b = some l') :
    all2 (fun _ a b => decide (decodeNat a = decodeNat b)) [] a b = (l == l') := by
  rw [all2_decode ha hb (Q := fun m n => m == n) fun x y m n hx hy => by
      rw [Option.some.inj hx, Option.some.inj hy, beq_eq_decide],
    decide_length_eq_and_all_zip_beq, beq_eq_decide]

private theorem guessRaw_eq {x sr q C : List Bool} {i : MastermindSatisfiabilityInstance}
    {s : List ℕ} {qd : List ℕ × ℕ × ℕ} {Cd : GuessCert}
    (hx : bitDecode x = some i) (hs : bitDecode sr = some s) (hq : bitDecode q = some qd)
    (hC : bitDecode C = some Cd) :
    guessRaw (delimit x ++ sr) q C = guessOk i.1 s i.2.2 qd Cd := by
  obtain ⟨κ, ℓ, G⟩ := i
  obtain ⟨g, b, w⟩ := qd
  obtain ⟨R, U, D, d⟩ := Cd
  obtain ⟨hκ, hx₁⟩ := decode_pair_fields hx
  obtain ⟨-, hG⟩ := decode_pair_fields hx₁
  obtain ⟨hg, hq₁⟩ := decode_pair_fields hq
  obtain ⟨hb, hw⟩ := decode_pair_fields hq₁
  obtain ⟨hR, hC₁⟩ := decode_pair_fields hC
  obtain ⟨hU, hC₂⟩ := decode_pair_fields hC₁
  obtain ⟨hD, hd⟩ := decode_pair_fields hC₂
  have eκ : decodeNat (firstFrame x) = κ := Option.some.inj hκ
  have eb : decodeNat (firstFrame (afterFrame q)) = b := Option.some.inj hb
  have ew : decodeNat (afterFrame (afterFrame q)) = w := Option.some.inj hw
  have e1 : decodeNat (bitEncode (1 : ℕ)) = 1 := Option.some.inj (bitDecode_bitEncode (1 : ℕ))
  have h₁ : all2 copyGRaw [] (firstFrame q) (firstFrame C) =
      (decide (g.length = R.length) && (g.zip R).all fun p => p.1 == p.2.1) :=
    all2_decode (P := copyGRaw) (Q := fun a r => a == r.1) hg hR fun y r a row hy hr => by
      rw [copyGRaw, Option.some.inj hy, (row_fields hr).1, beq_eq_decide]
  have h₂ : all2 copySRaw [] sr (firstFrame C) =
      (decide (s.length = R.length) && (s.zip R).all fun p => p.1 == p.2.2.1) :=
    all2_decode (P := copySRaw) (Q := fun a r => a == r.2.1) hs hR fun y r a row hy hr => by
      rw [copySRaw, Option.some.inj hy, (row_fields hr).2.1, beq_eq_decide]
  have h₃ : allF rowRaw (firstFrame (afterFrame (afterFrame C))) (firstFrame C) = R.all (rowOk D) :=
    allF_decode (P := rowRaw) (Q := rowOk D) hR fun r row hr => rowRaw_eq hD hr
  have h₄ : all2 copyURaw [] (firstFrame (afterFrame C)) (firstFrame C) =
      (decide (U.length = R.length) && (U.zip R).all fun p => p.1 == p.2.2.2.1) :=
    all2_decode (P := copyURaw) (Q := fun u r => u == r.2.2.1) hU hR fun y r a row hy hr => by
      rw [copyURaw, bool_eq_of_decode hy, List.headD_cons, (row_fields hr).2.2.1]
  have h₅ : decodeNat (firstFrame (firstFrame (delimit x ++ sr))) = κ := by
    rw [firstFrame_delimit, eκ]
  have h₆ : allF colorRaw (firstFrame C) (firstFrame (afterFrame (afterFrame C))) =
      D.all (colorOk R) :=
    allF_decode (P := colorRaw) (Q := colorOk R) hD fun e col he => colorRaw_eq hR he
  have h₇ : all2 dRaw (firstFrame q) (afterFrame (afterFrame (firstFrame (delimit x ++ sr))))
      (afterFrame (afterFrame (afterFrame C))) =
      (decide (G.length = d.length) && (G.zip d).all fun p => p.2 == (p.1.1 == g)) := by
    rw [firstFrame_delimit]
    exact all2_decode (P := dRaw) (Q := fun p bit => bit == (p.1 == g)) hG hd
      fun y z p bit hy hz => by
        rw [dRaw, bool_eq_of_decode hz, List.headD_cons, all2_eqRaw (decode_pair_fields hy).1 hg]
  simp only [guessRaw, afterFrame_delimit, h₁, h₂, h₃, h₄, h₆, h₇, chain_eq hD h₅,
    marks_rows hR, trueMarks_of_bitDecode_bools hU, trueMarks_of_bitDecode_bools hd,
    frameCountEq_replicate, eb, ew, e1, guessOk,
    Bool.and_assoc]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MastermindSatisfiabilityInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨κ, ℓ, G⟩ := i
  obtain ⟨s, Cs⟩ := T
  obtain ⟨hκ, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hℓ, hG⟩ := decode_pair_fields hx₁
  obtain ⟨hs, hCs⟩ := decode_pair_fields hw
  have eκ : decodeNat (firstFrame x) = κ := Option.some.inj hκ
  have eℓ : decodeNat (firstFrame (afterFrame x)) = ℓ := Option.some.inj hℓ
  have hbelow : ∀ {y : List Bool} {l : List ℕ}, bitDecode y = some l →
      allF (fun k a => decide (decodeNat a < decodeNat k)) (firstFrame x) y =
        l.all fun c => decide (c < κ) := fun hy =>
    allF_decode (P := fun k a => decide (decodeNat a < decodeNat k)) (Q := fun c => decide (c < κ))
      hy fun a n ha => by
        rw [Option.some.inj ha, eκ]
  -- Every scored guess has `ℓ` colors below `κ`.
  have h₁ : allF (fun y q => frameCountEq (firstFrame (afterFrame y)) (firstFrame q) &&
        allF (fun k a => decide (decodeNat a < decodeNat k)) (firstFrame y) (firstFrame q))
      x (afterFrame (afterFrame x)) =
        G.all fun q => decide (q.1.length = ℓ) && q.1.all fun c => decide (c < κ) :=
    allF_decode (Q := fun q => decide (q.1.length = ℓ) && q.1.all fun c => decide (c < κ)) hG
      fun y q hy => by
        rw [frameCountEq_decode (decode_pair_fields hy).1, eℓ, hbelow (decode_pair_fields hy).1]
  have h₂ : all2 guessRaw (delimit x ++ firstFrame w) (afterFrame (afterFrame x)) (afterFrame w) =
      (decide (G.length = Cs.length) && (G.zip Cs).all fun p => guessOk κ s G p.1 p.2) :=
    all2_decode (P := guessRaw) (Q := fun q C => guessOk κ s G q C) hG hCs
      fun y z q C hy hz => guessRaw_eq hx hs hy hz
  have hE : decide (G = []) = G.isEmpty := by cases G <;> rfl
  have e1 : decodeNat (bitEncode (1 : ℕ)) = 1 := Option.some.inj (bitDecode_bitEncode (1 : ℕ))
  simp only [checkRaw, check, e1, eκ, h₁, isEmpty_decode hG, hE, frameCountEq_decode hs, eℓ,
    hbelow hs, h₂, Bool.and_assoc]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hMarks := isPolyTime_trueMarks
  have hNorm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  -- On `δ(k) a`: a number below `k`.
  have hBelow : IsPolyTime fun s => decide (decodeNat (afterFrame s) < decodeNat (firstFrame s)) :=
    polyNatLt hA hF
  -- On `δ(x) q`: a guess with `ℓ` colors below `κ`.
  have hGuessWF : IsPolyTime fun s =>
      frameCountEq (firstFrame (afterFrame (firstFrame s))) (firstFrame (afterFrame s)) &&
        allF (fun k a => decide (decodeNat a < decodeNat k)) (firstFrame (firstFrame s))
          (firstFrame (afterFrame s)) :=
    combine Bool.and (polyFrameCountEq ((hF.comp hA).comp hF) (hA.comp hF))
      (polyAllF (P := fun k a => decide (decodeNat a < decodeNat k)) hBelow (hF.comp hF)
        (hA.comp hF))
  -- On `δ(c) δ(a) b`: two equal numbers.
  have hEq : IsPolyTime fun s =>
      decide (decodeNat (firstFrame (afterFrame s)) = decodeNat (afterFrame (afterFrame s))) :=
    polyNatEq (hA.comp hF) (hA.comp hA)
  -- On `δ(c) δ(a) r`: the copies in a row.
  have hCopyG : IsPolyTime fun s => copyGRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatEq (hA.comp hF) ((hA.comp hA).comp hF)
  have hCopyS : IsPolyTime fun s => copySRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatEq (hA.comp hF) (((hA.comp hA).comp hA).comp hF)
  have hCopyU : IsPolyTime fun s => copyURaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyHead (hA.comp hF)) (polyHead ((((hA.comp hA).comp hA).comp hA).comp hF))
  -- On `δ(D) r`: a row.
  have hColorIs : IsPolyTime fun s => colorIsRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (hA.comp hF) hF
  have hRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
    have hE := polyHead ((((hA.comp hA).comp hA).comp hA))
    have hU := polyHead (((hA.comp hA).comp hA).comp hF)
    exact combine Bool.and (combine Bool.and
      (combine (· == ·) hE (polyNatEq (hA.comp hF) ((hA.comp hA).comp hF)))
      (combine Bool.or (polyNotB hU) (polyNotB hE))) (polyAnyF hColorIs (hA.comp hF) hF)
  -- On `δ(c) δ(e) e'`: consecutive colors with increasing colors.
  have hLt : IsPolyTime fun s => decide (decodeNat (firstFrame (firstFrame (afterFrame s))) <
      decodeNat (firstFrame (afterFrame (afterFrame s)))) :=
    polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF)
  -- On `δ(c) δ(r) b`: the bits of a color against a row.
  have hRF := (hA.comp hF)
  have hbRaw : IsPolyTime fun s => bRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyHead (hA.comp hA))
      (combine Bool.and (polyNatEq ((hRF.comp hA).comp hF) hF)
        (polyNotB (polyHead (((hRF.comp hA).comp hA).comp hA))))
  have hmRaw : IsPolyTime fun s => mRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyHead (hA.comp hA))
      (combine Bool.and (polyHead (((hRF.comp hA).comp hA).comp hF))
        (polyNatEq (hRF.comp hF) hF))
  have hfullRaw : IsPolyTime fun s => fullRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (combine Bool.and (polyNatEq (hRF.comp hF) hF)
        (polyNotB (polyHead (((hRF.comp hA).comp hA).comp hA)))))
      (polyHead (hA.comp hA))
  -- On `δ(R) e`: a color.
  have hColor : IsPolyTime fun s => colorRaw (firstFrame s) (afterFrame s) := by
    have hc := hA.comp hF
    have hβ := (hA.comp hA).comp hF
    have hB := ((hA.comp hA).comp hA).comp hF
    have hM := ((hA.comp hA).comp hA).comp hA
    exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyAll2 hbRaw hc hF hB) (polyFrameCountEq hβ (hB.comp hMarks)))
      (polyAll2 hmRaw hc hF hM)) (polyNotB (polyFrameLt hβ (hM.comp hMarks))))
      (combine Bool.or (polyFrameCountEq hβ (hM.comp hMarks)) (polyAll2 hfullRaw hc hF hM))
  -- On `δ(g) δ(q) b`: the equality bit of a guess.
  have hdRaw : IsPolyTime fun s => dRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyHead (hA.comp hA))
      (polyAll2 hEq (polyConst []) ((hA.comp hF).comp hF) hF)
  -- On `δ(ctx) δ(q) C`: a guess.
  have hGuess : IsPolyTime fun s => guessRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hq := hA.comp hF
    have hC := hA.comp hA
    have hg := hq.comp hF
    have hb := (hq.comp hA).comp hF
    have hw := (hq.comp hA).comp hA
    have hR := hC.comp hF
    have hU := (hC.comp hA).comp hF
    have hD := ((hC.comp hA).comp hA).comp hF
    have hd := ((hC.comp hA).comp hA).comp hA
    have hs := hF.comp hA
    have hκ := (hF.comp hF).comp hF
    have hG := ((hF.comp hF).comp hA).comp hA
    exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and
        (polyAll2 hCopyG (polyConst []) hg hR) (polyAll2 hCopyS (polyConst []) hs hR))
        (polyAllF hRow hD hR)) (polyFrameCountEq hb (hR.comp hMarks)))
        (polyAll2 hCopyU (polyConst []) hU hR)) (polyFrameCountEq hw (hU.comp hMarks)))
        (combine Bool.or (hD.comp polyIsEmpty)
          (polyChainToRaw (P := fun _ e e' =>
              decide (decodeNat (firstFrame e) < decodeNat (firstFrame e')))
            hLt (polyConst []) hD
            (polyAppend ((hκ.comp hNorm).comp polyDelimit) (polyConst [false, false])))))
        (polyAllF hColor hR hD))
        (polyAll2 hdRaw hg hG hd)) (polyFrameCountEq (polyConst _) (hd.comp hMarks))
  have hx₁ := (hX.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (polyNatLt (polyConst _) (hX.comp hF))
      (polyAllF (P := fun y q => frameCountEq (firstFrame (afterFrame y)) (firstFrame q) &&
        allF (fun k a => decide (decodeNat a < decodeNat k)) (firstFrame y) (firstFrame q))
        hGuessWF hX hx₁))
    (combine Bool.or (hx₁.comp polyIsEmpty)
      (combine Bool.and (combine Bool.and
        (polyFrameCountEq ((hX.comp hA).comp hF) (hW.comp hF))
        (polyAllF (P := fun k a => decide (decodeNat a < decodeNat k)) hBelow (hX.comp hF)
          (hW.comp hF)))
        (polyAll2 hGuess (polyPack hX (hW.comp hF)) hx₁ (hW.comp hA))))

/-! ### The verifier

The verifier layer, `verify` and `polyVerify`, is adapted from `ConjunctiveBooleanQueryMemNP.lean`;
it stays here, next to the raw check it calls, rather than in the section of copied helpers. -/

-- The verifier: the instance and the certificate decode, and the raw check passes. (Adapted
-- from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`.)
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MastermindSatisfiabilityInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

-- (Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.)
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MastermindSatisfiabilityInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
  have hrow : PolyDecodable Row :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_bool polyDecodable_bool))
  have hcolor : PolyDecodable Color :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
        (polyDecodable_list polyDecodable_bool)))
  have hguess : PolyDecodable GuessCert :=
    polyDecodable_prod (polyDecodable_list hrow) (polyDecodable_prod
      (polyDecodable_list polyDecodable_bool) (polyDecodable_prod (polyDecodable_list hcolor)
        (polyDecodable_list polyDecodable_bool)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_list hguess)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- The length of the certificate of one guess, from bounds on its parts.
private theorem length_guess_le (C : GuessCert) (M ℓ n : ℕ) (hR : C.1.length = ℓ)
    (hrow : ∀ r ∈ C.1, r.1.size ≤ M ∧ r.2.1.size ≤ M) (hU : C.2.1.length = ℓ)
    (hD : C.2.2.1.length ≤ ℓ)
    (hcol : ∀ e ∈ C.2.2.1, e.1.size ≤ M ∧ e.2.1.size ≤ ℓ ∧ e.2.2.1.length = ℓ ∧
      e.2.2.2.length = ℓ) (hd : C.2.2.2.length = n) :
    (bitEncode C).length ≤ ℓ * (16 * M + 26) + 6 * ℓ + ℓ * (8 * M + 44 * ℓ + 14) + 3 * n + 3 := by
  obtain ⟨R, U, D, d⟩ := C
  dsimp only at hR hrow hU hD hcol hd
  have hRl : (bitEncode R).length ≤ R.length * (2 * (4 * M + 6) + 1) :=
    length_encode_list_le R _ fun r hr => by
      obtain ⟨g, s, u, e⟩ := r
      obtain ⟨h₁, h₂⟩ := hrow _ hr
      dsimp only at h₁ h₂
      change (delimit (bitEncode g) ++ (delimit (bitEncode s) ++
        (delimit (bitEncode u) ++ bitEncode e))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      change 2 * g.size + 1 + (2 * s.size + 1 + (2 * 1 + 1 + 1)) ≤ _
      omega
  have hDl : (bitEncode D).length ≤ D.length * (2 * (2 * M + 11 * ℓ + 3) + 1) :=
    length_encode_list_le D _ fun e he => by
      obtain ⟨c, β, B, M'⟩ := e
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hcol _ he
      dsimp only at h₁ h₂ h₃ h₄
      change (delimit (bitEncode c) ++ (delimit (bitEncode β) ++
        (delimit (bitEncode B) ++ bitEncode M'))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        length_bitEncode_bits, h₃, h₄]
      omega
  have hUl : (bitEncode U).length = 3 * U.length := length_bitEncode_bits U
  have hdl : (bitEncode d).length = 3 * d.length := length_bitEncode_bits d
  change (delimit (bitEncode R) ++ (delimit (bitEncode U) ++
    (delimit (bitEncode D) ++ bitEncode d))).length ≤ _
  simp only [List.length_append, length_delimit]
  rw [hR] at hRl
  have hD' : D.length * (2 * (2 * M + 11 * ℓ + 3) + 1) ≤ ℓ * (2 * (2 * M + 11 * ℓ + 3) + 1) :=
    Nat.mul_le_mul_right _ hD
  have e₁ : ℓ * (2 * (4 * M + 6) + 1) * 2 = ℓ * (16 * M + 26) := by ring
  have e₂ : ℓ * (2 * (2 * M + 11 * ℓ + 3) + 1) * 2 = ℓ * (8 * M + 44 * ℓ + 14) := by ring
  omega

-- The facts about the parts of `guessCert` that bound its length.
private theorem length_guessCert_le {κ ℓ : ℕ} (G : List (List ℕ × ℕ × ℕ)) (σ : Fin ℓ → Fin κ)
    (g : List ℕ) (hg : g.length = ℓ) (hgκ : ∀ c ∈ g, c < κ) :
    (bitEncode (guessCert G σ g)).length ≤
      ℓ * (16 * κ.size + 26) + 6 * ℓ + ℓ * (8 * κ.size + 44 * ℓ + 14) + 3 * G.length + 3 := by
  classical
  let black : Fin ℓ → Bool := fun i => g.getD i 0 == (σ i : ℕ)
  let budget : ℕ → ℕ := fun c =>
    (Finset.univ.filter fun i => (σ i : ℕ) = c ∧ black i = false).card
  let sel := select (List.ofFn fun i => (g.getD i 0, black i)) budget
  let R : List Row := List.ofFn fun i => (g.getD i 0, (σ i : ℕ), sel.getD i false, black i)
  let F : ℕ → Color := fun c =>
    (c, (R.map fun r => r.2.1 == c && !r.2.2.2).count true,
      R.map (fun r => r.2.1 == c && !r.2.2.2), R.map fun r => r.2.2.1 && r.1 == c)
  have hcert : guessCert G σ g =
      (R, R.map (fun r => r.2.2.1), (g.toFinset.sort (· ≤ ·)).map F, G.map fun p => p.1 == g) :=
    rfl
  have hRlen : R.length = ℓ := List.length_ofFn
  rw [hcert]
  apply length_guess_le _ κ.size ℓ G.length hRlen
  · intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
    refine ⟨Nat.size_le_size (le_of_lt (hgκ _ ?_)), Nat.size_le_size (le_of_lt (σ i).2)⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  · rw [List.length_map, hRlen]
  · rw [List.length_map, Finset.length_sort]
    exact (List.toFinset_card_le g).trans hg.le
  · intro e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    rw [Finset.mem_sort, List.mem_toFinset] at hc
    refine ⟨Nat.size_le_size (le_of_lt (hgκ c hc)), ?_, by simp [F, hRlen], by simp [F, hRlen]⟩
    refine (Nat.size_le.2 Nat.lt_two_pow_self).trans (List.count_le_length.trans ?_)
    simp [hRlen]
  · rw [List.length_map]

/-- **The certificate is short.** On an encoding `x` of an instance with guesses, whose guesses
have `ℓ` colors below `κ`, the certificate of a code is at most `250 (|x| + 1)³` bits long. -/
private theorem length_certOf_le {x : List Bool} {κ ℓ : ℕ} {G : List (List ℕ × ℕ × ℕ)}
    (hx : bitDecode x = some (κ, ℓ, G)) (hne : G ≠ [])
    (hG : ∀ q ∈ G, q.1.length = ℓ ∧ ∀ c ∈ q.1, c < κ) (σ : Fin ℓ → Fin κ) :
    (bitEncode (certOf G σ)).length ≤ 250 * (x.length + 1) ^ 3 := by
  obtain ⟨hκ, hx₁⟩ := decode_pair_fields hx
  obtain ⟨-, hGd⟩ := decode_pair_fields hx₁
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  set M := x.length + 1 with hM
  have hκM : κ.size ≤ M := by
    have := size_decodeNat_le (firstFrame x)
    rw [Option.some.inj hκ] at this
    omega
  have hGM : G.length ≤ M := by
    have := decoded_list_length_le hGd
    omega
  have hℓM : ℓ ≤ M := by
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil G hne
    have hsum := sum_le_of_decode (fun q : List ℕ × ℕ × ℕ => q.1.length)
      (fun b a hb => decoded_fst_list_length_le hb) hGd
    have hle : q.1.length ≤ (G.map fun q : List ℕ × ℕ × ℕ => q.1.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hq)
    rw [← (hG q hq).1]
    omega
  have hC : ∀ q ∈ G, (bitEncode (guessCert G σ q.1)).length ≤ 120 * M ^ 2 := by
    intro q hq
    have h := length_guessCert_le G σ q.1 (hG q hq).1 (hG q hq).2
    have hM1 : 1 ≤ M := by omega
    have e₁ : ℓ * (16 * κ.size + 26) ≤ M * (16 * M + 26) :=
      Nat.mul_le_mul hℓM (by omega)
    have e₂ : ℓ * (8 * κ.size + 44 * ℓ + 14) ≤ M * (8 * M + 44 * M + 14) :=
      Nat.mul_le_mul hℓM (by omega)
    nlinarith
  have hCs : (bitEncode (G.map fun q => guessCert G σ q.1)).length ≤
      G.length * (2 * (120 * M ^ 2) + 1) :=
    (length_encode_list_le _ _ fun C hC' => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hC'
      exact hC q hq).trans (by simp)
  have hs : (bitEncode (List.ofFn fun i : Fin ℓ => (σ i : ℕ))).length ≤ ℓ * (2 * M + 1) := by
    refine (length_encode_list_le _ M fun c hc => ?_).trans (by simp)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (le_of_lt (σ i).2)).trans hκM
  change (delimit (bitEncode (List.ofFn fun i : Fin ℓ => (σ i : ℕ))) ++
    bitEncode (G.map fun q => guessCert G σ q.1)).length ≤ _
  simp only [List.length_append, length_delimit]
  have hM1 : 1 ≤ M := by omega
  have e₁ : G.length * (2 * (120 * M ^ 2) + 1) ≤ M * (2 * (120 * M ^ 2) + 1) :=
    Nat.mul_le_mul_right _ hGM
  have e₂ : ℓ * (2 * M + 1) ≤ M * (2 * M + 1) := Nat.mul_le_mul_right _ hℓM
  nlinarith

/-- **MASTERMIND SATISFIABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem mastermindSatisfiability_mem_NP :
    mastermindSatisfiabilityDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 250 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MastermindSatisfiabilityInstance) x with
  | none =>
    simp [mastermindSatisfiabilityDec, hx, verify]
  | some i =>
    simp only [mastermindSatisfiabilityDec, hx, decide_eq_true_eq]
    obtain ⟨κ, ℓ, G⟩ := i
    constructor
    · rintro ⟨hw, σ, hσ⟩
      by_cases hne : G = []
      · subst hne
        refine ⟨bitEncode (([], []) : Certificate), ?_, ?_⟩
        · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
          have : (bitEncode (([], []) : Certificate)).length = 1 := rfl
          have h1 : 1 ≤ (x.length + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
          rw [this]
          omega
        · have hc : check (κ, ℓ, []) ([], []) = true := by
            simp [check, hw.1]
          simp [verify, hx, checkRaw_eq hx (bitDecode_bitEncode _), hc]
      · refine ⟨bitEncode (certOf G σ), ?_, ?_⟩
        · simpa using length_certOf_le hx hne hw.2.2 σ
        · simp [verify, hx, checkRaw_eq hx (bitDecode_bitEncode _), check_complete hw σ hσ]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨-, hwd⟩, hc⟩ := hv
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hwd
      rw [checkRaw_eq hx hT] at hc
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability
