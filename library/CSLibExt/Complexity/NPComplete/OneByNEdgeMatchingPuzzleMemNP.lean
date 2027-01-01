/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzleDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.Linarith

/-!
# 1 × n EDGE-MATCHING PUZZLE belongs to NP

A certificate is a list of records `(j, k)`, one per cell of the `1 × n` strip, from left to right:
the cell holds tile `j`, turned `k` quarter turns clockwise. The check `check i T` asks that there
are as many records as tiles, that every record has `j < n` and `k < 4`, that the tile numbers of
the records are pairwise distinct, that there is a record, and that for every two adjacent cells
the right color of the turned tile on the left equals the left color of the turned tile on the
right. `rightColor k q` and `leftColor k q` are these colors of a tile `q` turned `k` quarter turns
when `k < 4` (`rightColor_eq`, `leftColor_eq`); a tile number past the last tile reads the tile
`(0, 0, 0, 0)`.

* `check_sound`, `check_complete`: a passing certificate gives a nonempty instance and an assembly
  of its tiles into the strip, with the tile and the turns of each cell read off its record; an
  assembly of the tiles of a nonempty instance passes the certificate that records the tile and
  the turns of each cell. For the canonical encoding `x` of the instance, this certificate has at
  most `5 (|x| + 1)²` bits (`length_certificateOf_le`).
* `polyCheck`: the check runs in polynomial time on canonical encodings. Pairing the records
  with their tail gives exactly the adjacent pairs, and deduplicating the tile numbers leaves
  the list unchanged exactly when they are distinct.
* `oneByNEdgeMatchingPuzzle_mem_NP`: `mem_NP_of_polyRaw` handles decoding and canonicalization
  of the instance and certificate, rejecting failed decodes.

The decoded check with `check_sound` and `check_complete` follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and `length_certificateOf_le`
follows its `length_certificateOf_le_of_decode`. The original bit-string proof followed its
`polyVerify` and `conjunctiveBooleanQuery_mem_NP`. Its distinctness argument adapted the second
half of the private `canon_iff` of `KAnonymityMemNP`, and its scan used the transition table of
`firstFrame` with states renumbered. Here `PolyRaw.dedup_comp` and `PolyRaw.listMap` supply
these operations on decoded lists.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzle

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle (rotate placed
  EdgeMatchingPuzzleFeasible)

/-! ### Colors of a turned tile -/

/-- The right color of the tile `q = (t, r, b, l)` turned `k` quarter turns clockwise, for
`k < 4`: `r`, `t`, `l` or `b`. -/
private def rightColor (k : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if k = 0 then q.2.1 else if k = 1 then q.1 else if k = 2 then q.2.2.2 else q.2.2.1

/-- The left color of the tile `q = (t, r, b, l)` turned `k` quarter turns clockwise, for
`k < 4`: `l`, `b`, `r` or `t`. -/
private def leftColor (k : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if k = 0 then q.2.2.2 else if k = 1 then q.2.2.1 else if k = 2 then q.2.1 else q.1

private theorem rightColor_eq {k : ℕ} (hk : k < 4) (q : ℕ × ℕ × ℕ × ℕ) :
    rightColor k q = (rotate^[k] q).2.1 := by
  obtain ⟨t, r, b, l⟩ := q
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, h => omega

private theorem leftColor_eq {k : ℕ} (hk : k < 4) (q : ℕ × ℕ × ℕ × ℕ) :
    leftColor k q = (rotate^[k] q).2.2.2 := by
  obtain ⟨t, r, b, l⟩ := q
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, h => omega

/-! ### The check on decoded instances -/

/-- A record names one of the `n` tiles and turns it fewer than four times. -/
private def recOk (n : ℕ) (R : ℕ × ℕ) : Bool :=
  decide (R.1 < n) && decide (R.2 < 4)

/-- The tile of a record: tile number `j` of the instance, or `(0, 0, 0, 0)` past the last tile. -/
private def tileOf (i : OneByNEdgeMatchingPuzzleInstance) (R : ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  i.getD R.1 (0, 0, 0, 0)

/-- The records of two adjacent cells match: the right color of the turned tile of the first is
the left color of the turned tile of the second. -/
private abbrev Matches (i : OneByNEdgeMatchingPuzzleInstance) (R R' : ℕ × ℕ) : Prop :=
  rightColor R.2 (tileOf i R) = leftColor R'.2 (tileOf i R')

/-- The check of a certificate against a decoded instance. -/
private def check (i : OneByNEdgeMatchingPuzzleInstance) (T : List (ℕ × ℕ)) : Bool :=
  (decide (i.length = T.length) && T.all (recOk i.length)) &&
    decide (T.map Prod.fst).Nodup && (!T.isEmpty && decide (T.IsChain (Matches i)))

/-- **Soundness.** A passing certificate gives a nonempty instance and an assembly of its tiles
into the strip. -/
private theorem check_sound {i : OneByNEdgeMatchingPuzzleInstance} {T : List (ℕ × ℕ)}
    (h : check i T = true) : WellFormed i ∧ EdgeMatchingPuzzleFeasible (strip i) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
    at h
  obtain ⟨⟨⟨hlen, hrec⟩, hnd⟩, hne, hch⟩ := h
  -- The record of cell `x`.
  have hrec' : ∀ x (hx : x < T.length), T[x].1 < i.length ∧ T[x].2 < 4 := by
    intro x hx
    simpa [recOk] using hrec _ (List.getElem_mem hx)
  have hT : T ≠ [] := by
    rintro rfl
    simp at hne
  refine ⟨?_, ?_⟩
  · change i ≠ []
    rintro rfl
    exact hT (List.eq_nil_of_length_eq_zero (by simpa using hlen.symm))
  have hx : ∀ x : Fin i.length, (x : ℕ) < T.length := fun x => x.2.trans_eq hlen
  -- Cell `x` holds tile `T[x].1`, turned `T[x].2` quarter turns.
  let place : Fin 1 × Fin i.length → Fin i.length := fun p =>
    ⟨(T[(p.2 : ℕ)]'(hx p.2)).1, (hrec' p.2 (hx p.2)).1⟩
  let turns : Fin 1 × Fin i.length → Fin 4 := fun p =>
    ⟨(T[(p.2 : ℕ)]'(hx p.2)).2, (hrec' p.2 (hx p.2)).2⟩
  have hinj : Function.Injective place := by
    rintro ⟨y, x⟩ ⟨y', x'⟩ he
    have he' : (T.map Prod.fst)[(x : ℕ)]'(by simpa using hx x) =
        (T.map Prod.fst)[(x' : ℕ)]'(by simpa using hx x') := by
      simpa [place] using congrArg Fin.val he
    exact Prod.ext (Subsingleton.elim y y') (Fin.ext (hnd.getElem_inj_iff.mp he'))
  refine ⟨place, (Fintype.bijective_iff_injective_and_card place).mpr ⟨hinj, by simp⟩, turns,
    ?_, ?_⟩
  · rintro y x ⟨x', hx'⟩ hxx'
    simp only at hxx'
    subst hxx'
    have hx1 : (x : ℕ) + 1 < T.length := hx'.trans_eq hlen
    have hm := List.isChain_iff_getElem.mp hch x hx1
    simp only [Matches, tileOf, List.getD_eq_getElem _ _ (hrec' x (hx x)).1,
      List.getD_eq_getElem _ _ (hrec' _ hx1).1, rightColor_eq (hrec' x (hx x)).2,
      leftColor_eq (hrec' _ hx1).2] at hm
    exact hm
  · rintro ⟨y, hy⟩ ⟨y', hy'⟩ x hyy'
    simp only [strip] at hy hy' hyy'
    omega

/-- The certificate of an assembly: the record of cell `x` holds its tile number and its number of
quarter turns. -/
private def certificateOf {n : ℕ} (place : Fin 1 × Fin n → Fin n)
    (turns : Fin 1 × Fin n → Fin 4) : List (ℕ × ℕ) :=
  List.ofFn fun x : Fin n => ((place (0, x) : ℕ), (turns (0, x) : ℕ))

/-- **Completeness.** An assembly of the tiles of a nonempty instance passes its certificate. -/
private theorem check_complete {i : OneByNEdgeMatchingPuzzleInstance} (hw : WellFormed i)
    {place : Fin 1 × Fin i.length → Fin i.length} (hinj : Function.Injective place)
    {turns : Fin 1 × Fin i.length → Fin 4}
    (hh : ∀ (y : Fin 1) (x x' : Fin i.length), (x' : ℕ) = (x : ℕ) + 1 →
      (placed (strip i) place turns (y, x)).2.1 = (placed (strip i) place turns (y, x')).2.2.2) :
    check i (certificateOf place turns) = true := by
  have hlen : (certificateOf place turns).length = i.length := List.length_ofFn
  have hpos : 0 < i.length := List.length_pos_iff.mpr hw
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨hlen.symm, fun p hp => ?_⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := List.mem_ofFn.mp hp
    rw [← hx]
    simp [recOk]
  · rw [certificateOf, List.map_ofFn]
    refine List.nodup_ofFn.mpr fun a b h => ?_
    have := hinj (Fin.ext (by simpa using h) : place (0, a) = place (0, b))
    simpa using congrArg Prod.snd this
  · rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨_, List.getElem_mem (hlen ▸ hpos)⟩
  · rw [List.isChain_iff_getElem]
    intro x hx
    rw [hlen] at hx
    simp only [certificateOf, List.getElem_ofFn, Matches, tileOf,
      List.getD_eq_getElem _ _ (place _).isLt, rightColor_eq (turns _).isLt,
      leftColor_eq (turns _).isLt]
    exact hh 0 ⟨x, by omega⟩ ⟨x + 1, hx⟩ rfl

/-! ### Polynomial-time verification -/

private theorem polyCheck :
    PolyRaw (fun p : OneByNEdgeMatchingPuzzleInstance × List (ℕ × ℕ) => check p.1 p.2) := by
  have hnd (l : List ℕ) : decide l.Nodup = decide (l.dedup = l) :=
    decide_eq_decide.mpr List.dedup_eq_self.symm
  have hchain (i : OneByNEdgeMatchingPuzzleInstance) (T : List (ℕ × ℕ)) :
      decide (T.IsChain (Matches i)) = (T.zip T.tail).all fun p => decide (Matches i p.1 p.2) := by
    induction T with
    | nil => rfl
    | cons r T ih =>
      cases T with
      | nil => rfl
      | cons s T =>
        simp only [List.isChain_cons_cons, Bool.decide_and, ih, List.tail_cons, List.zip_cons_cons,
          List.all_cons]
  have hadj : PolyRaw (fun p : OneByNEdgeMatchingPuzzleInstance × List (ℕ × ℕ) =>
      p.2.zip p.2.tail) :=
    (PolyRaw.snd.pair (PolyRaw.snd.comp PolyRaw.tail)).comp PolyRaw.zip
  unfold check recOk
  simp only [hnd, hchain, Matches, tileOf, rightColor, leftColor]
  fun_prop

/-- For a strip of `n` tiles, assign each cell a tile index below `n` and a number of quarter
turns below `4`. The list built by `certificateOf` then encodes in at most `5 (|x| + 1)²` bits,
where `x` is the canonical instance encoding. -/
private theorem length_certificateOf_le {i : OneByNEdgeMatchingPuzzleInstance}
    (place : Fin 1 × Fin i.length → Fin i.length) (turns : Fin 1 × Fin i.length → Fin 4) :
    (bitEncode (certificateOf place turns)).length ≤ 5 * ((bitEncode i).length + 1) ^ 2 := by
  have hn := PolyRaw.length_le_encode_list i
  refine (PolyRaw.length_encode_list_le _ (2 * i.length + 3) ?_).trans ?_
  · intro r hr
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hr
    have hj : (place (0, y) : ℕ).size ≤ i.length :=
      Nat.size_le.mpr ((place (0, y)).isLt.trans Nat.lt_two_pow_self)
    have hk : (turns (0, y) : ℕ).size ≤ 2 := Nat.size_le.mpr (turns (0, y)).isLt
    simp only [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  · rw [certificateOf, List.length_ofFn]
    nlinarith

/-- **1 × n EDGE-MATCHING PUZZLE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem oneByNEdgeMatchingPuzzle_mem_NP :
    oneByNEdgeMatchingPuzzleDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have hc₂ := polyCanonical_prod hc hc
  have hd₂ := polyDecodable_prod hd hd
  refine mem_NP_of_polyRaw
    (polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hc hc₂)))
    (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd hd₂)))
    (polyCanonical_list hc₂) (polyDecodable_list hd₂) ?_ polyCheck @check_sound
    (Polynomial.C 5 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := OneByNEdgeMatchingPuzzleInstance) x <;>
      simp [oneByNEdgeMatchingPuzzleDec, hx]
  · rintro i ⟨hw, place, hbij, turns, hh, -⟩
    refine ⟨certificateOf place turns, check_complete hw hbij.1 hh, ?_⟩
    exact (length_certificateOf_le (i := i) place turns).trans (le_of_eq (by simp))

end MetaMathlibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzle
