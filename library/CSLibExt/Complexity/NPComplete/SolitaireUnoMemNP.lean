/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SolitaireUnoDefs
public import CSLibExt.Computability.Complexity.Defs
import Batteries.Data.List.Perm
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SOLITAIRE UNO belongs to NP

The certificate lists the positions of the cards in playing order, each in canonical binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SolitaireUno

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP (polyListEq)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode normalizeNat_encodeNat)

/-! ### The verifier -/

/-- The card `e` has its color in `1, …, c` and its number in `1, …, b`, where `c` and `b` are the
first two fields of the instance word `x`. -/
private def cardInRange (x e : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame e)) &&
    !decide (decodeNat (firstFrame x) < decodeNat (firstFrame e)) &&
    decide (decodeNat [] < decodeNat (afterFrame e)) &&
    !decide (decodeNat (firstFrame (afterFrame x)) < decodeNat (afterFrame e))

/-- The position `a` is in canonical binary and is below the number of cards of `D`. -/
private def position (D a : List Bool) : Bool :=
  decide (normalizeNat a = a) && frameLt a D

/-- The cards of `D` at the positions `a` and `b` share their color or their number. A position `b`
that is not in canonical binary ends the order. -/
private def plays (D a b : List Bool) : Bool :=
  !decide (normalizeNat b = b) ||
    (decide (decodeNat (firstFrame (frameAt a D)) = decodeNat (firstFrame (frameAt b D))) ||
      decide (decodeNat (afterFrame (frameAt a D)) = decodeNat (afterFrame (frameAt b D))))

/-- The test on an instance word `x` and a certificate word `w`: the cards are in range, the
positions of `w` are distinct canonical positions, one for each card, and consecutive cards of the
order match. -/
private def playable (x w : List Bool) : Bool :=
  allF cardInRange x (afterFrame (afterFrame x)) &&
    allF position (afterFrame (afterFrame x)) w &&
    all2 (fun _ _ _ => true) [] w (afterFrame (afterFrame x)) &&
    FrameCount.countCheck false w [true, true] &&
    (w.isEmpty || all2 plays (afterFrame (afterFrame x)) w (afterFrame w ++ delimit [false]))

/-- Reject undecodable instances before testing the certificate. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SolitaireUnoInstance) q.1).isSome && playable q.1 q.2

/-! ### Correctness on canonical certificates -/

private theorem positions_iff {D : List Bool} {C : List (ℕ × ℕ)}
    (hD : bitDecode (α := List (ℕ × ℕ)) D = some C) (p : List ℕ) :
    allF position D (bitEncode p) = true ↔ ∀ n ∈ p, n < C.length := by
  have he : bitEncode p = ((p.map encodeNat).map delimit).flatten := rfl
  simp only [allF, he, undelimitBlocks_flatten_delimit]
  simp [position, normalizeNat_encodeNat, frameLt_decode hD]

private theorem countCheck_iff (p : List ℕ) :
    FrameCount.countCheck false (bitEncode p) [true, true] = true ↔ p.Nodup := by
  have he : bitEncode p = ((p.map encodeNat).map delimit).flatten := rfl
  rw [← List.nodup_map_iff (f := encodeNat) (Function.LeftInverse.injective decode_encodeNat),
    List.nodup_iff_count_le_one]
  simp only [FrameCount.countCheck, he, undelimitBlocks_flatten_delimit, List.all_eq_true,
    List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
  constructor
  · intro h s
    by_cases hs : s ∈ p.map encodeNat
    · exact Nat.lt_succ_iff.mp (h s hs)
    · rw [List.count_eq_zero.mpr hs]
      omega
  · exact fun h s _ => Nat.lt_succ_of_le (h s)

private theorem plays_iff {D : List Bool} {C : List (ℕ × ℕ)}
    (hD : bitDecode (α := List (ℕ × ℕ)) D = some C) :
    ∀ p : List ℕ, (∀ n ∈ p, n < C.length) →
      ((((p.map encodeNat).zip ((p.map encodeNat).tail ++ [[false]])).all
          fun q => plays D q.1 q.2) = true ↔
        (p.map fun j => C.getD j (0, 0)).IsChain fun t t' => t'.1 = t.1 ∨ t'.2 = t.2) := by
  have field (n : ℕ) (hn : n < C.length) :
      decodeNat (firstFrame (frameAt (encodeNat n) D)) = (C.getD n (0, 0)).1 ∧
        decodeNat (afterFrame (frameAt (encodeNat n) D)) = (C.getD n (0, 0)).2 := by
    have h := frameAt_decode hD (j := encodeNat n) (by simpa using hn)
    simp only [decode_encodeNat] at h
    have h' : bitDecode (frameAt (encodeNat n) D) = some (C[n].1, C[n].2) := h
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h'
    rw [List.getD_eq_getElem _ _ hn]
    exact ⟨Option.some.inj h₁, Option.some.inj h₂⟩
  have hs : normalizeNat [false] ≠ [false] := by decide
  intro p hp
  induction p with
  | nil => simp
  | cons n p ih =>
    cases p with
    | nil => simp [plays, hs]
    | cons m p =>
      have hn := hp n (by simp)
      have hm := hp m (by simp)
      specialize ih fun k hk => hp k (List.mem_cons_of_mem _ hk)
      obtain ⟨hn₁, hn₂⟩ := field n hn
      obtain ⟨hm₁, hm₂⟩ := field m hm
      simp only [List.map_cons, List.tail_cons, List.cons_append, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true, List.isChain_cons_cons] at ih ⊢
      rw [ih]
      refine and_congr_left fun _ => ?_
      simp only [plays, normalizeNat_encodeNat, decide_true, Bool.not_true, Bool.false_or,
        Bool.or_eq_true, decide_eq_true_eq, hn₁, hn₂, hm₁, hm₂]
      exact or_congr eq_comm eq_comm

private theorem playable_iff {x : List Bool} {c b : ℕ} {C : List (ℕ × ℕ)}
    (hx : bitDecode (α := SolitaireUnoInstance) x = some (c, b, C)) (p : List ℕ) :
    playable x (bitEncode p) = true ↔ WellFormed (c, b, C) ∧ (∀ n ∈ p, n < C.length) ∧
      p.length = C.length ∧ p.Nodup ∧
        (p.map fun j => C.getD j (0, 0)).IsChain fun t t' => t'.1 = t.1 ∨ t'.2 = t.2 := by
  obtain ⟨hc, hrest⟩ := decode_pair_fields hx
  obtain ⟨hb, hC⟩ := decode_pair_fields hrest
  have hcards : allF cardInRange x (afterFrame (afterFrame x)) =
      C.all fun t => decide (1 ≤ t.1 ∧ t.1 ≤ c ∧ 1 ≤ t.2 ∧ t.2 ≤ b) := by
    refine allF_decode hC fun e t he => ?_
    obtain ⟨u, v⟩ := t
    obtain ⟨hu, hv⟩ := decode_pair_fields he
    have h0 : decodeNat [] = 0 := rfl
    rw [Bool.eq_iff_iff]
    simp only [cardInRange, Option.some.inj hc, Option.some.inj hb, Option.some.inj hu,
      Option.some.inj hv, h0, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt]
    omega
  have hcount : all2 (fun _ _ _ => true) [] (bitEncode p) (afterFrame (afterFrame x)) =
      decide (p.length = C.length) := by
    rw [all2_decode (Q := fun _ _ => true) (bitDecode_bitEncode p) hC
      fun _ _ _ _ _ _ => rfl]
    simp
  have hchain (hp : ∀ n ∈ p, n < C.length) :
      ((bitEncode p).isEmpty || all2 plays (afterFrame (afterFrame x)) (bitEncode p)
          (afterFrame (bitEncode p) ++ delimit [false])) = true ↔
        (p.map fun j => C.getD j (0, 0)).IsChain fun t t' => t'.1 = t.1 ∨ t'.2 = t.2 := by
    cases p with
    | nil => simp [show bitEncode ([] : List ℕ) = [] from rfl]
    | cons n p =>
      have he : bitEncode (n :: p) =
          delimit (encodeNat n) ++ ((p.map encodeNat).map delimit).flatten := rfl
      have hs : ((p.map encodeNat).map delimit).flatten ++ delimit [false] =
          ((p.map encodeNat ++ [[false]]).map delimit).flatten := by simp
      rw [← plays_iff hC (n :: p) hp, he, afterFrame_delimit, hs]
      have he' : delimit (encodeNat n) ++ ((p.map encodeNat).map delimit).flatten =
          (((n :: p).map encodeNat).map delimit).flatten := rfl
      have hne : delimit (encodeNat n) ≠ [] := by cases encodeNat n <;> simp [delimit]
      rw [he', all2_frames]
      simp [hne]
  have hwf : WellFormed (c, b, C) ↔
      (C.all fun t => decide (1 ≤ t.1 ∧ t.1 ≤ c ∧ 1 ≤ t.2 ∧ t.2 ≤ b)) = true := by
    simp [wellFormed_iff]
  simp only [playable, Bool.and_eq_true, hcards, hcount, positions_iff hC, countCheck_iff,
    decide_eq_true_eq, ← hwf]
  constructor
  · rintro ⟨⟨⟨⟨hw, hp⟩, hl⟩, hd⟩, hch⟩
    exact ⟨hw, hp, hl, hd, (hchain hp).mp hch⟩
  · rintro ⟨hw, hp, hl, hd, hch⟩
    exact ⟨⟨⟨⟨hw, hp⟩, hl⟩, hd⟩, (hchain hp).mpr hch⟩

/-- A certificate that passes the position test is the encoding of its list of positions. -/
private theorem exists_eq_bitEncode {D w : List Bool} (h : allF position D w = true) :
    ∃ p : List ℕ, w = bitEncode p := by
  unfold allF at h
  split at h
  · rename_i ps hps
    refine ⟨ps.map decodeNat, ?_⟩
    have hcanon : (ps.map decodeNat).map encodeNat = ps := by
      rw [List.map_map]
      refine (List.map_congr_left fun a ha => ?_).trans (List.map_id ps)
      have ha' := List.all_eq_true.mp h a ha
      simp only [position, Bool.and_eq_true, decide_eq_true_eq] at ha'
      rw [Function.comp_apply, ← normalizeNat_eq_encode_decode, ha'.1, id]
    rw [blocks_decode_sound hps]
    change _ = (((ps.map decodeNat).map encodeNat).map delimit).flatten
    rw [hcanon]
  · simp at h

/-! ### Certificates and playing orders -/

private theorem perm_of_positions {C : List (ℕ × ℕ)} {p : List ℕ} (hp : ∀ n ∈ p, n < C.length)
    (hl : p.length = C.length) (hd : p.Nodup) : (p.map fun j => C.getD j (0, 0)).Perm C := by
  have hr : p.Perm (List.range C.length) :=
    (List.subperm_of_subset hd fun n hn => List.mem_range.mpr (hp n hn)).perm_of_length_le
      (by simp [hl])
  have hC : (List.range C.length).map (fun j => C.getD j (0, 0)) = C := by
    refine List.ext_getElem (by simp) fun i _ h₂ => ?_
    simp [List.getElem?_eq_getElem h₂]
  have h := hr.map fun j => C.getD j (0, 0)
  rwa [hC] at h

private theorem exists_positions {C s : List (ℕ × ℕ)} (h : s.Perm C) :
    ∃ p : List ℕ, (∀ n ∈ p, n < C.length) ∧ p.length = C.length ∧ p.Nodup ∧
      p.map (fun j => C.getD j (0, 0)) = s := by
  refine ⟨List.ofFn fun i => (h.idxBij i : ℕ), ?_, by simp [h.length_eq], ?_, ?_⟩
  · rintro n hn
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
    exact (h.idxBij i).isLt
  · refine List.nodup_ofFn.mpr (Fin.val_injective.comp ?_)
    rw [← h.subperm_idxBij]
    exact h.subperm.idxInj_injective
  · refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (h.idxBij ⟨i, h₂⟩).isLt]
    exact h.getElem_idxBij_eq_getElem ⟨i, h₂⟩

/-! ### Polynomial time -/

private theorem polyPlayable {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => playable (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hD := (hX.comp A).comp A
  have hCard : IsPolyTime fun s => cardInRange (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt (polyConst []) (A.comp F))
      (polyNotB (polyNatLt (F.comp F) (A.comp F)))) (polyNatLt (polyConst []) (A.comp A)))
      (polyNotB (polyNatLt ((F.comp A).comp F) (A.comp A)))
  have N := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hPos : IsPolyTime fun s => position (firstFrame s) (afterFrame s) :=
    combine Bool.and ((polyPair (A.comp N) A).comp polyListEq) (polyFrameLt A F)
  have hTrue : IsPolyTime fun _ : List Bool => true := polyHead (polyConst [true])
  have hA := A.comp F
  have hB := A.comp A
  have hFA := polyFrameAt hA F
  have hFB := polyFrameAt hB F
  have hPlays : IsPolyTime fun s =>
      plays (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB ((polyPair (hB.comp N) hB).comp polyListEq))
      (combine Bool.or (polyNatEq (hFA.comp F) (hFB.comp F)) (polyNatEq (hFA.comp A) (hFB.comp A)))
  have hCount := (polyPair hW (polyConst [true, true])).comp
    (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF hCard hX hD) (polyAllF hPos hD hW)) (polyAll2 hTrue (polyConst []) hW hD)) hCount)
    (combine Bool.or (hW.comp polyIsEmpty)
      (polyAll2 hPlays hD hW (polyAppend (hW.comp A) (polyConst (delimit [false])))))

/-- **SOLITAIRE UNO belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem solitaireUno_mem_NP :
    solitaireUnoDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨(Polynomial.X + 1) * (2 * (Polynomial.X + 1) + 1), verify, ?_, fun x => ?_⟩
  · have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
    have decodable := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    refine polyFromRaw (combine Bool.and (decodable _ (polyFirstFrame.comp unframe))
      (polyPlayable (polyFirstFrame.comp unframe) (polyAfterFrame.comp unframe))) fun q => ?_
    have pair : bitEncode q = delimit (bitEncode q.1) ++ bitEncode q.2 := rfl
    simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, verify]
  cases hx : bitDecode (α := SolitaireUnoInstance) x with
  | none => simp [solitaireUnoDec_eq_true_iff, verify, hx]
  | some i =>
    obtain ⟨c, b, C⟩ := i
    have hC := (decode_pair_fields (decode_pair_fields hx).2).2
    have hk : C.length ≤ x.length :=
      (decoded_list_length_le hC).trans ((length_afterFrame_le _).trans (length_afterFrame_le _))
    simp only [solitaireUnoDec_eq_true_iff, hx, Option.some.injEq, exists_eq_left',
      solitaireUnoFeasible_iff]
    constructor
    · rintro ⟨hw, s, hs, hch⟩
      obtain ⟨p, hp, hl, hd, rfl⟩ := exists_positions hs
      refine ⟨bitEncode p, ?_, ?_⟩
      · have h := bounded_nat_list_encode_length_le p (x.length + 1) (by omega)
          fun n hn => by have := hp n hn; omega
        simpa using h
      · simp [verify, hx, (playable_iff hx p).mpr ⟨hw, hp, hl, hd, hch⟩]
    · rintro ⟨w, -, hv⟩
      have hv' : playable x w = true := by
        simpa only [verify, hx, Option.isSome_some, Bool.true_and] using hv
      have hpos : allF position (afterFrame (afterFrame x)) w = true := by
        simp only [playable, Bool.and_eq_true] at hv'
        exact hv'.1.1.1.2
      obtain ⟨p, rfl⟩ := exists_eq_bitEncode hpos
      obtain ⟨hw, hp, hl, hd, hch⟩ := (playable_iff hx p).mp hv'
      exact ⟨hw, _, perm_of_positions hp hl hd, hch⟩

end MetaMathlibExt.Complexity.NPComplete.SolitaireUno
