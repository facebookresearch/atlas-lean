/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharactersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MAXIMUM COMPATIBLE CHARACTER SET for binary characters belongs to NP

An instance is `(n, M, K)`: the number `n` of species, the columns `M₀, …, M_{m-1}` of the
character matrix, and the bound `K`. A certificate is a pair `(s, T)` of a number `s` and a list
`T` of column indices, the chosen characters. The check `check i (s, T)` asks that `n ≥ 2`, that
every column has `n` entries, that every entry of `T` is below `m`, that `T ++ [s]` is strictly
increasing (so `T` lists distinct indices), that `K ≤ |T|`, and that for all `t, u ∈ T` some pair
of states `(b, c)` occurs at no species in the columns `M_t` and `M_u`. The number `s` only closes
the comparison of `T` with its shift by one place; the certificate of a set of characters takes
`s = m`. Indices are only compared, never enumerated.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance in which the
  characters at the indices of `T` are at least `K` characters, no two of which show all four
  gametes; and a well-formed instance with such a set `S` of characters passes the certificate
  `(m, T)`, where `T` lists the indices of `S` in increasing order. On an encoding `x` that
  certificate has at most `2 (|x| + 1)²` bits (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  the raw check to `check`.
* `maximumCompatibleBinaryCharacters_mem_NP`: MAXIMUM COMPATIBLE CHARACTER SET for binary
  characters belongs to NP.

## Credits

The module follows the layout of `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`: a
check on decoded instances, its raw form read with the loops of `FrameLoop`, soundness,
completeness, the certificate bound and the final proof. The section of helpers adapted from other
modules holds `verify`, `verify_of_decode` and `polyVerify`, adapted from the private
declarations of the same names there, and the proof of `maximumCompatibleBinaryCharacters_mem_NP`
is adapted from the proof of `conjunctiveBooleanQuery_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharacters

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Bioinformatics.Phylogenetics.Splits (FourGametes)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: a number above the chosen column indices, and the list of those indices. -/
private abbrev Certificate := ℕ × List ℕ

/-- The columns `u` and `v` have equal lengths, and the pair of states `(b, c)` occurs at no
position. -/
private def gameteFree (b c : Bool) (u v : List Bool) : Bool :=
  decide (u.length = v.length) && (u.zip v).all fun p => !((p.1 == b) && (p.2 == c))

/-- The columns `u` and `v` have equal lengths and avoid one of the four gametes. -/
private def compatible (u v : List Bool) : Bool :=
  gameteFree false false u v || gameteFree false true u v || gameteFree true false u v ||
    gameteFree true true u v

/-- `T ++ [s]` is strictly increasing, written as a comparison of `T` with its shift by one
place. -/
private def increasing (s : ℕ) (T : List ℕ) : Bool :=
  decide (T.length = (T ++ [s]).tail.length) &&
    (T.zip (T ++ [s]).tail).all fun p => decide (p.1 < p.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : MaximumCompatibleBinaryCharactersInstance) (w : Certificate) : Bool :=
  decide (1 < i.1) && i.2.1.all (fun col => decide (col.length = i.1)) &&
    w.2.all (fun t => decide (t < i.2.1.length)) && increasing w.1 w.2 &&
    decide (i.2.2 < w.2.length + 1) &&
    w.2.all fun t => w.2.all fun u => compatible (i.2.1.getD t []) (i.2.1.getD u [])

private theorem increasing_iff (s : ℕ) (T : List ℕ) :
    increasing s T = true ↔ (T ++ [s]).IsChain (· < ·) := by
  rw [List.isChain_iff_forall₂, List.dropLast_concat, List.forall₂_iff_zip]
  simp [increasing, List.all_eq_true]

private theorem gameteFree_iff {n : ℕ} {u v : List Bool} (hu : u.length = n)
    (hv : v.length = n) (b c : Bool) :
    gameteFree b c u v = true ↔ ∀ x : Fin n, ¬(u.getD x false = b ∧ v.getD x false = c) := by
  subst hu
  simp only [gameteFree, hv, decide_true, Bool.true_and, List.all_eq_true,
    List.forall_mem_iff_getElem, List.length_zip, Nat.min_self, List.getElem_zip,
    Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Fin.forall_iff]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (hv ▸ hk)]
  tauto

private theorem compatible_iff {n : ℕ} {u v : List Bool} (hu : u.length = n)
    (hv : v.length = n) :
    compatible u v = true ↔
      ¬ FourGametes (fun x : Fin n => u.getD x false) (fun x => v.getD x false) := by
  simp only [compatible, Bool.or_eq_true, gameteFree_iff hu hv, FourGametes, not_forall,
    not_exists, Bool.exists_bool, or_assoc]

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : MaximumCompatibleBinaryCharactersInstance} {w : Certificate}
    (h : check i w = true) : WellFormed i ∧ MaximumCompatibleBinaryCharactersFeasible i := by
  obtain ⟨n, cols, K⟩ := i
  obtain ⟨s, T⟩ := w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn, hcols⟩, hT⟩, hinc⟩, hK⟩, hpair⟩ := h
  have hnodup : T.Nodup :=
    (List.pairwise_append.mp ((increasing_iff s T).mp hinc).pairwise).1.imp Nat.ne_of_lt
  refine ⟨⟨by omega, hcols⟩, Finset.univ.filter fun j : Fin cols.length => (j : ℕ) ∈ T, ?_, ?_⟩
  · have hmap : (Finset.univ.filter fun j : Fin cols.length => (j : ℕ) ∈ T).map
        Fin.valEmbedding = T.toFinset := by
      ext t
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, List.mem_toFinset]
      exact ⟨fun ⟨j, hj, e⟩ => e ▸ hj, fun ht => ⟨⟨t, hT t ht⟩, ht, rfl⟩⟩
    rw [← Finset.card_map, hmap, List.toFinset_card_of_nodup hnodup]
    dsimp only
    omega
  · intro j hj k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
    have hc := hpair j hj k hk
    rw [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ k.isLt] at hc
    exact (compatible_iff (hcols _ (List.getElem_mem _)) (hcols _ (List.getElem_mem _))).mp hc

/-- The certificate of a set of characters: the number of characters, and the indices of the set in
increasing order. -/
private def certificateOf {m : ℕ} (S : Finset (Fin m)) : Certificate :=
  (m, (S.map Fin.valEmbedding).sort)

private theorem mem_certificateOf {m : ℕ} {S : Finset (Fin m)} {t : ℕ} :
    t ∈ (certificateOf S).2 ↔ ∃ j ∈ S, (j : ℕ) = t := by
  simp [certificateOf]

/-- **Completeness.** A well-formed instance with a set of at least `K` pairwise compatible
characters passes the certificate of that set. -/
private theorem check_complete {i : MaximumCompatibleBinaryCharactersInstance} (hw : WellFormed i)
    {S : Finset (Character i)} (hK : i.2.2 ≤ S.card)
    (hS : ∀ j ∈ S, ∀ k ∈ S, ¬ FourGametes (character i j) (character i k)) :
    check i (certificateOf S) = true := by
  obtain ⟨n, cols, K⟩ := i
  obtain ⟨hn, hcols⟩ := hw
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨by omega, hcols⟩, fun t ht => ?_⟩, ?_⟩, ?_⟩, fun t ht u hu => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_certificateOf.mp ht
    exact j.isLt
  · rw [increasing_iff]
    refine List.Pairwise.isChain (List.pairwise_append.mpr ⟨List.sortedLT_iff_pairwise.mp
      (Finset.sortedLT_sort _), List.pairwise_singleton _ _, fun a ha b hb => ?_⟩)
    obtain ⟨j, -, rfl⟩ := mem_certificateOf.mp ha
    rw [List.mem_singleton.mp hb]
    exact j.isLt
  · have hK' : K ≤ S.card := hK
    simp only [certificateOf, Finset.length_sort, Finset.card_map]
    omega
  · obtain ⟨j, hj, rfl⟩ := mem_certificateOf.mp ht
    obtain ⟨k, hk, rfl⟩ := mem_certificateOf.mp hu
    rw [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ k.isLt]
    exact (compatible_iff (hcols _ (List.getElem_mem _)) (hcols _ (List.getElem_mem _))).mpr
      (hS j hj k hk)

/-- **The certificate is short.** On an encoding `x`, the certificate of a set of characters has at
most `2 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : MaximumCompatibleBinaryCharactersInstance} (hx : bitDecode x = some i)
    (S : Finset (Character i)) :
    (bitEncode (certificateOf S)).length ≤ 2 * (x.length + 1) ^ 2 := by
  obtain ⟨n, cols, K⟩ := i
  have hm : cols.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hT : (bitEncode (S.map Fin.valEmbedding).sort).length ≤
      cols.length * (2 * cols.length + 1) :=
    Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ _
      (by simpa using Finset.card_le_univ S)
      (fun a ha => by
        obtain ⟨j, -, rfl⟩ := mem_certificateOf.mp ha
        exact j.isLt)
  have hs : (bitEncode cols.length).length ≤ cols.length := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have he : bitEncode (certificateOf S) =
      delimit (bitEncode cols.length) ++ bitEncode (S.map Fin.valEmbedding).sort := rfl
  rw [he, List.length_append, length_delimit]
  nlinarith

/-! ### The check on raw bit strings -/

/-- A pair of states `(u, v)` other than the gamete `g = (b, c)`, read on
`delimit g ++ delimit u ++ v`. -/
private def avoidsRaw (g u v : List Bool) : Bool :=
  !((u.headD false == g.headD false) && (v.headD false == g.tail.headD false))

/-- Columns `u` and `v` with equal lengths that avoid one of the four gametes. -/
private def compatibleRaw (u v : List Bool) : Bool :=
  all2 avoidsRaw [false, false] u v || all2 avoidsRaw [false, true] u v ||
    all2 avoidsRaw [true, false] u v || all2 avoidsRaw [true, true] u v

/-- A column `a` compatible with the column at the index `u`, read on
`delimit (delimit a ++ C) ++ u` for the columns `C`. -/
private def compatibleAtRaw (d u : List Bool) : Bool :=
  compatibleRaw (firstFrame d) (frameAt u (afterFrame d))

/-- The column at the index `t` compatible with the columns at every index of `T`, read on
`delimit (delimit C ++ T) ++ t` for the columns `C`. -/
private def rowRaw (c t : List Bool) : Bool :=
  allF compatibleAtRaw (delimit (frameAt t (firstFrame c)) ++ firstFrame c) (afterFrame c)

/-- Two binary numbers `a < b`, read on `delimit c ++ delimit a ++ b`. -/
private def ltRaw (_ a b : List Bool) : Bool :=
  decide (decodeNat a < decodeNat b)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat [true] < decodeNat (firstFrame x)) &&
    allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) &&
    allF (fun C t => frameLt t C) (firstFrame (afterFrame x)) (afterFrame w) &&
    all2 ltRaw [] (afterFrame w) (afterFrame (afterFrame w ++ delimit (firstFrame w))) &&
    frameLt (afterFrame (afterFrame x)) (delimit [] ++ afterFrame w) &&
    allF rowRaw (delimit (firstFrame (afterFrame x)) ++ afterFrame w) (afterFrame w)

/-! ### The raw check reads the decoded instance -/

private theorem avoidsRaw_eq {u v : List Bool} {x y : Bool} (b c : Bool)
    (hu : bitDecode (α := Bool) u = some x) (hv : bitDecode (α := Bool) v = some y) :
    avoidsRaw [b, c] u v = !((x == b) && (y == c)) := by
  rw [bool_eq_of_decode hu, bool_eq_of_decode hv]
  rfl

private theorem compatibleRaw_eq {u v : List Bool} {us vs : List Bool}
    (hu : bitDecode (α := List Bool) u = some us) (hv : bitDecode (α := List Bool) v = some vs) :
    compatibleRaw u v = compatible us vs := by
  simp only [compatibleRaw, compatible, gameteFree]
  rw [all2_decode hu hv fun _ _ _ _ ha hb => avoidsRaw_eq false false ha hb,
    all2_decode hu hv fun _ _ _ _ ha hb => avoidsRaw_eq false true ha hb,
    all2_decode hu hv fun _ _ _ _ ha hb => avoidsRaw_eq true false ha hb,
    all2_decode hu hv fun _ _ _ _ ha hb => avoidsRaw_eq true true ha hb]

/-- The column at a binary index, and the empty column past the last one. -/
private theorem decode_frameAt {C : List Bool} {cols : List (List Bool)}
    (hC : bitDecode (α := List (List Bool)) C = some cols) (t : List Bool) :
    bitDecode (α := List Bool) (frameAt t C) = some (cols.getD (decodeNat t) []) := by
  by_cases ht : decodeNat t < cols.length
  · rw [frameAt_decode hC ht, List.getD_eq_getElem _ _ ht]
  · have hlt := frameLt_decode hC t
    rw [List.getD_eq_default _ _ (by omega)]
    unfold frameLt at hlt
    unfold frameAt
    cases hb : undelimitBlocks C with
    | none => rfl
    | some bs =>
      simp only [hb, decide_eq_decide] at hlt
      have hbs : ¬decodeNat t < bs.length := fun h => ht (hlt.mp h)
      change bitDecode (α := List Bool) (bs.getD (decodeNat t) []) = some []
      rw [List.getD_eq_default _ _ (by omega)]
      rfl

/-- Shifting a decoded list of numbers by one place, after appending `s`. -/
private theorem decode_shift {T : List Bool} {ts : List ℕ}
    (hT : bitDecode (α := List ℕ) T = some ts) (s : List Bool) :
    bitDecode (α := List ℕ) (afterFrame (T ++ delimit s)) = some (ts ++ [decodeNat s]).tail := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hT ⊢
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hT
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  cases bs with
  | nil =>
    have h : afterFrame (delimit s) = [] := by
      simpa using afterFrame_delimit s []
    simp only [List.map_nil, List.flatten_nil, List.nil_append, h]
    rfl
  | cons b bs =>
    have h : ((b :: bs).map delimit).flatten ++ delimit s =
        delimit b ++ ((bs ++ [s]).map delimit).flatten := by
      simp
    rw [h, afterFrame_delimit, undelimitBlocks_flatten_delimit]
    simp

private theorem frameLt_count (k : List Bool) {T : List Bool} {ts : List ℕ}
    (hT : bitDecode (α := List ℕ) T = some ts) :
    frameLt k (delimit [] ++ T) = decide (decodeNat k < ts.length + 1) := by
  have h : bitDecode (α := List ℕ) (delimit [] ++ T) = some (0 :: ts) := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hT]
    rfl
  rw [frameLt_decode h]
  rfl

private theorem rowRaw_eq {C T : List Bool} {cols : List (List Bool)} {ts : List ℕ}
    (hC : bitDecode (α := List (List Bool)) C = some cols)
    (hT : bitDecode (α := List ℕ) T = some ts) (t : List Bool) :
    rowRaw (delimit C ++ T) t =
      ts.all fun u => compatible (cols.getD (decodeNat t) []) (cols.getD u []) := by
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit]
  rw [allF_decode hT]
  intro u v hu
  simp only [compatibleAtRaw, firstFrame_delimit, afterFrame_delimit]
  rw [compatibleRaw_eq (decode_frameAt hC t) (decode_frameAt hC u), Option.some.inj hu]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MaximumCompatibleBinaryCharactersInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, cols, K⟩ := i
  obtain ⟨s, ts⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hs, hT⟩ := decode_pair_fields hw
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have es : decodeNat (firstFrame w) = s := Option.some.inj hs
  simp only [checkRaw, check]
  rw [allF_decode hC (Q := fun col => decide (col.length = n)) fun b col hb => by
      rw [frameCountEq_decode hb, en],
    allF_decode hT (Q := fun t => decide (t < cols.length)) fun b t hb => by
      rw [frameLt_decode hC, Option.some.inj hb],
    all2_decode hT (decode_shift hT _) (Q := fun a b => decide (a < b))
      fun _ _ _ _ ha hb => by rw [ltRaw, Option.some.inj ha, Option.some.inj hb],
    frameLt_count _ hT,
    allF_decode hT (Q := fun t => ts.all fun u => compatible (cols.getD t []) (cols.getD u []))
      fun b t hb => by rw [rowRaw_eq hC hT, Option.some.inj hb],
    en, eK, es]
  rfl

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hAvoid : IsPolyTime fun s => avoidsRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNotB (combine Bool.and (combine (· == ·) (polyHead (hA.comp hF)) (polyHead hF))
      (combine (· == ·) (polyHead (hA.comp hA)) (polyHead (hF.comp polyTail))))
  have hCompat {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => compatibleRaw (a s) (b s) :=
    combine Bool.or (combine Bool.or (combine Bool.or
      (polyAll2 hAvoid (polyConst _) ha hb) (polyAll2 hAvoid (polyConst _) ha hb))
      (polyAll2 hAvoid (polyConst _) ha hb)) (polyAll2 hAvoid (polyConst _) ha hb)
  have hAt : IsPolyTime fun s => compatibleAtRaw (firstFrame s) (afterFrame s) :=
    hCompat (hF.comp hF) (polyFrameAt hA (hF.comp hA))
  have hRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hAt (polyPack (polyFrameAt hA (hF.comp hF)) (hF.comp hF)) (hF.comp hA)
  have hLt : IsPolyTime fun s => ltRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hN := hX.comp hF
  have hC := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hs := hW.comp hF
  have hT := hW.comp hA
  have h₁ := polyNatLt (polyConst [true]) hN
  have h₂ := polyAllF (polyFrameCountEq hF hA) hN hC
  have h₃ := polyAllF (P := fun C t => frameLt t C) (polyFrameLt hA hF) hC hT
  have h₄ := polyAll2 hLt (polyConst []) hT ((polyAppend hT (hs.comp polyDelimit)).comp hA)
  have h₅ := polyFrameLt hK (polyPack (polyConst []) hT)
  have h₆ := polyAllF hRow (polyPack hC hT) hT
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and h₁ h₂) h₃) h₄) h₅) h₆

/-! ### Helpers adapted from other modules

Each declaration of this section is adapted from the private declaration of the same name in
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. -/

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaximumCompatibleBinaryCharactersInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

-- Adapted from the private `verify_of_decode` of `ConjunctiveBooleanQueryMemNP`.
private theorem verify_of_decode {x w : List Bool} {i : MaximumCompatibleBinaryCharactersInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MaximumCompatibleBinaryCharactersInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-- **MAXIMUM COMPATIBLE CHARACTER SET for binary characters belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumCompatibleBinaryCharacters_mem_NP :
    maximumCompatibleBinaryCharactersDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 2 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaximumCompatibleBinaryCharactersInstance) x with
  | none =>
    simp [maximumCompatibleBinaryCharactersDec, hx, verify]
  | some i =>
    simp only [maximumCompatibleBinaryCharactersDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hK, hS⟩
      refine ⟨bitEncode (certificateOf S), ?_, ?_⟩
      · simpa using length_certificateOf_le hx S
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hK hS
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharacters
