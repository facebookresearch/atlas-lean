/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaxTwoSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MAXIMUM 2-SATISFIABILITY belongs to NP

A certificate is a pair `(T, M)`: a list `T` of the variables set to true and a list `M` of bits,
one per clause, marking the clauses it counts as satisfied. The check `check i (T, M)` asks that
the instance `(n, φ, K)` is well formed (every clause has at most two literals, each with a
variable below `n`), that `M` has one bit per clause of `φ`, that each marked clause has a literal
`(x, b)` with `x ∈ T` exactly when `b` is true, and that at least `K` bits of `M` are true.
Variables are only compared with the entries of `T`, never enumerated, so the certificate stays
short when `n` is large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance whose
  assignment `x ↦ (x < n ∧ x ∈ T)` satisfies the marked clauses, at least `K` of them; and a
  well-formed instance with an assignment satisfying at least `K` clauses passes the certificate
  of that assignment, which has at most `(|x| + 1)²` bits when a bit string `x` decodes to the
  instance (`length_certificateOf_le_of_decode`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyCheckRaw`, `polyVerify`);
  `checkRaw_eq` relates it to `check`. A clause has at most two literals exactly when `frameLt`
  finds the index `2` not below its number of literal frames. The finite-state scan `trueMarks`
  writes one empty frame for each bit `true` of `M`; with one more empty frame appended, `frameLt`
  tests whether `K` is below their number, that is, whether `K` is at most the number of bits
  `true`.
* `maxTwoSat_mem_NP`: MAXIMUM 2-SATISFIABILITY belongs to NP.

## Implementation notes

The proof follows the steps of `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`: the
decoded check with `check_sound` and `check_complete`, the raw check with `checkRaw_eq` and
`polyCheckRaw`, the certificate bound and the proof of `maxTwoSat_mem_NP` are written in the form
of its declarations (of `conjunctiveBooleanQuery_mem_NP` for the last one). The section of helpers
copied from other modules holds the declarations copied or closely adapted from private code of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP` and
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`, each with a note naming its
source. `trueMarks` is a framing scan of the same form as `emptyMarks` of
`CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxTwoSat

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (blocks blocks_nil blocks_frame polyBlocks
  polyAppend)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: the variables set to true, and one bit per clause marking the clauses counted
as satisfied. -/
private abbrev Certificate := List ℕ × List Bool

/-- A literal `(x, b)` holds when `x` occurs in `T` exactly when `b` is true. -/
private def literalHolds (T : List ℕ) (l : ℕ × Bool) : Bool :=
  T.contains l.1 == l.2

/-- A clause with mark `m` passes when `m` is false or one of its literals holds. -/
private def markedOk (T : List ℕ) (c : CNFClause) (m : Bool) : Bool :=
  !m || c.any (literalHolds T)

/-- The check of a certificate against a decoded instance. -/
private def check (i : MaxTwoSatInstance) (w : Certificate) : Bool :=
  i.2.1.all (fun c => decide (c.length ≤ 2) && c.all fun l => decide (l.1 < i.1)) &&
    (decide (i.2.1.length = w.2.length) && (i.2.1.zip w.2).all fun p => markedOk w.1 p.1 p.2) &&
    decide (i.2.2 ≤ w.2.count true)

/-- **Soundness.** A passing certificate gives a well-formed instance with an assignment that
satisfies at least `K` of its clauses. -/
private theorem check_sound {i : MaxTwoSatInstance} {w : Certificate} (h : check i w = true) :
    WellFormed i ∧ MaxTwoSatFeasible i := by
  obtain ⟨n, F, K⟩ := i
  obtain ⟨T, M⟩ := w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hwf, hlen, hmark⟩, hK⟩ := h
  refine ⟨hwf, List.ofFn fun x : Fin n => decide (x.val ∈ T), by simp,
    ((F.zip M).filter (·.2)).map Prod.fst, ?_, ?_, ?_⟩
  · have hs := (List.filter_sublist (p := fun q : CNFClause × Bool => q.2) (l := F.zip M)).map
      Prod.fst
    rwa [List.map_fst_zip hlen.le] at hs
  · have hcount : ((F.zip M).filter (·.2)).length = M.count true := by
      conv_rhs => rw [← List.map_snd_zip hlen.ge]
      rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
      simp [Function.comp_def]
    rw [List.length_map, hcount]
    exact hK
  · intro c hc
    simp only [List.mem_map, List.mem_filter] at hc
    obtain ⟨⟨c, m⟩, ⟨hp, hm⟩, rfl⟩ := hc
    dsimp only at hm ⊢
    have hok := hmark _ hp
    simp only [markedOk, hm, Bool.not_true, Bool.false_or, List.any_eq_true] at hok
    obtain ⟨l, hl, hlt⟩ := hok
    have hx : l.1 < n := (hwf c (List.of_mem_zip hp).1).2 l hl
    rw [CNFClause.satisfies_def]
    refine ⟨l, hl, ?_⟩
    simp only [literalHolds, beq_iff_eq] at hlt
    rw [← hlt, Bool.eq_iff_iff]
    simp [List.getD_eq_getElem?_getD, hx]

/-- The certificate of an assignment `v`: the variable of each literal occurrence of `φ` that `v`
sets to true (with repetitions), and for each clause of `φ` whether `v` satisfies it. -/
private def certificateOf (F : CNF) (v : ℕ → Bool) : Certificate :=
  ((F.flatten.filter fun l => v l.1).map Prod.fst, F.map fun c => c.any fun l => v l.1 == l.2)

private theorem mem_certificateOf {F : CNF} {v : ℕ → Bool} {x : ℕ} :
    x ∈ (certificateOf F v).1 ↔ (∃ l ∈ F.flatten, l.1 = x) ∧ v x = true := by
  simp only [certificateOf, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨l, ⟨hl, hv⟩, rfl⟩
    exact ⟨⟨l, hl, rfl⟩, hv⟩
  · rintro ⟨⟨l, hl, rfl⟩, hv⟩
    exact ⟨l, ⟨hl, hv⟩, rfl⟩

/-- **Completeness.** A well-formed instance with an assignment that satisfies the clauses of a
sublist of length at least `K` passes the certificate of that assignment. -/
private theorem check_complete {i : MaxTwoSatInstance} (hw : WellFormed i) {v : ℕ → Bool}
    {sub : CNF} (hsub : sub.Sublist i.2.1) (hK : i.2.2 ≤ sub.length)
    (hsat : ∀ c ∈ sub, CNFClause.Satisfies v c) : check i (certificateOf i.2.1 v) = true := by
  obtain ⟨n, F, K⟩ := i
  dsimp only at hsub hK ⊢
  have hT : ∀ c ∈ F, ∀ l ∈ c, literalHolds (certificateOf F v).1 l = (v l.1 == l.2) := by
    intro c hc l hl
    have hocc : ∃ l' ∈ F.flatten, l'.1 = l.1 := ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
    have hmem : (certificateOf F v).1.contains l.1 = v l.1 := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, mem_certificateOf]
      exact ⟨fun h => h.2, fun h => ⟨hocc, h⟩⟩
    simp only [literalHolds, hmem]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hw, by simp [certificateOf], ?_⟩, ?_⟩
  · intro p hp
    simp only [certificateOf, ← List.map_prod_left_eq_zip, List.mem_map] at hp
    obtain ⟨c, hc, rfl⟩ := hp
    by_cases hs : (c.any fun l => v l.1 == l.2) = true
    · have hc' : c.any (literalHolds (certificateOf F v).1) = true := by
        obtain ⟨l, hl, hl'⟩ := List.any_eq_true.mp hs
        exact List.any_eq_true.mpr ⟨l, hl, by rw [hT c hc l hl]; exact hl'⟩
      simp only [markedOk, hc', Bool.or_true]
    · simp only [markedOk, Bool.eq_false_iff.mpr hs, Bool.not_false, Bool.true_or]
  · have hfs : sub.Sublist (F.filter fun c => c.any fun l => v l.1 == l.2) := by
      have h := hsub.filter (fun c => c.any fun l => v l.1 == l.2)
      rwa [List.filter_eq_self.mpr fun c hc => by
        obtain ⟨l, hl, hl'⟩ := (CNFClause.satisfies_def.mp (hsat c hc))
        exact List.any_eq_true.mpr ⟨l, hl, by simpa using hl'⟩] at h
    have hcount : (F.map fun c => c.any fun l => v l.1 == l.2).count true =
        (F.filter fun c => c.any fun l => v l.1 == l.2).length := by
      rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
      simp [Function.comp_def]
    simp only [certificateOf, hcount]
    exact hK.trans hfs.length_le

/-! ### The check on raw bit strings -/

/-- A literal `l` whose variable is below `N`, read on `delimit N ++ l`. -/
private def literalOkRaw (N l : List Bool) : Bool :=
  decide (decodeNat (firstFrame l) < decodeNat N)

/-- A clause `c` with at most two literals, whose variables are below `N`, read on
`delimit N ++ c`. -/
private def clauseOkRaw (N c : List Bool) : Bool :=
  !frameLt (encodeNat 2) c && allF literalOkRaw N c

/-- A literal `l` that holds, read on `delimit T ++ l`. -/
private def literalHoldsRaw (T l : List Bool) : Bool :=
  anyF (fun x t => decide (decodeNat t = decodeNat x)) (firstFrame l) T ==
    (afterFrame l).headD false

/-- A clause `c` with mark `m`, read on `delimit T ++ delimit c ++ m`. -/
private def markedOkRaw (T c m : List Bool) : Bool :=
  !(m.headD false) || anyF literalHoldsRaw T c

/-- One empty frame for each complete frame whose last payload bit is `true`: on the encoding of a
list of bits, one empty frame for each bit `true`. -/
private def trueMarks : List Bool → List Bool :=
  blocks [] (fun _ => []) fun last => if last = some true then delimit [] else []

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF clauseOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    all2 markedOkRaw (firstFrame w) (firstFrame (afterFrame x)) (afterFrame w) &&
    frameLt (afterFrame (afterFrame x)) (trueMarks (afterFrame w) ++ delimit [])

/-! ### The raw check is polynomial-time -/

/-- **The raw check is polynomial-time**, uniformly in polynomial-time maps that give its two
arguments. -/
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hLit : IsPolyTime fun s => literalOkRaw (firstFrame s) (afterFrame s) :=
    polyNatLt (hA.comp hF) hF
  have hClause : IsPolyTime fun s => clauseOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (polyNotB (polyFrameLt
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (encodeNat 2)) hA))
      (polyAllF hLit hF hA)
  have hHolds : IsPolyTime fun s => literalHoldsRaw (firstFrame s) (afterFrame s) :=
    combine (· == ·)
      (polyAnyF (P := fun x t => decide (decodeNat t = decodeNat x)) (polyNatEq hA hF)
        (hA.comp hF) hF)
      (polyHead (hA.comp hA))
  have hMarked : IsPolyTime fun s => markedOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyHead (hA.comp hA))) (polyAnyF hHolds hF (hA.comp hF))
  have hMarks : IsPolyTime trueMarks := polyBlocks _ _ _
  have hN := hX.comp hF
  have hFs := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hT := hW.comp hF
  have hM := hW.comp hA
  have hwf := polyAllF hClause hN hFs
  have hmarked := polyAll2 hMarked hT hFs hM
  have hcount := polyFrameLt hK (polyAppend (hM.comp hMarks)
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (delimit [])))
  exact combine Bool.and (combine Bool.and hwf hmarked) hcount

/-! ### Helpers copied from other modules

Each declaration of this section is copied or closely adapted from private code of another module,
as its note says.
-/

/-- **The verifier.** The instance and the certificate decode, and the raw check passes. Adapted
from the private `verify` of `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaxTwoSatInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

-- Adapted from the private `verify_of_decode` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, stated with the raw check.
private theorem verify_of_decode {x w : List Bool} {i : MaxTwoSatInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = checkRaw x w := by
  simp [verify, hx, hw]

/-- **The verifier is polynomial-time.** Adapted from the private `polyVerify` of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. -/
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MaxTwoSatInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_bool))) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_bool)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

-- Copy of the private `size_decodeNat_le` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- A bit string that decodes as a list of bits is the encoding of that list. Its first steps are
-- those of the private `blocks_of_decode` of
-- `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`.
private theorem eq_bitEncode_of_decode {x : List Bool} {M : List Bool}
    (h : bitDecode (α := List Bool) x = some M) : x = bitEncode M := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some M at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hbs : bs = M.map bitEncode := by
    have hf := List.mapM_eq_some_iff_forall₂.mp hm
    clear hb hm h
    induction hf with
    | nil => rfl
    | cons hba _ ih => rw [bool_eq_of_decode hba, ih]; rfl
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, hbs]
  rfl

/-! ### The raw check reads the decoded instance -/

private theorem literalOkRaw_eq (N l : List Bool) {lit : ℕ × Bool}
    (hl : bitDecode l = some lit) : literalOkRaw N l = decide (lit.1 < decodeNat N) := by
  obtain ⟨x, b⟩ := lit
  obtain ⟨hx, -⟩ := decode_pair_fields hl
  simp only [literalOkRaw, Option.some.inj hx]

private theorem clauseOkRaw_eq (N c : List Bool) {cl : CNFClause}
    (hc : bitDecode c = some cl) :
    clauseOkRaw N c = (decide (cl.length ≤ 2) && cl.all fun l => decide (l.1 < decodeNat N)) := by
  rw [clauseOkRaw, frameLt_decode hc, decode_encodeNat,
    allF_decode hc fun l lit hl => literalOkRaw_eq N l hl]
  simp only [← decide_not, Nat.not_lt]

private theorem literalHoldsRaw_eq (Tw l : List Bool) {T : List ℕ} {lit : ℕ × Bool}
    (hT : bitDecode Tw = some T) (hl : bitDecode l = some lit) :
    literalHoldsRaw Tw l = literalHolds T lit := by
  obtain ⟨x, b⟩ := lit
  obtain ⟨hx, hb⟩ := decode_pair_fields hl
  simp only [literalHoldsRaw, literalHolds, bool_eq_of_decode hb, List.headD_cons]
  rw [anyF_decode hT (Q := fun v => v == x) fun t v ht => by
    simp only [Option.some.inj ht, Option.some.inj hx, beq_eq_decide], List.any_beq']

private theorem markedOkRaw_eq (Tw c m : List Bool) {T : List ℕ} {cl : CNFClause} {b : Bool}
    (hT : bitDecode Tw = some T) (hc : bitDecode c = some cl) (hm : bitDecode m = some b) :
    markedOkRaw Tw c m = markedOk T cl b := by
  simp only [markedOkRaw, markedOk, bool_eq_of_decode hm, List.headD_cons]
  rw [anyF_decode hc fun l lit hl => literalHoldsRaw_eq Tw l hT hl]

private theorem trueMarks_encode (M : List Bool) :
    trueMarks (bitEncode M) ++ delimit [] =
      bitEncode (List.replicate (M.count true + 1) ([] : List Bool)) := by
  induction M with
  | nil =>
    have h : trueMarks (bitEncode ([] : List Bool)) = [] := blocks_nil _ _ _
    rw [h]
    rfl
  | cons b M ih =>
    have he : trueMarks (bitEncode (b :: M)) =
        (if b then delimit [] else []) ++ trueMarks (bitEncode M) := by
      change trueMarks (delimit [b] ++ bitEncode M) = _
      cases b <;> simp [trueMarks, blocks_frame]
    rw [he, List.append_assoc, ih]
    cases b
    · simp
    · rw [List.count_cons_self, List.replicate_succ]
      rfl

private theorem frameLt_trueMarks {j x : List Bool} {M : List Bool}
    (h : bitDecode (α := List Bool) x = some M) :
    frameLt j (trueMarks x ++ delimit []) = decide (decodeNat j ≤ M.count true) := by
  rw [eq_bitEncode_of_decode h, trueMarks_encode, frameLt_decode (bitDecode_bitEncode _),
    List.length_replicate]
  simp

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MaxTwoSatInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, F, K⟩ := i
  obtain ⟨T, M⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hF, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hT, hM⟩ := decode_pair_fields hw
  simp only [checkRaw, check]
  rw [allF_decode hF fun c cl hc => clauseOkRaw_eq _ c hc,
    all2_decode hF hM fun c m cl b hc hm => markedOkRaw_eq _ c m hT hc hm,
    frameLt_trueMarks hM, Option.some.inj hN, Option.some.inj hK]

/-! ### The certificate is short -/

/-- **The certificate is short.** If a bit string `x` decodes to a well-formed instance, then the
certificate of any assignment for that instance is at most `(|x| + 1)²` bits long. -/
private theorem length_certificateOf_le_of_decode {x : List Bool} {i : MaxTwoSatInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (v : ℕ → Bool) :
    (bitEncode (certificateOf i.2.1 v)).length ≤ (x.length + 1) ^ 2 := by
  obtain ⟨n, F, K⟩ := i
  obtain ⟨Np, r, rfl, hNp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Fp, Kp, rfl, hFp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  have en : decodeNat Np = n := Option.some.inj hNp
  have hflat : F.flatten.length ≤ Fp.length := by
    rw [List.length_flatten]
    exact sum_le_of_decode List.length
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hFp
  have hFlen : F.length ≤ Fp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hFp
  have hTlen : (certificateOf F v).1.length ≤ Fp.length := by
    simp only [certificateOf, List.length_map]
    exact (List.length_filter_le _ _).trans hflat
  have hsize : ∀ a ∈ (certificateOf F v).1, a.size ≤ Np.length + 1 := by
    intro a ha
    obtain ⟨⟨l, hl, rfl⟩, -⟩ := mem_certificateOf.mp ha
    obtain ⟨c, hc, hlc⟩ := List.mem_flatten.mp hl
    exact (Nat.size_le_size ((hw c hc).2 l hlc).le).trans (en ▸ size_decodeNat_le Np)
  have hT := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ _ hsize
  have hM := length_bitEncode_bits (certificateOf F v).2
  have hMlen : (certificateOf F v).2.length = F.length := List.length_map _
  change (delimit (bitEncode (certificateOf F v).1) ++ bitEncode (certificateOf F v).2).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₁ : (certificateOf F v).1.length * (2 * (Np.length + 1) + 1) ≤
      Fp.length * (2 * Np.length + 3) := Nat.mul_le_mul hTlen (by omega)
  have h₂ : 2 * (Fp.length * (2 * Np.length + 3)) + 1 + 3 * Fp.length ≤
      (2 * Np.length + 1 + (2 * Fp.length + 1 + Kp.length) + 1) ^ 2 :=
    calc _ ≤ (2 * Np.length + 2 * Fp.length + 3) ^ 2 := by nlinarith
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 2
  linarith

/-- **MAXIMUM 2-SATISFIABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maxTwoSat_mem_NP :
    maxTwoSatDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨(Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaxTwoSatInstance) x with
  | none =>
    simp [maxTwoSatDec, hx, verify]
  | some i =>
    simp only [maxTwoSatDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, assign, -, sub, hsub, hK, hsat⟩
      refine ⟨bitEncode (certificateOf i.2.1 fun x => assign.getD x false), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hw _
      · rw [verify_of_decode hx (bitDecode_bitEncode _), checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hsub hK hsat
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_of_decode hx hw, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MaxTwoSat
