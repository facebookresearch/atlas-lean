/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaxTwoSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameChains
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.ListSlices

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
* `checkPoly`: the decoded checks use bounded quantifiers over clauses and literals. A synchronous
  loop checks each clause against its mark and rejects lists of unequal length. The length of the
  output of `FrameChains.trueMarks` is the number of marked clauses.
* `maxTwoSat_mem_NP`: MAXIMUM 2-SATISFIABILITY belongs to NP.

## Implementation notes

The decoded check, its soundness and completeness proofs and the certificate bound follow
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxTwoSat

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Logic.LegacyPL
open DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameChains
open Cslib.Complexity.PolyTimeKit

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

/-! ### Polynomial-time checks -/

private theorem clausePoly :
    Checks (fun z : List ℕ × CNFClause => z.2.any (literalHolds z.1) = true) := by
  have h : Reads (fun z : List ℕ × CNFClause => z) := Reads.self
  simp only [List.any_eq_true, literalHolds, beq_iff_eq]
  apply Checks.any h.snd
  have l : Reads (fun z : (List ℕ × CNFClause) × (ℕ × Bool) => z.2) := Reads.self.snd
  have hm := Checks.mem l.fst h.fst.lift
  have hb : Checks (fun z : (List ℕ × CNFClause) × (ℕ × Bool) => z.2.2 = true) := by
    obtain ⟨_, hp, he⟩ := l.snd
    exact ⟨_, polyHead hp, fun hd => by rw [bool_eq_of_decode (he hd), List.headD_cons]⟩
  simpa only [← List.contains_iff_mem, ← iff_iff_implies_and_implies, ← Bool.eq_iff_iff] using
    (hm.imp hb).and (hb.imp hm)

private theorem checkPoly : Checks (fun z : MaxTwoSatInstance × Certificate =>
    check z.1 z.2 = true) := by
  have h : Reads (fun z : MaxTwoSatInstance × Certificate => z) := Reads.self
  have hF := h.fst.snd.fst
  have hM := h.snd.snd
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  apply Checks.and
  · apply Checks.and
    · apply Checks.all hF
      apply Checks.and (Checks.lengthLe Reads.self.snd (Reads.const 2))
      apply Checks.all Reads.self.snd
      exact Checks.lt Reads.self.snd.fst h.fst.fst.lift.lift
    · obtain ⟨P, hp, he⟩ := Decoded.Tests.pair clausePoly
      obtain ⟨_, ht, et⟩ := h.snd.fst
      obtain ⟨_, hf, ef⟩ := hF
      obtain ⟨_, hm, em⟩ := hM
      let test := fun t c m : List Bool => !(m.headD false) || P (delimit t ++ c)
      have hp' : IsPolyTime fun s => test (firstFrame s) (firstFrame (afterFrame s))
          (afterFrame (afterFrame s)) :=
        polyOr
          (polyNotB (polyHead (polyAfterFrame.comp polyAfterFrame)))
          ((polyPack polyFirstFrame (polyAfterFrame.comp polyFirstFrame)).comp hp)
      refine ⟨_, polyAll2 (P := test) hp' ht hf hm, ?_⟩
      intro s z hd
      rw [all2_decode (Q := markedOk z.2.1) (ef hd) (em hd) fun c m a b hc hb => by
        simp only [test, markedOk, bool_eq_of_decode hb, List.headD_cons,
          Bool.eq_iff_iff.mpr (he (et hd) hc)]]
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  · have hc : Reads (fun z : MaxTwoSatInstance × Certificate => z.2.2.count true) := by
      obtain ⟨_, hm, em⟩ := hM
      refine ⟨_, (hm.comp isPolyTime_trueMarks).comp polyLengthBinary,
        fun hd => ?_⟩
      simp only [Function.comp_apply, trueMarks_of_bitDecode_bools (em hd), List.length_replicate]
      exact bitDecode_bitEncode _
    exact Decoded.Reads.le h.fst.snd.snd hc

/-! ### The certificate is short -/

/-- **The certificate is short.** If a bit string `x` decodes to a well-formed instance, then the
certificate of any assignment for that instance is at most `(|x| + 1)²` bits long. -/
private theorem length_certificateOf_le_of_decode {x : List Bool} {i : MaxTwoSatInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (v : ℕ → Bool) :
    (bitEncode (certificateOf i.2.1 v)).length ≤ (x.length + 1) ^ 2 := by
  obtain ⟨n, F, K⟩ := i
  obtain ⟨Np, r, rfl, hNp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Fp, Kp, rfl, hFp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
    show decodeNat Np = n from Option.some.inj hNp] at hn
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
    exact (Nat.size_le_size ((hw c hc).2 l hlc).le).trans hn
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
  have hi : PolyDecodable MaxTwoSatInstance := fun _ h => h.comp Decodable.isSome
  have hc : PolyDecodable Certificate := fun _ h => h.comp Decodable.isSome
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MaxTwoSatFeasible i)
    (check := fun i w => check i w = true) hi hc ((Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := MaxTwoSatInstance) x <;> simp [maxTwoSatDec, hx]
  · obtain ⟨hw, assign, -, sub, hsub, hK, hsat⟩ := hg
    exact ⟨certificateOf i.2.1 (fun j => assign.getD j false), check_complete hw hsub hK hsat,
      by simpa using length_certificateOf_le_of_decode hx hw (fun j => assign.getD j false)⟩

end MetaMathlibExt.Complexity.NPComplete.MaxTwoSat
