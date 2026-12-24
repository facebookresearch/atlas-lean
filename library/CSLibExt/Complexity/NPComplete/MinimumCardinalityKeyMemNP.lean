/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCardinalityKeyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Databases.ClosureCertificates
import Mathlib.Data.Finset.Sort

/-!
# MINIMUM CARDINALITY KEY belongs to NP

This module proves `minimumCardinalityKey_mem_NP`: the decision problem MINIMUM CARDINALITY KEY
belongs to NP.

A certificate lists the attributes `C` outside a key, with a rank for each, and the number `D` of
attributes of the key. The check `check i cert` asks that the instance is well formed, that the
attributes of `C` are distinct and below the number `a` of attributes, that each attribute `c` of
`C` is on the right side of a dependency whose left side holds only attributes outside `C` or
attributes of `C` of smaller rank than `c`, and that `|C| + D = a` and `D ≤ M`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a key
  of at most `M` attributes, and a well-formed instance with such a key passes the certificate of
  the key with the ranks of a ranking of its attribute closure
  (`Cslib.Databases.exists_attrClosure_rank`), which has at most `16 (|x| + 1)²` bits on an
  encoding `x` (`length_certificateOf_le`).
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyCheckRaw`). Distinctness is
  `MetaMathlibExt.Complexity.NPComplete.BanksWinner.nodupRaw`, which compares the attributes as
  numbers, and `|C| + D = a` is the SUBSET-SUM certificate check
  `Cslib.Complexity.Karp.SSVerify.ssCheck`.
* `minimumCardinalityKey_mem_NP`: MINIMUM CARDINALITY KEY belongs to NP.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCardinalityKey

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (scan polyScan polyPair polyAppend polyDelimit polyBlocks unframeBits unframeBits_encode)
open Cslib.Complexity.PolynomialEncoding.FrameMap
  (frameMap frameMap_frames polyFrameMap frameMarks frameMarks_frames)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)
open Cslib.Databases MetaMathlibExt.Complexity.NPComplete.ClosureCertificatesRaw
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem mem_attrs {n : ℕ} {l : List ℕ} {x : Fin n} : x ∈ attrs n l ↔ (x : ℕ) ∈ l := by
  simp [attrs]

private theorem mem_deps {i : MinimumCardinalityKeyInstance} {f : FD (Fin i.1)} :
    f ∈ deps i ↔ ∃ fd ∈ i.2.1, (⟨attrs i.1 fd.1, attrs i.1 fd.2⟩ : FD (Fin i.1)) = f := by
  simp [deps]

/-! ### The check on decoded instances -/

/-- A dependency `(L, R)` whose attributes are below `n`. -/
private def fdOk (n : ℕ) (fd : List ℕ × List ℕ) : Bool :=
  fd.1.all (fun a => decide (a < n)) && fd.2.all (fun a => decide (a < n))

/-- The lists `C` and `R` have the same length, and every attribute of `C` that is `a` has a rank
in `R` below `r`. -/
private def ranksBelow (C R : List ℕ) (a r : ℕ) : Bool :=
  decide (C.length = R.length) && (C.zip R).all fun p => !decide (p.1 = a) || decide (p.2 < r)

/-- The dependency `fd` derives the attribute `c` of rank `r`: `c` is on its right side, and every
attribute of its left side that is in `C` has a smaller rank. -/
private def derivesBy (C R : List ℕ) (c r : ℕ) (fd : List ℕ × List ℕ) : Bool :=
  fd.2.contains c && fd.1.all fun a => ranksBelow C R a r

/-- The check of a certificate against a decoded instance. The certificate lists the attributes `C`
outside a key, their ranks `R`, and the number `D` of attributes of the key. -/
private def check (i : MinimumCardinalityKeyInstance) (cert : List ℕ × List ℕ × ℕ) : Bool :=
  i.2.1.all (fdOk i.1) && decide (0 < i.2.2) && cert.1.all (fun c => decide (c < i.1)) &&
    (decide (cert.1.length = cert.2.1.length) &&
      (cert.1.zip cert.2.1).all fun p => i.2.1.any (derivesBy cert.1 cert.2.1 p.1 p.2)) &&
    decide (cert.1.length + cert.2.2 = i.1) && !decide (i.2.2 < cert.2.2) &&
    decide cert.1.Nodup

private theorem mem_zip_getElem {C R : List ℕ} (hlen : C.length = R.length) {j : ℕ}
    (hj : j < C.length) : (C[j], R[j]'(hlen ▸ hj)) ∈ C.zip R := by
  have hj' : j < (C.zip R).length := by simp [List.length_zip, ← hlen, hj]
  have := List.getElem_mem hj'
  rwa [List.getElem_zip] at this

/-- **Soundness.** A passing certificate gives a well-formed instance with a key of at most `M`
attributes. -/
private theorem check_sound {i : MinimumCardinalityKeyInstance} {cert : List ℕ × List ℕ × ℕ}
    (h : check i cert = true) : WellFormed i ∧ MinimumCardinalityKeyFeasible i := by
  classical
  obtain ⟨n, F, M⟩ := i
  obtain ⟨C, R, D⟩ := cert
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨hF, hM⟩, hC⟩, hlen, hder⟩, hsum⟩, hD⟩, hnd⟩ := h
  refine ⟨⟨fun fd hfd => ?_, hM⟩, ?_⟩
  · have := hF fd hfd
    simp only [fdOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact this
  let K : Finset (Fin n) := Finset.univ.filter fun x => (x : ℕ) ∉ C
  refine ⟨K, ?_, ?_⟩
  · -- `K` has `n - |C| = D` attributes.
    have hS : (Finset.univ.filter fun x : Fin n => (x : ℕ) ∈ C).card = C.length := by
      rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_map Fin.valEmbedding]
      congr 1
      ext c
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, List.mem_toFinset]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hc
        exact ⟨⟨c, hC c hc⟩, hc, rfl⟩
    have hKS := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun x : Fin n => (x : ℕ) ∈ C)
    rw [Finset.card_univ, Fintype.card_fin, hS] at hKS
    change (Finset.univ.filter fun x : Fin n => (x : ℕ) ∉ C).card ≤ M
    omega
  · -- Every attribute of `C` carries its rank in a ranked derivation from `K`.
    have hR : ∀ (a : Fin n) (k : ℕ), (∃ (j : ℕ) (hj : j < C.length), C[j] = a ∧
        R[j]'(hlen ▸ hj) = k) → ∃ g ∈ deps (n, F, M), a ∈ g.rhs ∧ ∀ b ∈ g.lhs, b ∈ K ∨
          ∃ k' < k, ∃ (j : ℕ) (hj : j < C.length), C[j] = b ∧ R[j]'(hlen ▸ hj) = k' := by
      rintro a k ⟨j, hj, hja, hjk⟩
      obtain ⟨fd, hfd, hder'⟩ := List.any_eq_true.mp (hder _ (mem_zip_getElem hlen hj))
      simp only [derivesBy, Bool.and_eq_true, List.elem_iff, List.all_eq_true] at hder'
      obtain ⟨hc, hlhs⟩ := hder'
      refine ⟨⟨attrs n fd.1, attrs n fd.2⟩, mem_deps.mpr ⟨fd, hfd, rfl⟩,
        mem_attrs.mpr (hja ▸ hc), fun b hb => ?_⟩
      rw [mem_attrs] at hb
      by_cases hbC : (b : ℕ) ∈ C
      · obtain ⟨j', hj', hj'b⟩ := List.getElem_of_mem hbC
        have hrank := hlhs _ hb
        simp only [ranksBelow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hrank
        rcases hrank.2 _ (mem_zip_getElem hlen hj') with h | h
        · exact absurd hj'b h
        · exact Or.inr ⟨_, hjk ▸ h, j', hj', hj'b, rfl⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbC⟩)
    refine isSuperkey_iff_attrClosure.mpr (Finset.eq_univ_iff_forall.mpr fun x => ?_)
    by_cases hx : (x : ℕ) ∈ C
    · obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
      exact mem_attrClosure_of_ranked hR ⟨j, hj, hjx, rfl⟩
    · exact subset_attrClosure _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

/-! ### Completeness -/

/-- The attributes outside `K`, in increasing order. -/
private def outside {n : ℕ} (K : Finset (Fin n)) : List ℕ :=
  ((Finset.univ \ K).map Fin.valEmbedding).sort

private theorem mem_outside {n : ℕ} {K : Finset (Fin n)} {c : ℕ} :
    c ∈ outside K ↔ ∃ h : c < n, (⟨c, h⟩ : Fin n) ∉ K := by
  simp only [outside, Finset.mem_sort, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.isLt, hx⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨c, h⟩, hx, rfl⟩

private theorem length_outside {n : ℕ} (K : Finset (Fin n)) :
    (outside K).length = n - K.card := by
  rw [outside, Finset.length_sort, Finset.card_map, Finset.card_univ_sdiff, Fintype.card_fin]

/-- The certificate of a key `K` with ranks `r`: the attributes outside `K`, their ranks, and the
number of attributes of `K`. -/
private def certificateOf (i : MinimumCardinalityKeyInstance) (K : Finset (Fin i.1))
    (r : Fin i.1 → ℕ) : List ℕ × List ℕ × ℕ :=
  (outside K, (outside K).map (fun c => if h : c < i.1 then r ⟨c, h⟩ else 0), K.card)

private theorem mem_zip_map {C : List ℕ} {g : ℕ → ℕ} {p : ℕ × ℕ} (hp : p ∈ C.zip (C.map g)) :
    p.1 ∈ C ∧ p.2 = g p.1 := by
  have he : C.zip (C.map g) = C.map fun a => (a, g a) := by
    simpa using (List.zip_map' (f := id) (g := g) (l := C))
  rw [he] at hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  exact ⟨ha, rfl⟩

-- The ranking that a key gives every attribute outside it.
private theorem exists_fd_of_not_mem {i : MinimumCardinalityKeyInstance}
    {K : Finset (Fin i.1)} (hsk : IsSuperkey (deps i) K) {r : Fin i.1 → ℕ}
    (hr : ∀ a ∈ attrClosure (deps i) K, a ∉ K → ∃ g ∈ deps i, a ∈ g.rhs ∧
      ∀ b ∈ g.lhs, b ∈ attrClosure (deps i) K ∧ r b < r a) {x : Fin i.1} (hx : x ∉ K) :
    ∃ fd ∈ i.2.1, (x : ℕ) ∈ fd.2 ∧ ∀ a ∈ fd.1, ∀ ha : a < i.1, r ⟨a, ha⟩ < r x := by
  have hcl : x ∈ attrClosure (deps i) K := isSuperkey_iff_attrClosure.mp hsk ▸ Finset.mem_univ x
  obtain ⟨g, hg, hxg, hlhs⟩ := hr x hcl hx
  obtain ⟨fd, hfd, rfl⟩ := mem_deps.mp hg
  exact ⟨fd, hfd, mem_attrs.mp hxg, fun a ha hlt => (hlhs ⟨a, hlt⟩ (mem_attrs.mpr ha)).2⟩

/-- **Completeness.** A well-formed instance with a key `K` of at most `M` attributes passes the
certificate of `K` with the ranks of a ranking of its attribute closure. -/
private theorem check_complete {i : MinimumCardinalityKeyInstance} (hw : WellFormed i)
    {K : Finset (Fin i.1)} (hK : K.card ≤ i.2.2) (hsk : IsSuperkey (deps i) K)
    {r : Fin i.1 → ℕ}
    (hr : ∀ a ∈ attrClosure (deps i) K, a ∉ K → ∃ g ∈ deps i, a ∈ g.rhs ∧
      ∀ b ∈ g.lhs, b ∈ attrClosure (deps i) K ∧ r b < r a) :
    check i (certificateOf i K r) = true := by
  obtain ⟨n, F, M⟩ := i
  obtain ⟨hF, hM⟩ := hw
  dsimp only at hK hsk hF hM hr ⊢
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.any_eq_true]
  refine ⟨⟨⟨⟨⟨⟨fun fd hfd => ?_, hM⟩, fun c hc => ?_⟩, ?_, fun p hp => ?_⟩, ?_⟩, hK⟩, ?_⟩
  · simp only [fdOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact hF fd hfd
  · exact (mem_outside.mp hc).1
  · exact (List.length_map _).symm
  · change p ∈ (outside K).zip ((outside K).map fun c => if h : c < n then r ⟨c, h⟩ else 0)
      at hp
    change ∃ fd ∈ F, derivesBy (outside K)
      ((outside K).map fun c => if h : c < n then r ⟨c, h⟩ else 0) p.1 p.2 fd = true
    obtain ⟨hp1, hp2⟩ := mem_zip_map hp
    obtain ⟨hc, hcK⟩ := mem_outside.mp hp1
    obtain ⟨fd, hfd, hfd2, hlhs⟩ := exists_fd_of_not_mem hsk hr hcK
    refine ⟨fd, hfd, ?_⟩
    simp only [derivesBy, ranksBelow, Bool.and_eq_true, List.elem_iff, decide_eq_true_eq,
      List.all_eq_true, List.length_map, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨hfd2, fun a ha => ⟨trivial, fun q hq => ?_⟩⟩
    obtain ⟨-, hq2⟩ := mem_zip_map hq
    by_cases hqa : q.1 = a
    · right
      have han : a < n := (hF fd hfd).1 a ha
      rw [hq2, hp2, hqa]
      simp only [han, hc, ↓reduceDIte]
      exact hlhs a ha han
    · exact Or.inl hqa
  · have hKn : K.card ≤ n := by
      simpa using Finset.card_le_univ K
    change (outside K).length + K.card = n
    rw [length_outside]
    omega
  · exact Finset.sort_nodup _ _

/-! ### Raw strings -/

-- The canonical encoding of a list of numbers is the list of the frames of their numerals.
private theorem encode_nats (C : List ℕ) :
    bitEncode C = ((C.map encodeNat).map delimit).flatten := rfl

/-! ### Counting with the SUBSET-SUM verifier -/

-- `ssCheck` on a raw target `p` and raw numbers `FL`.
-- Same proof as the private `ssCheck_delimit` of `StaffScheduling.lean`.
private theorem ssCheck_delimit (p FL mask : List Bool) :
    ssCheck (delimit p ++ FL) mask = true ↔
      ∃ as : List ℕ, FL = bitEncode as ∧ p = encodeNat (pick as mask).sum := by
  have hss (as : List ℕ) (t : ℕ) : encodeSS as t = delimit (encodeNat t) ++ bitEncode as := by
    rw [encode_nats]
    simp [encodeSS, List.flatMap_def, List.map_map, Function.comp_def]
  constructor
  · intro h
    unfold ssCheck at h
    cases hd : Cslib.Complexity.Karp.SSVerify.decodeSS (delimit p ++ FL) with
    | none => rw [hd] at h; exact absurd h (by simp)
    | some a =>
      obtain ⟨as, t⟩ := a
      rw [hd] at h
      have he := Cslib.Complexity.Karp.SSVerify.decodeSS_eq_some.mp hd
      rw [hss] at he
      have hu := congrArg undelimit he
      rw [undelimit_delimit, undelimit_delimit] at hu
      obtain ⟨hp, hF⟩ := Prod.mk.inj (Option.some.inj hu)
      refine ⟨as, hF.symm, ?_⟩
      rw [← hp, eq_of_beq h]
  · rintro ⟨as, rfl, rfl⟩
    rw [← hss, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]

-- The binary numeral `1` for each frame.
private def oneStep (_ : Unit) (_ : Bool) : Unit × List Bool := ((), [])

private def onesFrames : List Bool → List Bool := frameMap oneStep (fun _ => [true]) ()

/-- The raw numbers `D, 1, …, 1`, with one `1` for each frame of `C`. -/
private def sumNums (D C : List Bool) : List Bool := delimit (normalizeNat D) ++ onesFrames C

/-- `D` plus the number of frames of `C` is `N`, decided by the SUBSET-SUM verifier on the numbers
`sumNums D C`, the target `N` and the mask of all ones. -/
private def sumOk (N D C : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat N) ++ sumNums D C) (frameMarks (sumNums D C))

private theorem sumOk_frames (N D : List Bool) (ps : List (List Bool)) :
    sumOk N D (ps.map delimit).flatten = decide (ps.length + decodeNat D = decodeNat N) := by
  have hone (p : List Bool) : scan oneStep (fun _ => [true]) () p = [true] := by
    induction p with
    | nil => rfl
    | cons b p ih => simpa [scan, oneStep] using ih
  have he : sumNums D (ps.map delimit).flatten =
      bitEncode (decodeNat D :: List.replicate ps.length 1) := by
    rw [sumNums, onesFrames, frameMap_frames, encode_nats, normalizeNat_eq_encode_decode]
    simp only [hone, List.map_cons, List.flatten_cons, List.map_replicate]
    congr 1
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_cons, List.replicate_succ, ih]
      rfl
  have hinj : Function.Injective encodeNat := fun a b hab => by
    simpa [Computability.decode_encodeNat] using congrArg decodeNat hab
  have hm : ∀ L : List ℕ, frameMarks (bitEncode L) = List.replicate L.length true := fun L => by
    rw [encode_nats, frameMarks_frames, List.length_map]
  rw [Bool.eq_iff_iff, sumOk, he, decide_eq_true_eq, ssCheck_delimit,
    normalizeNat_eq_encode_decode, hm]
  constructor
  · rintro ⟨as, has, hsum⟩
    have has' := (BitstringEncoding.toEncoding (α := List ℕ)).encode_injective has
    subst has'
    rw [Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl] at hsum
    have := hinj hsum
    simp only [List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one] at this
    omega
  · intro h
    refine ⟨_, rfl, ?_⟩
    rw [Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl]
    simp only [List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one]
    rw [← h, Nat.add_comm]

/-! ### The check on raw bit strings -/

/-- An attribute `c'` of the certificate with rank `r'` that is not `a` or has `r' < r`, read on
`delimit (delimit a ++ r) ++ delimit c' ++ r'`. -/
private def rankRaw (ar c' r' : List Bool) : Bool :=
  !decide (decodeNat c' = decodeNat (firstFrame ar)) ||
    decide (decodeNat r' < decodeNat (afterFrame ar))

/-- A left-side attribute `a` whose occurrences in `C` have ranks below `r`, where `C` and `R` have
the same length, read on `delimit (delimit r ++ (delimit C ++ R)) ++ a`. -/
private def lhsRaw (rCR a : List Bool) : Bool :=
  all2 rankRaw (delimit a ++ firstFrame rCR) (firstFrame (afterFrame rCR))
    (afterFrame (afterFrame rCR))

/-- A dependency `fd` that derives the attribute `c` of rank `r`, read on
`delimit (delimit c ++ (delimit r ++ (delimit C ++ R))) ++ fd`. -/
private def fdRaw (crCR fd : List Bool) : Bool :=
  natMemRaw (afterFrame fd) (firstFrame crCR) && allF lhsRaw (afterFrame crCR) (firstFrame fd)

/-- An attribute `c` of the certificate with rank `r` that some dependency derives, read on
`delimit (delimit F ++ (delimit C ++ R)) ++ delimit c ++ r`. -/
private def derivRaw (FCR c r : List Bool) : Bool :=
  anyF fdRaw (delimit c ++ (delimit r ++ afterFrame FCR)) (firstFrame FCR)

/-- The checks of `check` other than distinctness, on a raw instance `x` and a raw certificate
`w`. -/
private def baseRaw (x w : List Bool) : Bool :=
  allF fdBelowRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    !(afterFrame (afterFrame x)).isEmpty &&
    allF (fun N a => decide (decodeNat a < decodeNat N)) (firstFrame x) (firstFrame w) &&
    all2 derivRaw (delimit (firstFrame (afterFrame x)) ++ (delimit (firstFrame w) ++
      firstFrame (afterFrame w))) (firstFrame w) (firstFrame (afterFrame w)) &&
    sumOk (firstFrame x) (afterFrame (afterFrame w)) (firstFrame w) &&
    !decide (decodeNat (afterFrame (afterFrame x)) < decodeNat (afterFrame (afterFrame w)))

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier.** The instance and the certificate decode, the checks of `check` other than
distinctness pass, and the attributes of the certificate are distinct numbers. -/
private def checkRaw (x w : List Bool) : Bool :=
  (bitDecode (α := MinimumCardinalityKeyInstance) x).isSome &&
    (bitDecode (α := List ℕ × List ℕ × ℕ) w).isSome && baseRaw x w &&
    BanksWinner.nodupRaw true (firstFrame w)

/-! ### The raw check reads the decoded instance -/

private theorem lhsRaw_eq (rR CR RR aR : List Bool) {C R : List ℕ} {a : ℕ}
    (hC : bitDecode CR = some C) (hR : bitDecode RR = some R)
    (ha : bitDecode (α := ℕ) aR = some a) :
    lhsRaw (delimit rR ++ (delimit CR ++ RR)) aR = ranksBelow C R a (decodeNat rR) := by
  simp only [lhsRaw, firstFrame_delimit, afterFrame_delimit, ranksBelow]
  refine all2_decode (Q := fun u v => !decide (u = a) || decide (v < decodeNat rR)) hC hR
    fun c' r' u v hc' hr' => ?_
  simp only [rankRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hc',
    Option.some.inj hr', Option.some.inj ha]

private theorem fdRaw_eq (cR rR CR RR fdR : List Bool) {C R : List ℕ} {c : ℕ}
    {fd : List ℕ × List ℕ} (hC : bitDecode CR = some C) (hR : bitDecode RR = some R)
    (hc : bitDecode (α := ℕ) cR = some c) (hfd : bitDecode fdR = some fd) :
    fdRaw (delimit cR ++ (delimit rR ++ (delimit CR ++ RR))) fdR =
      derivesBy C R c (decodeNat rR) fd := by
  obtain ⟨hL, hRs⟩ := decode_pair_fields hfd
  simp only [fdRaw, firstFrame_delimit, afterFrame_delimit, derivesBy]
  rw [natMemRaw_eq hRs, Option.some.inj hc,
    allF_decode hL (fun a v ha => lhsRaw_eq rR CR RR a hC hR ha)]

private theorem derivRaw_eq (FR CR RR cR rR : List Bool) {F : List (List ℕ × List ℕ)}
    {C R : List ℕ} {c r : ℕ} (hF : bitDecode FR = some F) (hC : bitDecode CR = some C)
    (hR : bitDecode RR = some R) (hc : bitDecode (α := ℕ) cR = some c)
    (hr : bitDecode (α := ℕ) rR = some r) :
    derivRaw (delimit FR ++ (delimit CR ++ RR)) cR rR = F.any (derivesBy C R c r) := by
  simp only [derivRaw, firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode hF (fun fdR fd hfd => fdRaw_eq cR rR CR RR fdR hC hR hc hfd),
    Option.some.inj hr]

/-- On a decoded instance and certificate, `baseRaw` is `check` without distinctness. -/
private theorem baseRaw_eq {x w : List Bool} {i : MinimumCardinalityKeyInstance}
    {cert : List ℕ × List ℕ × ℕ} (hx : bitDecode x = some i) (hw : bitDecode w = some cert) :
    baseRaw x w = (i.2.1.all (fdOk i.1) && decide (0 < i.2.2) &&
      cert.1.all (fun c => decide (c < i.1)) &&
      (decide (cert.1.length = cert.2.1.length) &&
        (cert.1.zip cert.2.1).all fun p => i.2.1.any (derivesBy cert.1 cert.2.1 p.1 p.2)) &&
      decide (cert.1.length + cert.2.2 = i.1) && !decide (i.2.2 < cert.2.2)) := by
  obtain ⟨n, F, M⟩ := i
  obtain ⟨C, R, D⟩ := cert
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hF, hM⟩ := decode_pair_fields hx₁
  obtain ⟨hC, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hR, hD⟩ := decode_pair_fields hw₁
  obtain ⟨ps, hps, hpsC⟩ := ResourceConstrainedScheduling.blocks_of_decode hC
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have em : decodeNat (afterFrame (afterFrame x)) = M := Option.some.inj hM
  have ed : decodeNat (afterFrame (afterFrame w)) = D := Option.some.inj hD
  have hz : (!(afterFrame (afterFrame x)).isEmpty) = decide (0 < M) := by
    rw [Bool.eq_iff_iff, ← em]
    simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
  simp only [baseRaw]
  rw [allF_decode (Q := fdOk (decodeNat (firstFrame x))) hF (fun fdR fd hfd => fdBelowRaw_eq _ hfd),
    allF_decode (Q := fun c => decide (c < decodeNat (firstFrame x))) hC
      (fun cR c hc => by simp only [(Option.some.inj hc : decodeNat cR = c)]),
    all2_decode hC hR (fun cR rR c r hc hr => derivRaw_eq _ _ _ cR rR hF hC hR hc hr),
    hps, sumOk_frames, hz, en, em, ed, hpsC.length_eq]

private theorem checkRaw_sound {x w : List Bool} {i : MinimumCardinalityKeyInstance}
    {cert : List ℕ × List ℕ × ℕ} (hx : bitDecode x = some i) (hw : bitDecode w = some cert)
    (h : checkRaw x w = true) : check i cert = true := by
  simp only [checkRaw, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, -⟩, hb⟩, hd⟩ := h
  have hC := (decode_pair_fields hw).1
  have hb' := (baseRaw_eq hx hw).symm.trans hb
  unfold check
  rw [hb', Bool.true_and]
  rwa [BanksWinner.nodupRaw_nat hC] at hd

private theorem checkRaw_complete {x : List Bool} {i : MinimumCardinalityKeyInstance}
    {cert : List ℕ × List ℕ × ℕ} (hx : bitDecode x = some i) (h : check i cert = true) :
    checkRaw x (bitEncode cert) = true := by
  have hw := bitDecode_bitEncode cert
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have he : firstFrame (bitEncode cert) = bitEncode cert.1 := firstFrame_delimit _ _
  simp only [checkRaw, hx, hw, Option.isSome_some, Bool.true_and, he, baseRaw_eq hx hw, h.1,
    BanksWinner.nodupRaw_nat (bitDecode_bitEncode cert.1), h.2, decide_true]

/-! ### The verifier is polynomial-time -/

private theorem polySumOk {t m c : List Bool → List Bool} (ht : IsPolyTime t) (hm : IsPolyTime m)
    (hc : IsPolyTime c) : IsPolyTime fun s => sumOk (t s) (m s) (c s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have ho : IsPolyTime onesFrames := polyFrameMap oneStep (fun _ => [true]) ()
  have hnums : IsPolyTime fun s => sumNums (m s) (c s) := polyPack (hm.comp hn) (hc.comp ho)
  exact (polyPair (polyPack (ht.comp hn) hnums) (hnums.comp (polyScan _ _ _))).comp
    isPolyTime_ssCheck

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hLt : IsPolyTime fun s => decide (decodeNat (afterFrame s) < decodeNat (firstFrame s)) :=
    polyNatLt hA hF
  have hFdOk : IsPolyTime fun s => fdBelowRaw (firstFrame s) (afterFrame s) :=
    polyFdBelowRaw hF hA
  have hRank : IsPolyTime fun s => rankRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyNatEq (hA.comp hF) (hF.comp hF)))
      (polyNatLt (hA.comp hA) (hF.comp hA))
  have hLhs : IsPolyTime fun s => lhsRaw (firstFrame s) (afterFrame s) :=
    polyAll2 hRank (polyPack hA (hF.comp hF)) ((hF.comp hA).comp hF) ((hF.comp hA).comp hA)
  have hFd : IsPolyTime fun s => fdRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatMemRaw (hA.comp hA) (hF.comp hF))
      (polyAllF hLhs (hF.comp hA) (hA.comp hF))
  have hDeriv : IsPolyTime fun s => derivRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAnyF hFd (polyPack (hA.comp hF) (polyPack (hA.comp hA) (hF.comp hA))) (hF.comp hF)
  have hinst : PolyDecodable MinimumCardinalityKeyInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list polyDecodable_nat))) polyDecodable_nat)
  have hcert : PolyDecodable (List ℕ × List ℕ × ℕ) :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  have hN := hX.comp hF
  have hFs := (hX.comp hA).comp hF
  have hM := (hX.comp hA).comp hA
  have hC := hW.comp hF
  have hR := (hW.comp hA).comp hF
  have hD := (hW.comp hA).comp hA
  have hbase : IsPolyTime fun s => baseRaw (X s) (W s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (polyAllF hFdOk hN hFs) (polyNotB (hM.comp polyIsEmpty)))
        (polyAllF (P := fun N a => decide (decodeNat a < decodeNat N)) hLt hN hC))
        (polyAll2 hDeriv (polyPack hFs (polyPack hC hR)) hC hR))
      (polySumOk hN hD hC)) (polyNotB (polyNatLt hM hD))
  exact combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) hbase)
    (BanksWinner.polyNodupRaw true hC)

-- The verifier on the encoding of a pair of bit strings.
-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime fun q : List Bool × List Bool => checkRaw q.1 q.2 := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine polyFromRaw (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu))
    fun q => ?_
  change checkRaw (unframeBits (firstFrame (delimit (bitEncode q.1) ++ bitEncode q.2)))
    (unframeBits (afterFrame (delimit (bitEncode q.1) ++ bitEncode q.2))) = _
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

/-! ### The certificate is short -/

/-- For a superkey `K` with a ranking of its attribute closure, there are at most as many
attributes outside `K` as entries of right sides of dependencies. -/
private theorem length_outside_le {i : MinimumCardinalityKeyInstance} {K : Finset (Fin i.1)}
    (hsk : IsSuperkey (deps i) K) {r : Fin i.1 → ℕ}
    (hr : ∀ a ∈ attrClosure (deps i) K, a ∉ K → ∃ g ∈ deps i, a ∈ g.rhs ∧
      ∀ b ∈ g.lhs, b ∈ attrClosure (deps i) K ∧ r b < r a) :
    (outside K).length ≤ (i.2.1.map fun fd => fd.2.length).sum := by
  classical
  have hsub : (outside K).toFinset ⊆ (i.2.1.flatMap Prod.snd).toFinset := by
    intro c hc
    rw [List.mem_toFinset] at hc ⊢
    obtain ⟨h, hcK⟩ := mem_outside.mp hc
    obtain ⟨fd, hfd, hfd2, -⟩ := exists_fd_of_not_mem hsk hr hcK
    exact List.mem_flatMap.mpr ⟨fd, hfd, hfd2⟩
  calc (outside K).length = (outside K).toFinset.card :=
        (List.toFinset_card_of_nodup (Finset.sort_nodup _ _)).symm
    _ ≤ (i.2.1.flatMap Prod.snd).toFinset.card := Finset.card_le_card hsub
    _ ≤ (i.2.1.flatMap Prod.snd).length := List.toFinset_card_le _
    _ = (i.2.1.map fun fd => fd.2.length).sum := by simp [List.length_flatMap]

/-- **The certificate is short.** For a superkey `K` and a ranking `r` of its attribute closure
with ranks at most the number of attributes, the certificate is at most `16 (|x| + 1)²` bits long
on an encoding `x` of the instance. -/
private theorem length_certificateOf_le {x : List Bool} {i : MinimumCardinalityKeyInstance}
    (hx : bitDecode x = some i) {K : Finset (Fin i.1)} (hsk : IsSuperkey (deps i) K)
    {r : Fin i.1 → ℕ} (hr1 : ∀ a, r a ≤ i.1)
    (hr : ∀ a ∈ attrClosure (deps i) K, a ∉ K → ∃ g ∈ deps i, a ∈ g.rhs ∧
      ∀ b ∈ g.lhs, b ∈ attrClosure (deps i) K ∧ r b < r a) :
    (bitEncode (certificateOf i K r)).length ≤ 16 * (x.length + 1) ^ 2 := by
  obtain ⟨n, F, M⟩ := i
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Fp, Mp, rfl, hFp, hMp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  have en : decodeNat Np = n := Option.some.inj hNp
  dsimp only at hsk hr1 hr ⊢
  have hC : (outside K).length ≤ Fp.length :=
    (length_outside_le hsk hr).trans (sum_le_of_decode (fun fd => fd.2.length)
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hb) hFp)
  have hsize : ∀ a ≤ n, a.size ≤ Np.length + 1 := fun a ha =>
    (Nat.size_le_size (en ▸ ha)).trans (MinimumEquivalentDigraph.size_decodeNat_le Np)
  have hCs : ∀ c ∈ outside K, c.size ≤ Np.length + 1 := fun c hc =>
    hsize c (mem_outside.mp hc).1.le
  have hRs : ∀ a ∈ (outside K).map (fun c => if h : c < n then r ⟨c, h⟩ else 0),
      a.size ≤ Np.length + 1 := by
    intro a ha
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
    refine hsize _ ?_
    split
    · exact hr1 _
    · exact Nat.zero_le _
  have hKn : K.card ≤ n := by simpa using Finset.card_le_univ K
  have h1 := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ _ hCs
  have h2 := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ _ hRs
  have h3 := hsize _ hKn
  have he : bitEncode (certificateOf (n, F, M) K r) =
      delimit (bitEncode (outside K)) ++ (delimit (bitEncode ((outside K).map
        (fun c => if h : c < n then r ⟨c, h⟩ else 0))) ++ bitEncode K.card) := rfl
  rw [List.length_map] at h2
  rw [he]
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  generalize hL : 2 * Np.length + 1 + (2 * Fp.length + 1 + Mp.length) = L
  have h5 : (outside K).length * (2 * (Np.length + 1) + 1) ≤ L * (2 * L + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-! ### Membership in NP -/

/-- **MINIMUM CARDINALITY KEY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumCardinalityKey_mem_NP :
    minimumCardinalityKeyDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := MinimumCardinalityKeyInstance) x with
  | none =>
    simp [minimumCardinalityKeyDec, checkRaw, hx]
  | some i =>
    simp only [minimumCardinalityKeyDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, K, hK, hsk⟩
      obtain ⟨r, hr1, hr⟩ := exists_attrClosure_rank (deps i) K
      have hr1' : ∀ a, r a ≤ i.1 := fun a => by simpa using hr1 a
      refine ⟨bitEncode (certificateOf i K r), ?_,
        checkRaw_complete hx (check_complete hw hK hsk hr)⟩
      simpa using length_certificateOf_le hx hsk hr1' hr
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ × List ℕ × ℕ) w with
      | none => simp [checkRaw, hw] at hv
      | some cert => exact check_sound (checkRaw_sound hx hw hv)

end MetaMathlibExt.Complexity.NPComplete.MinimumCardinalityKey
