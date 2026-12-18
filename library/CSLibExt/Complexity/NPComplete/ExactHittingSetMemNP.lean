/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExactHittingSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Karp's HITTING SET (exact hitting set) belongs to NP

An instance lists subsets of `0, …, r - 1`. A certificate is a list `ws` with one number per
listed subset, in the same order: the element of `W` that the subset is to contain. The check
`check i ws` asks that the instance is well formed (no listed subset repeats an entry, and every
entry is below `r`), that `ws` has one entry per listed subset, and that each listed subset with
certificate entry `w` contains `w` and contains no other entry of `ws`. The set of the entries of
`ws` then meets every listed subset exactly once; conversely, a set `W` that meets every listed
subset exactly once gives the certificate listing, for each subset, its element of `W`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed, feasible instance,
  and a well-formed instance with a set `W` as in feasibility passes the certificate of `W`,
  which has at most `3 (|x| + 1)²` bits on an encoding `x` (`length_bitEncode_witnesses_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. A number can have several raw codes, so repeated entries are found on canonical
  codes: each raw entry `p` of a listed subset is replaced by `normalizeNat p`, the canonical
  binary code of its value (`Cslib.Complexity.FramedCNF.normalizeNat`, mapped over the frames with
  `Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`), and the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` tests that no code occurs twice
  (`countCheck_bitEncode`).
* `exactHittingSet_mem_NP`: Karp's HITTING SET belongs to NP.

The verifier follows the scaffolding of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`: a check on decoded instances, a raw
check built from the loops over frames, their agreement on decoded inputs, and a bound on the
length of the certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactHittingSet

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: for each listed subset, in order, its intended element of `W`. -/
private abbrev Certificate := List ℕ

/-- A listed subset `s` with certificate entry `w`: `w ∈ s`, and every element of `s` that is an
entry of the certificate `ws` equals `w`. -/
private def hits (ws : Certificate) (s : List ℕ) (w : ℕ) : Bool :=
  s.contains w && s.all fun x => !ws.contains x || decide (x = w)

/-- The check of a certificate against a decoded instance. -/
private def check (i : ExactHittingSetInstance) (ws : Certificate) : Bool :=
  i.2.all (fun s => decide s.Nodup && s.all fun x => decide (x < i.1)) &&
    (decide (i.2.length = ws.length) && (i.2.zip ws).all fun p => hits ws p.1 p.2)

private theorem hits_iff {ws : Certificate} {s : List ℕ} {w : ℕ} :
    hits ws s w = true ↔ w ∈ s ∧ ∀ x ∈ s, x ∈ ws → x = w := by
  simp only [hits, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  simp [imp_iff_not_or]

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance: the set of its
entries meets every listed subset exactly once. -/
private theorem check_sound {i : ExactHittingSetInstance} {ws : Certificate}
    (h : check i ws = true) : WellFormed i ∧ ExactHittingSetFeasible i := by
  obtain ⟨r, sets⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hwf, hlen, hhit⟩ := h
  have hwf' : WellFormed (r, sets) := fun s hs => by simpa using hwf s hs
  have hpair : ∀ (k : ℕ) (hk : k < sets.length),
      sets[k] ∈ sets ∧ ws[k]'(hlen ▸ hk) ∈ sets[k] ∧
        ∀ x ∈ sets[k], x ∈ ws → x = ws[k]'(hlen ▸ hk) := by
    intro k hk
    refine ⟨List.getElem_mem hk, hits_iff.mp (hhit (sets[k], ws[k]'(hlen ▸ hk)) ?_)⟩
    exact List.mem_iff_getElem.mpr ⟨k, by simp [hk, ← hlen], by simp⟩
  refine ⟨hwf', ws.toFinset, fun x hx => ?_, fun s hs => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    obtain ⟨hs, hmem, -⟩ := hpair k (hlen ▸ hk)
    exact (hwf' _ hs).2 _ hmem
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
    obtain ⟨-, hmem, huniq⟩ := hpair k hk
    set l := sets[k].filter (· ∈ ws.toFinset) with hl
    have hnd : l.Nodup := (hwf' _ hs).1.filter _
    have hw : ws[k]'(hlen ▸ hk) ∈ l := by
      simp only [hl, List.mem_filter, hmem, List.mem_toFinset, List.getElem_mem, decide_true,
        and_self]
    have hall : ∀ x ∈ l, x = ws[k]'(hlen ▸ hk) := by
      intro x hx
      simp only [hl, List.mem_filter, List.mem_toFinset, decide_eq_true_eq] at hx
      exact huniq x hx.1 hx.2
    have hrep := List.eq_replicate_of_mem hall
    rw [hrep, List.nodup_replicate] at hnd
    have := List.length_pos_of_mem hw
    omega

/-- The certificate of a set `W`: for each listed subset, its first element in `W` (or `0`). -/
private def witnesses (W : Finset ℕ) (sets : List (List ℕ)) : Certificate :=
  sets.map fun s => (s.filter (· ∈ W)).headD 0

/-- **Completeness.** A well-formed instance with a set `W` that meets every listed subset exactly
once passes the certificate of `W`. -/
private theorem check_complete {i : ExactHittingSetInstance} (hw : WellFormed i) {W : Finset ℕ}
    (hW : ∀ s ∈ i.2, (s.filter (· ∈ W)).length = 1) :
    check i (witnesses W i.2) = true := by
  obtain ⟨r, sets⟩ := i
  have hone : ∀ s ∈ sets, s.filter (· ∈ W) = [(s.filter (· ∈ W)).headD 0] := by
    intro s hs
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (hW s hs)
    simp [ha]
  have hin : ∀ s ∈ sets, (s.filter (· ∈ W)).headD 0 ∈ s.filter (· ∈ W) := by
    intro s hs
    rw [hone s hs]
    exact List.mem_singleton_self _
  have hzip : sets.zip (witnesses W sets) =
      sets.map fun s => (s, (s.filter (· ∈ W)).headD 0) :=
    List.map_prod_left_eq_zip.symm
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨fun s hs => by simpa using hw s hs, by simp [witnesses], fun p hp => ?_⟩
  rw [hzip, List.mem_map] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  refine hits_iff.mpr ⟨(List.mem_filter.mp (hin s hs)).1, fun x hx hxw => ?_⟩
  rw [witnesses, List.mem_map] at hxw
  obtain ⟨t, ht, rfl⟩ := hxw
  have hx' : (t.filter (· ∈ W)).headD 0 ∈ s.filter (· ∈ W) :=
    List.mem_filter.mpr ⟨hx, (List.mem_filter.mp (hin t ht)).2⟩
  rw [hone s hs] at hx'
  exact List.mem_singleton.mp hx'

/-- **The certificate is short.** On an encoding `x` of an instance with `r` elements, the
certificate of a set `W` of numbers below `r` has at most `3 (|x| + 1)²` bits. -/
private theorem length_bitEncode_witnesses_le {x : List Bool} {i : ExactHittingSetInstance}
    (hx : bitDecode x = some i) {W : Finset ℕ} (hWr : ∀ v ∈ W, v < i.1) :
    (bitEncode (witnesses W i.2)).length ≤ 3 * (x.length + 1) ^ 2 := by
  obtain ⟨r, sets⟩ := i
  obtain ⟨p, rest, rfl, hp, hrest⟩ := decoded_pair_parts hx
  have er : decodeNat p = r := Option.some.inj hp
  have hlen : sets.length ≤ rest.length := decoded_list_length_le hrest
  have hsize : ∀ w ∈ witnesses W sets, w.size ≤ r.size := by
    intro w hw
    simp only [witnesses, List.mem_map] at hw
    obtain ⟨s, -, rfl⟩ := hw
    cases hs : s.filter (· ∈ W) with
    | nil => simp
    | cons a l =>
      have ha : a ∈ W := by
        have : a ∈ s.filter (· ∈ W) := by rw [hs]; exact List.mem_cons_self
        simpa using (List.mem_filter.mp this).2
      exact Nat.size_le_size (hWr a ha).le
  have hb := list_nat_encode_length_le (witnesses W sets) r.size hsize
  have hrs : r.size ≤ p.length + 1 := by
    rw [← er, ← BinaryNatEncoding.length_encodeNat, ← FramedCNF.normalizeNat_eq_encode_decode]
    exact FramedCNF.length_normalizeNat_le p
  rw [show (witnesses W sets).length = sets.length from List.length_map _] at hb
  simp only [List.length_append, length_delimit]
  have h₁ : sets.length * (2 * r.size + 1) ≤ rest.length * (2 * (p.length + 1) + 1) :=
    Nat.mul_le_mul hlen (by omega)
  nlinarith

/-! ### The check on raw bit strings -/

-- The finite-state scan that sends a raw binary payload `p` to `normalizeNat p`, the canonical
-- binary code of the number that `p` decodes to: it copies `p` and appends `true` when `p` ends
-- with `false`. The state is the last bit read.
private def normStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def normFinish (l : Option Bool) : List Bool := if l = some false then [true] else []

private theorem scan_normStep (l : Option Bool) :
    ∀ p : List Bool, scan normStep normFinish l p = p ++ normFinish (p.getLast?.or l)
  | [] => rfl
  | b :: p => by
    rw [scan]
    simp only [normStep]
    rw [scan_normStep (some b) p]
    simp only [List.cons_append, List.nil_append, List.getLast?_cons]
    cases p.getLast? <;> rfl

private theorem scan_norm (p : List Bool) :
    scan normStep normFinish none p = FramedCNF.normalizeNat p := by
  rw [scan_normStep, FramedCNF.normalizeNat, normFinish]
  cases h : p.getLast? with
  | none => simp
  | some b => cases b <;> simp

-- Each framed payload replaced by the canonical binary code of the number it decodes to.
private def normFrames : List Bool → List Bool := frameMap normStep normFinish none

private theorem normFrames_eq {x : List Bool} {s : List ℕ} (h : bitDecode x = some s) :
    normFrames x = bitEncode s := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb, normFrames, frameMap_frames, encode_decoded_nat_blocks]
  simp only [scan_norm]

-- On canonical codes, the frame-multiplicity check with bound two accepts exactly the lists of
-- numbers without a repeated entry. This distinctness test is kept private here; a general
-- version for lists of numbers may be contributed separately.
private theorem countCheck_bitEncode (s : List ℕ) :
    FrameCount.countCheck false (bitEncode s) [true, true] = decide s.Nodup := by
  have hinj : Function.Injective (bitEncode (α := ℕ)) :=
    Function.LeftInverse.injective (g := fun p => (bitDecode p).getD 0) fun n => by
      change (bitDecode (bitEncode n)).getD 0 = n
      rw [bitDecode_bitEncode]
      rfl
  change FrameCount.countCheck false ((s.map bitEncode).map delimit).flatten [true, true] = _
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ s
    · have := h a ha
      simp at this
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    simp
    omega

/-- Two frames holding the same number, read on `delimit e ++ x`. -/
private def sameRaw (e x : List Bool) : Bool := decide (decodeNat x = decodeNat e)

/-- An element `x` of a listed subset that is an entry of the certificate `ws` equals `w`, read on
`delimit (delimit ws ++ w) ++ x`. -/
private def uniqRaw (c x : List Bool) : Bool :=
  !anyF sameRaw x (firstFrame c) || decide (decodeNat x = decodeNat (afterFrame c))

/-- A listed subset `s` with certificate entry `w`, read on `delimit ws ++ delimit s ++ w`. -/
private def hitsRaw (ws s w : List Bool) : Bool :=
  anyF sameRaw w s && allF uniqRaw (delimit ws ++ w) s

/-- A listed subset `s` without repeated entries, all below `r`, read on `delimit r ++ s`. -/
private def subsetOkRaw (r s : List Bool) : Bool :=
  FrameCount.countCheck false (normFrames s) [true, true] &&
    allF (fun r e => decide (decodeNat e < decodeNat r)) r s

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF subsetOkRaw (firstFrame x) (afterFrame x) && all2 hitsRaw w (afterFrame x) w

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ExactHittingSetInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem anyF_sameRaw (e : List Bool) {x : List Bool} {s : List ℕ}
    (hs : bitDecode x = some s) : anyF sameRaw e x = s.contains (decodeNat e) := by
  rw [anyF_decode hs (Q := fun a => decide (a = decodeNat e)) fun b a hb => by
    simp only [sameRaw, (Option.some.inj hb : decodeNat b = a)]]
  rw [Bool.eq_iff_iff]
  simp

private theorem hitsRaw_eq {wsr sr wr : List Bool} {ws : Certificate} {s : List ℕ} {w : ℕ}
    (hws : bitDecode wsr = some ws) (hs : bitDecode sr = some s)
    (hw : bitDecode (α := ℕ) wr = some w) : hitsRaw wsr sr wr = hits ws s w := by
  have ew : decodeNat wr = w := Option.some.inj hw
  simp only [hitsRaw, hits, anyF_sameRaw _ hs, ew]
  congr 1
  rw [allF_decode hs]
  intro b a hb
  have eb : decodeNat b = a := Option.some.inj hb
  simp only [uniqRaw, firstFrame_delimit, afterFrame_delimit, anyF_sameRaw _ hws, eb, ew]

private theorem subsetOkRaw_eq (r : List Bool) {sr : List Bool} {s : List ℕ}
    (hs : bitDecode sr = some s) :
    subsetOkRaw r sr = (decide s.Nodup && s.all fun x => decide (x < decodeNat r)) := by
  simp only [subsetOkRaw, normFrames_eq hs, countCheck_bitEncode]
  congr 1
  rw [allF_decode hs]
  intro b a hb
  rw [(Option.some.inj hb : decodeNat b = a)]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ExactHittingSetInstance} {ws : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some ws) : checkRaw x w = check i ws := by
  obtain ⟨r, sets⟩ := i
  obtain ⟨hr, hsets⟩ := decode_pair_fields hx
  have er : decodeNat (firstFrame x) = r := Option.some.inj hr
  simp only [checkRaw, check]
  rw [allF_decode hsets (fun s t hs => subsetOkRaw_eq _ hs), er,
    all2_decode hsets hw (fun s v t u hs hv => hitsRaw_eq hw hs hv)]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hSame : IsPolyTime fun s => sameRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hUniq : IsPolyTime fun s => uniqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyAnyF hSame hA (hF.comp hF))) (polyNatEq hA (hF.comp hA))
  have hHits : IsPolyTime fun s => hitsRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyAnyF hSame (hA.comp hA) (hA.comp hF))
      (polyAllF hUniq (polyPack hF (hA.comp hA)) (hA.comp hF))
  have hNorm : IsPolyTime normFrames := polyFrameMap _ _ _
  have hSub : IsPolyTime fun s => subsetOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      ((polyPair (hA.comp hNorm) (polyConst [true, true])).comp
        (FrameCount.isPolyTime_countCheck false))
      (polyAllF (P := fun r e => decide (decodeNat e < decodeNat r)) (polyNatLt hA hF) hF hA)
  exact combine Bool.and (polyAllF hSub (hX.comp hF) (hX.comp hA))
    (polyAll2 hHits hW (hX.comp hA) hW)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable ExactHittingSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have hcert : PolyDecodable Certificate := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Membership in NP -/

/-- **Karp's HITTING SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem exactHittingSet_mem_NP :
    exactHittingSetDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 3 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ExactHittingSetInstance) x with
  | none => simp [exactHittingSetDec, hx, verify]
  | some i =>
    simp only [exactHittingSetDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, W, hWr, hW⟩
      refine ⟨bitEncode (witnesses W i.2), ?_, ?_⟩
      · simpa using length_bitEncode_witnesses_le hx hWr
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        rw [checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hW
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some ws =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ExactHittingSet
