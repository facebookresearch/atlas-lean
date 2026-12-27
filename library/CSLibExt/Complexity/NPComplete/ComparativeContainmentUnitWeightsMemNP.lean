/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ComparativeContainmentUnitWeightsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# COMPARATIVE CONTAINMENT with unit weights belongs to NP

A certificate for an instance `(n, R, S)` is a tuple `(Y, m_R, m_S, t, s)`: the set `Y` as a list
of numbers, one mask bit per member of `R` and of `S`, a count `t` and a slack `s`. The check
`check i c` asks that the instance is well formed (every member lists distinct elements below `n`
and has weight 1), that every element of `Y` is below `n`, that each mask bit says whether its
member contains `Y`, that exactly `t` members of `R` have mask bit `true`, and that the number of
members of `S` with mask bit `true`, plus `s`, is `t` as well. With unit weights the containing
weights are these numbers of members, so `∑_{Y ⊆ S_j} w(S_j) ≤ t = ∑_{Y ⊆ R_i} w(R_i)`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance,
  and a well-formed instance with a witness `Y` passes the certificate of `Y`. A feasible instance
  has a witness with at most `L + 1` elements, `L` the total number of elements of the members
  (`exists_short`), whose certificate has at most `12 (|x| + 1)²` bits on an encoding `x` of a
  well-formed instance (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. The SUBSET-SUM certificate check `Cslib.Complexity.Karp.SSVerify.ssCheck` does
  the counting, on a list of ones with one entry per member
  (`Cslib.Complexity.PolynomialEncoding.StreamScan.marks`); the distinctness of the elements of a
  member is the multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on
  its elements normalized to canonical binary.
* `comparativeContainmentUnitWeights_mem_NP`: COMPARATIVE CONTAINMENT with unit weights belongs to
  NP.

## Implementation notes

The verifier and the proof of the main theorem follow the layout of
`ConjunctiveBooleanQueryMemNP.lean`. The comments at the helpers credit each one copied or adapted
from another module.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ComparativeContainmentUnitWeights

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.ComparativeContainment
  (ComparativeContainmentFeasible WeightedSubsetWellFormed containingWeight)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (ssCheck ssCheck_encode pick)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- The certificate: the set `Y` as a list, the mask bits of the members of `R` and of `S`, the
count `t` and the slack `s`. -/
private abbrev Certificate := List ℕ × List Bool × List Bool × ℕ × ℕ

/-- Every element of `Y` is an element of `E`. -/
private def covers (Y E : List ℕ) : Bool := Y.all E.contains

/-- A member of weight 1: distinct elements below `n` and the weight 1. -/
private def memberOk (n : ℕ) (T : List ℕ × ℕ) : Bool :=
  decide T.1.Nodup && T.1.all (fun e => decide (e < n)) && decide (T.2 = 1)

/-- The mask `m` gives, member by member, whether the member of `C` contains `Y`. -/
private def maskOk (Y : List ℕ) (C : List (List ℕ × ℕ)) (m : List Bool) : Bool :=
  decide (C.length = m.length) && (C.zip m).all fun p => p.2 == covers Y p.1.1

/-- The check of a certificate against a decoded instance. -/
private def check (i : ComparativeContainmentUnitWeightsInstance) (c : Certificate) : Bool :=
  i.2.1.all (memberOk i.1) && i.2.2.all (memberOk i.1) && c.1.all (fun y => decide (y < i.1)) &&
    maskOk c.1 i.2.1 c.2.1 && maskOk c.1 i.2.2 c.2.2.1 &&
    ssCheck (encodeSS (List.replicate i.2.1.length 1) c.2.2.2.1) c.2.1 &&
    ssCheck (encodeSS (List.replicate i.2.2.length 1 ++ [c.2.2.2.2]) c.2.2.2.1)
      (c.2.2.1 ++ [true])

private theorem memberOk_iff {n : ℕ} {T : List ℕ × ℕ} :
    memberOk n T = true ↔ WeightedSubsetWellFormed n T ∧ T.2 = 1 := by
  simp only [memberOk, WeightedSubsetWellFormed, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨⟨h₁, h₂, by omega⟩, h₃⟩
  · rintro ⟨⟨h₁, h₂, -⟩, h₃⟩
    exact ⟨⟨h₁, h₂⟩, h₃⟩

private theorem covers_iff {Y E : List ℕ} : covers Y E = true ↔ ∀ y ∈ Y, y ∈ E := by
  simp [covers]

private theorem maskOk_iff {Y : List ℕ} {C : List (List ℕ × ℕ)} {m : List Bool} :
    maskOk Y C m = true ↔ m = C.map fun T => covers Y T.1 := by
  rw [@eq_comm _ m, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
  simp only [maskOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun hp => (h _ hp).symm⟩
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun p hp => (h hp).symm⟩

/-- The weights that the containment mask of `Y` selects sum to the containing weight of `Y`. -/
private theorem sum_pick_covers {n : ℕ} (C : List (List ℕ × ℕ)) (Y : Finset (Fin n))
    (Yl : List ℕ) (hY : ∀ y : ℕ, y ∈ Yl ↔ ∃ k ∈ Y, (k : ℕ) = y) :
    (pick (C.map (·.2)) (C.map fun T => covers Yl T.1)).sum = containingWeight C Y := by
  induction C with
  | nil => rfl
  | cons T C ih =>
    have hc : covers Yl T.1 = true ↔ ∀ y ∈ Y, (y : ℕ) ∈ T.1 := by
      rw [covers_iff]
      constructor
      · intro h y hy
        exact h y ((hY y).mpr ⟨y, hy, rfl⟩)
      · intro h y hy
        obtain ⟨k, hk, rfl⟩ := (hY y).mp hy
        exact h k hk
    have hw : containingWeight (T :: C) Y =
        (if ∀ y ∈ Y, (y : ℕ) ∈ T.1 then T.2 else 0) + containingWeight C Y := rfl
    rw [hw, ← ih]
    simp only [List.map_cons, pick, List.headD_cons, List.tail_cons]
    by_cases h : ∀ y ∈ Y, (y : ℕ) ∈ T.1
    · rw [ite_eq_left h, hc.mpr h]
      simp
    · have h' : covers Yl T.1 = false := by simpa using mt hc.mp h
      rw [ite_eq_right h, h']
      simp

/-- Appending a number with mask bit `true` adds it to the selected sum. -/
private theorem sum_pick_append_true :
    ∀ (ws : List ℕ) (m : List Bool), m.length = ws.length → ∀ s : ℕ,
      (pick (ws ++ [s]) (m ++ [true])).sum = (pick ws m).sum + s
  | [], [], _, s => by simp [pick]
  | w :: ws, b :: m, hm, s => by
    have ih := sum_pick_append_true ws m (by simpa using hm) s
    cases b <;> simp [pick, ih, Nat.add_assoc]

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : ComparativeContainmentUnitWeightsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ ComparativeContainmentUnitWeightsFeasible i := by
  obtain ⟨n, R, S⟩ := i
  obtain ⟨Y, mR, mS, t, s⟩ := c
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    ssCheck_encode] at h
  obtain ⟨⟨⟨⟨⟨⟨hR, hS⟩, hY⟩, hmR⟩, hmS⟩, ht⟩, hs⟩ := h
  rw [maskOk_iff] at hmR hmS
  subst hmR hmS
  have hR' : ∀ T ∈ R, WeightedSubsetWellFormed n T ∧ T.2 = 1 :=
    fun T hT => memberOk_iff.mp (hR T hT)
  have hS' : ∀ T ∈ S, WeightedSubsetWellFormed n T ∧ T.2 = 1 :=
    fun T hT => memberOk_iff.mp (hS T hT)
  refine ⟨⟨⟨fun T hT => (hR' T hT).1, fun T hT => (hS' T hT).1⟩, fun T hT => (hR' T hT).2,
    fun T hT => (hS' T hT).2⟩, ?_⟩
  let Yf : Finset (Fin n) := Finset.univ.filter fun k => (k : ℕ) ∈ Y
  have hYf : ∀ y : ℕ, y ∈ Y ↔ ∃ k ∈ Yf, (k : ℕ) = y := by
    intro y
    constructor
    · intro hy
      exact ⟨⟨y, hY y hy⟩, by simp [Yf, hy], rfl⟩
    · rintro ⟨k, hk, rfl⟩
      simpa [Yf] using hk
  refine ⟨Yf, ?_⟩
  change containingWeight S Yf ≤ containingWeight R Yf
  rw [← sum_pick_covers R Yf Y hYf, ← sum_pick_covers S Yf Y hYf,
    List.map_eq_replicate_iff.mpr fun T hT => (hR' T hT).2,
    List.map_eq_replicate_iff.mpr fun T hT => (hS' T hT).2]
  rw [sum_pick_append_true _ _ (by simp) s] at hs
  omega

/-- The certificate of a set `Y`. -/
private noncomputable def certificateOf (i : ComparativeContainmentUnitWeightsInstance)
    (Y : Finset (Fin i.1)) : Certificate :=
  (Y.toList.map Fin.val, i.2.1.map (fun T => covers (Y.toList.map Fin.val) T.1),
    i.2.2.map (fun T => covers (Y.toList.map Fin.val) T.1), containingWeight i.2.1 Y,
    containingWeight i.2.1 Y - containingWeight i.2.2 Y)

/-- **Completeness.** A well-formed instance with a witness `Y` passes the certificate of `Y`. -/
private theorem check_complete {i : ComparativeContainmentUnitWeightsInstance} (hw : WellFormed i)
    {Y : Finset (Fin i.1)} (hY : containingWeight i.2.2 Y ≤ containingWeight i.2.1 Y) :
    check i (certificateOf i Y) = true := by
  obtain ⟨n, R, S⟩ := i
  obtain ⟨⟨hR, hS⟩, huR, huS⟩ := hw
  have hYl : ∀ y : ℕ, y ∈ Y.toList.map Fin.val ↔ ∃ k ∈ Y, (k : ℕ) = y := by simp
  simp only [check, certificateOf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    ssCheck_encode]
  refine ⟨⟨⟨⟨⟨⟨fun T hT => memberOk_iff.mpr ⟨hR T hT, huR T hT⟩,
    fun T hT => memberOk_iff.mpr ⟨hS T hT, huS T hT⟩⟩, ?_⟩, maskOk_iff.mpr rfl⟩,
    maskOk_iff.mpr rfl⟩, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨k, -, rfl⟩ := (hYl y).mp hy
    exact k.isLt
  · rw [← List.map_eq_replicate_iff.mpr huR]
    exact sum_pick_covers R Y _ hYl
  · rw [sum_pick_append_true _ _ (by simp), ← List.map_eq_replicate_iff.mpr huS,
      sum_pick_covers S Y _ hYl]
    dsimp only at hY ⊢
    omega

/-- The containing weight of a set that no member contains is zero. -/
private theorem containingWeight_eq_zero {n : ℕ} {C : List (List ℕ × ℕ)} {y : Fin n}
    (h : ∀ T ∈ C, (y : ℕ) ∉ T.1) : containingWeight C {y} = 0 := by
  induction C with
  | nil => rfl
  | cons T C ih =>
    have hw : containingWeight (T :: C) {y} =
        (if ∀ k ∈ ({y} : Finset (Fin n)), (k : ℕ) ∈ T.1 then T.2 else 0) +
          containingWeight C {y} := rfl
    rw [hw, ih fun T' hT' => h T' (List.mem_cons_of_mem _ hT')]
    have hT := h T List.mem_cons_self
    simp [hT]

/-- **A short witness.** A feasible instance has a witness with at most `L + 1` elements, where
`L` is the total number of elements of the members: a witness with an element outside every
member is contained in no member, and so is that element alone. -/
private theorem exists_short {i : ComparativeContainmentUnitWeightsInstance}
    (h : ComparativeContainmentUnitWeightsFeasible i) :
    ∃ Y : Finset (Fin i.1), containingWeight i.2.2 Y ≤ containingWeight i.2.1 Y ∧
      Y.card ≤ ((i.2.1 ++ i.2.2).map fun T => T.1.length).sum + 1 := by
  obtain ⟨Y, hY⟩ := h
  by_cases hU : ∀ y ∈ Y, ∃ T ∈ i.2.1 ++ i.2.2, (y : ℕ) ∈ T.1
  · refine ⟨Y, hY, ?_⟩
    have h₁ : Y.card ≤ ((i.2.1 ++ i.2.2).flatMap (·.1)).toFinset.card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun y hy => ?_) Fin.val_injective.injOn
      obtain ⟨T, hT, hyT⟩ := hU y hy
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_flatMap]
      exact ⟨T, hT, hyT⟩
    have h₂ := List.toFinset_card_le ((i.2.1 ++ i.2.2).flatMap (·.1))
    rw [List.length_flatMap] at h₂
    omega
  · push Not at hU
    obtain ⟨y, -, hy⟩ := hU
    refine ⟨{y}, ?_, by simp⟩
    rw [containingWeight_eq_zero fun T hT => hy T (List.mem_append_right _ hT),
      containingWeight_eq_zero fun T hT => hy T (List.mem_append_left _ hT)]

/-! ### Normalized frames and lists of ones -/

-- The scan that normalizes a binary payload (`normalizeNat`): it copies the bits and appends
-- `true` after a final `false`; the state is the last bit read. Copy of the private `natStep`,
-- `natFinish`, `scan_nat_aux` and `scan_nat` of `KAnonymityMemNP.lean`, renamed.
private def normStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def normFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

private theorem scan_norm_aux (p : List Bool) (q : Option Bool) :
    scan normStep normFinish q p = p ++ normFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, normStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_norm (p : List Bool) : scan normStep normFinish none p = normalizeNat p := by
  rw [scan_norm_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [normFinish]
  | some b => cases b <;> simp [normFinish]

/-- The frames of a raw bit string, each payload normalized. -/
private def normFrames : List Bool → List Bool := frameMap normStep normFinish none

/-- A raw list of numbers, normalized frame by frame, is the canonical encoding of its decoding. -/
private theorem normFrames_of_decode {r : List Bool} {E : List ℕ} (h : bitDecode r = some E) :
    normFrames r = bitEncode E := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb, normFrames, frameMap_frames, encode_decoded_nat_blocks]
  simp only [scan_norm]

-- A decoded list is the concatenation of the frames of raw payloads, one per element, each
-- decoding to its element. Copy of the forward direction of the private `bitDecode_list_iff` of
-- `KAnonymityMemNP.lean`; `EnvyFreeAllocation/Membership.lean` and
-- `CombinatorialAuctionWinnerDetermination/Membership.lean` carry it as the private
-- `decode_list_some`.
private theorem list_parts {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hps, List.mapM_eq_some_iff_forall₂.mp hm⟩

/-- A raw list of Booleans, with its frames removed, is its decoding. -/
private theorem unframeBits_of_decode {r : List Bool} {bs : List Bool}
    (h : bitDecode r = some bs) : unframeBits r = bs := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  have hps : ps = bs.map fun b => [b] := by
    clear h
    induction hf with
    | nil => rfl
    | cons hb _ ih => rw [bool_eq_of_decode hb, ih]; rfl
  subst hps
  exact unframeBits_encode bs

-- Adapted from the private `canon_iff` of `KAnonymityMemNP.lean`.
/-- On canonical frames, the multiplicity check with bound two is distinctness. -/
private theorem countCheck_encode (E : List ℕ) :
    FrameCount.countCheck false (bitEncode E) [true, true] = decide E.Nodup := by
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  change FrameCount.countCheck false ((E.map encodeNat).map delimit).flatten [true, true] = _
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ E
    · have := h a ha
      simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
        not_le] at this
      omega
    · simp [List.count_eq_zero_of_not_mem ha]
  · intro h a _
    have := h a
    simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
    omega

-- The list of ones follows the private `guardInput` and `lengthGuard_spec` of
-- `LongestCommonSubsequenceLongestCommonSubsequenceMemNP.lean`.
/-- On a raw list of members, one framed `1` per frame gives the canonical frames of a list of
ones, one per member. -/
private theorem marks_of_decode {r : List Bool} {C : List (List ℕ × ℕ)}
    (h : bitDecode r = some C) :
    marks (delimit (encodeNat 1)) r =
      (List.replicate C.length 1).flatMap fun a => delimit (encodeNat a) := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  rw [marks_frames, hf.length_eq]
  generalize C.length = k
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-! ### The check on raw bit strings -/

-- `verify`, `verify_of_decode` and `polyVerify` follow the private ones of
-- `ConjunctiveBooleanQueryMemNP.lean`.

/-- A number `e` below `N`, read on `delimit N ++ e`. -/
private def ltRaw (N e : List Bool) : Bool := decide (decodeNat e < decodeNat N)

/-- A member `m = delimit E ++ w`, read on `delimit N ++ m`: the elements of `E`, normalized, are
distinct and below `N`, and the weight `w` is 1. -/
private def memberOkRaw (N m : List Bool) : Bool :=
  FrameCount.countCheck false (normFrames (firstFrame m)) [true, true] &&
    allF ltRaw N (firstFrame m) && decide (decodeNat (afterFrame m) = 1)

/-- Equal numbers, read on `delimit y ++ e`. -/
private def eqRaw (y e : List Bool) : Bool := decodeNat y == decodeNat e

/-- A number `y` among the elements of `E`, read on `delimit E ++ y`. -/
private def occursRaw (E y : List Bool) : Bool := anyF eqRaw y E

/-- The mask bit `b` of a member `m` says whether `m` contains `Y`, read on
`delimit Y ++ delimit m ++ b`. -/
private def maskRaw (Y m b : List Bool) : Bool :=
  b.headD false == allF occursRaw (firstFrame m) Y

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF memberOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    allF memberOkRaw (firstFrame x) (afterFrame (afterFrame x)) &&
    allF ltRaw (firstFrame x) (firstFrame w) &&
    all2 maskRaw (firstFrame w) (firstFrame (afterFrame x)) (firstFrame (afterFrame w)) &&
    all2 maskRaw (firstFrame w) (afterFrame (afterFrame x))
      (firstFrame (afterFrame (afterFrame w))) &&
    ssCheck (delimit (normalizeNat (firstFrame (afterFrame (afterFrame (afterFrame w))))) ++
        marks (delimit (encodeNat 1)) (firstFrame (afterFrame x)))
      (unframeBits (firstFrame (afterFrame w))) &&
    ssCheck (delimit (normalizeNat (firstFrame (afterFrame (afterFrame (afterFrame w))))) ++
        (marks (delimit (encodeNat 1)) (afterFrame (afterFrame x)) ++
          delimit (normalizeNat (afterFrame (afterFrame (afterFrame (afterFrame w)))))))
      (unframeBits (firstFrame (afterFrame (afterFrame w))) ++ [true])

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ComparativeContainmentUnitWeightsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem memberOkRaw_eq (N m : List Bool) {T : List ℕ × ℕ} (hm : bitDecode m = some T) :
    memberOkRaw N m = memberOk (decodeNat N) T := by
  obtain ⟨E, wv⟩ := T
  obtain ⟨hE, hw⟩ := decode_pair_fields hm
  simp only [memberOkRaw, memberOk, normFrames_of_decode hE, countCheck_encode]
  rw [allF_decode hE (Q := fun e => decide (e < decodeNat N))
    (fun e v he => by rw [ltRaw, Option.some.inj he]), ← Option.some.inj hw]

private theorem maskRaw_eq (Yw m bb : List Bool) {Y : List ℕ} {T : List ℕ × ℕ} {b : Bool}
    (hY : bitDecode Yw = some Y) (hm : bitDecode m = some T) (hb : bitDecode bb = some b) :
    maskRaw Yw m bb = (b == covers Y T.1) := by
  obtain ⟨E, wv⟩ := T
  obtain ⟨hE, -⟩ := decode_pair_fields hm
  rw [maskRaw, bool_eq_of_decode hb, covers, List.headD_cons]
  congr 1
  refine allF_decode hY fun y v hy => ?_
  rw [occursRaw, ← List.any_beq]
  refine anyF_decode hE fun e u he => ?_
  rw [eqRaw, Option.some.inj hy, Option.some.inj he]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ComparativeContainmentUnitWeightsInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, R, S⟩ := i
  obtain ⟨Y, mR, mS, t, s⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hR, hS⟩ := decode_pair_fields hx₁
  obtain ⟨hY, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hmR, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hmS, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨ht, hs⟩ := decode_pair_fields hw₃
  have hRR : delimit (encodeNat t) ++
      (List.replicate R.length 1).flatMap (fun a => delimit (encodeNat a)) =
      encodeSS (List.replicate R.length 1) t := rfl
  have hSS : delimit (encodeNat t) ++
      ((List.replicate S.length 1).flatMap (fun a => delimit (encodeNat a)) ++
        delimit (encodeNat s)) = encodeSS (List.replicate S.length 1 ++ [s]) t := by
    simp [encodeSS, List.flatMap_append]
  simp only [checkRaw, check, marks_of_decode hR, marks_of_decode hS,
    unframeBits_of_decode hmR, unframeBits_of_decode hmS, normalizeNat_eq_encode_decode,
    Option.some.inj ht, Option.some.inj hs, hRR, hSS]
  rw [allF_decode hR (fun m T hm => memberOkRaw_eq _ m hm),
    allF_decode hS (fun m T hm => memberOkRaw_eq _ m hm),
    allF_decode hY (Q := fun v => decide (v < decodeNat (firstFrame x)))
      (fun y v hy => by rw [ltRaw, Option.some.inj hy]),
    all2_decode hR hmR (fun m bb T b hm hb => maskRaw_eq _ m bb hY hm hb),
    all2_decode hS hmS (fun m bb T b hm hb => maskRaw_eq _ m bb hY hm hb),
    Option.some.inj hN]
  rfl

private theorem verify_of_decode {x w : List Bool}
    {i : ComparativeContainmentUnitWeightsInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun q => checkRaw (X q) (W q) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hm : IsPolyTime (marks (delimit (encodeNat 1))) := polyBlocks _ _ _
  have hLt : IsPolyTime fun s => ltRaw (firstFrame s) (afterFrame s) := polyNatLt hA hF
  have hOne : IsPolyTime fun s => decide (decodeNat (afterFrame (afterFrame s)) = 1) :=
    polyNatEq (hA.comp hA) (polyConst [true])
  have hMember : IsPolyTime fun s => memberOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and
      ((polyPair ((hA.comp hF).comp (polyFrameMap normStep normFinish none))
        (polyConst [true, true])).comp
        (FrameCount.isPolyTime_countCheck false))
      (polyAllF hLt hF (hA.comp hF))) hOne
  have hOcc : IsPolyTime fun s => occursRaw (firstFrame s) (afterFrame s) :=
    polyAnyF (polyNatEq hF hA) hA hF
  have hMask : IsPolyTime fun s => maskRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyHead (hA.comp hA)) (polyAllF hOcc ((hA.comp hF).comp hF) hF)
  have hN := hX.comp hF
  have hR := (hX.comp hA).comp hF
  have hS := (hX.comp hA).comp hA
  have hY := hW.comp hF
  have hmR := (hW.comp hA).comp hF
  have hmS := ((hW.comp hA).comp hA).comp hF
  have ht := (((hW.comp hA).comp hA).comp hA).comp hF
  have hs := (((hW.comp hA).comp hA).comp hA).comp hA
  have hSSR := (polyPair (polyPack (ht.comp hn) (hR.comp hm)) (hmR.comp hu)).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hSSS := (polyPair (polyPack (ht.comp hn) (polyAppend (hS.comp hm)
    ((hs.comp hn).comp polyDelimit))) (polyAppend (hmS.comp hu) (polyConst [true]))).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyAllF hMember hN hR) (polyAllF hMember hN hS))
      (polyAllF hLt hN hY)) (polyAll2 hMask hY hR hmR)) (polyAll2 hMask hY hS hmS)) hSSR) hSSS

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hmember : PolyDecodable (List ℕ × ℕ) :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat
  have hinst : PolyDecodable ComparativeContainmentUnitWeightsInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hmember) (polyDecodable_list hmember))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      (polyDecodable_list polyDecodable_bool) (polyDecodable_prod
        (polyDecodable_list polyDecodable_bool) (polyDecodable_prod polyDecodable_nat
          polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of an instance whose members of `R` have
weight 1, the certificate of a set `Y` with at most `L + 1` elements, `L` the total number of
elements of the members, is at most `12 (|x| + 1)²` bits long. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : ComparativeContainmentUnitWeightsInstance} (hx : bitDecode x = some i)
    (hu : ∀ T ∈ i.2.1, T.2 = 1) {Y : Finset (Fin i.1)}
    (hY : Y.card ≤ ((i.2.1 ++ i.2.2).map fun T => T.1.length).sum + 1) :
    (bitEncode (certificateOf i Y)).length ≤ 12 * (x.length + 1) ^ 2 := by
  obtain ⟨n, R, S⟩ := i
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Rp, Sp, rfl, hRp, hSp⟩ := decoded_pair_parts hr₁
  have en : decodeNat Np = n := Option.some.inj hNp
  dsimp only at hY hu ⊢
  -- The members list at most one element per bit.
  have hlen {C : List (List ℕ × ℕ)} {Cp : List Bool} (hC : bitDecode Cp = some C) :
      (C.map fun T => T.1.length).sum ≤ Cp.length := by
    refine sum_le_of_decode (fun T => T.1.length) (fun b T hb => ?_) hC
    obtain ⟨Eb, wb, rfl, hEb, -⟩ := decoded_pair_parts hb
    have := decoded_list_length_le hEb
    simp only [List.length_append, length_delimit]
    omega
  have hR := decoded_list_length_le hRp
  have hS := decoded_list_length_le hSp
  have hLR := hlen hRp
  have hLS := hlen hSp
  -- The size `n` has at most `|Np| + 1` bits, as the private `size_decodeNat_le` of
  -- `ConjunctiveBooleanQueryMemNP.lean` shows.
  have hsn : n.size ≤ Np.length + 1 := by
    rw [← en, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  -- The count `t` is at most the number of members of `R`, and the slack `s ≤ t`.
  have ht : containingWeight R Y ≤ R.length := by
    have h := List.sum_le_length_nsmul
      (R.map fun T => if ∀ y ∈ Y, (y : ℕ) ∈ T.1 then T.2 else 0) 1 fun a ha => by
        obtain ⟨T, hT, rfl⟩ := List.mem_map.mp ha
        have := hu T hT
        split_ifs <;> omega
    simpa [containingWeight] using h
  have htsize : (containingWeight R Y).size ≤ R.length :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans ht
  have hssize : (containingWeight R Y - containingWeight S Y).size ≤
      (containingWeight R Y).size :=
    Nat.size_le_size (Nat.sub_le _ _)
  -- The set `Y`.
  have hYl : (bitEncode (Y.toList.map Fin.val)).length ≤
      (Y.toList.map Fin.val).length * (2 * n.size + 1) :=
    list_nat_encode_length_le _ _ fun y hy => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hy
      exact Nat.size_le_size k.isLt.le
  have hcard : (Y.toList.map Fin.val).length = Y.card := by simp
  rw [List.map_append, List.sum_append] at hY
  have he : (bitEncode (certificateOf (n, R, S) Y)).length =
      2 * (bitEncode (Y.toList.map Fin.val)).length + 1 +
        (2 * (3 * R.length) + 1 + (2 * (3 * S.length) + 1 +
          (2 * (containingWeight R Y).size + 1 +
            (containingWeight R Y - containingWeight S Y).size))) := by
    change (delimit (bitEncode (Y.toList.map Fin.val)) ++ (delimit (bitEncode
      (R.map fun T => covers (Y.toList.map Fin.val) T.1)) ++ (delimit (bitEncode
        (S.map fun T => covers (Y.toList.map Fin.val) T.1)) ++
          (delimit (encodeNat (containingWeight R Y)) ++
            encodeNat (containingWeight R Y - containingWeight S Y))))).length = _
    simp only [List.length_append, length_delimit, length_bitEncode_bits, List.length_map,
      BinaryNatEncoding.length_encodeNat]
  rw [he]
  simp only [List.length_append, length_delimit]
  have hYb : (Y.toList.map Fin.val).length * (2 * n.size + 1) ≤
      (Rp.length + Sp.length + 1) * (2 * Np.length + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **COMPARATIVE CONTAINMENT with unit weights belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem comparativeContainmentUnitWeights_mem_NP :
    comparativeContainmentUnitWeightsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ComparativeContainmentUnitWeightsInstance) x with
  | none =>
    simp [comparativeContainmentUnitWeightsDec, hx, verify]
  | some i =>
    simp only [comparativeContainmentUnitWeightsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨Y, hY, hcard⟩ := exists_short hf
      refine ⟨bitEncode (certificateOf i Y), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw.2.1 hcard
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hY
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ComparativeContainmentUnitWeights
