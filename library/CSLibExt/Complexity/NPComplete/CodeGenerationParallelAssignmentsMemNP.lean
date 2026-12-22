/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsDefs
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
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# CODE GENERATION FOR PARALLEL ASSIGNMENTS belongs to NP

A certificate is a triple `(pos, mark, s)` of two lists of natural numbers and a natural number.
The certificate of an order `π` of the variables (`certificateOf`) lists in `pos` the position
`π⁻¹(v)` at which the assignment of each variable `v` runs, lists in `mark` the weight `1` for
each variable whose position is counted and `0` for the others, and sets `s` to `K` minus the
number of counted positions (`0` if that number exceeds `K`).

The check `check i c` asks that the instance is well formed; that `pos` lists `n` distinct
numbers below `n`, so that it describes an order of the variables; that `mark` has `n` entries;
that each operand `v` of each assignment `u` has a nonzero weight or a position in `pos` not
below that of `u`; and that the weights and `s` sum to `K`. For the order that `pos` describes,
the variables with a nonzero weight then include the variable of every counted position, and
they are at most `K` in number.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with an
  order that has at most `K` counted positions, and an order with at most `K` counted positions
  of a well-formed instance passes its certificate, which has at most `9 (|x| + 1)²` bits on an
  encoding `x` (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`). Distinctness is the
  frame-multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the
  normalized numbers, and the sum is the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck` with every number selected. `checkRaw_eq` relates
  the raw check to `check`.
* `codeGenerationParallelAssignments_mem_NP`: CODE GENERATION FOR PARALLEL ASSIGNMENTS belongs
  to NP.

## Implementation notes

The layout follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`: a check on
decoded instances, the same check on raw bit strings, and a verifier that tests decoding and runs
the raw check. The verifier layer (`verify`, `verify_of_decode`, `polyVerify`) is adapted from the
private declarations of the same names there, and the proof of
`codeGenerationParallelAssignments_mem_NP` follows that of `conjunctiveBooleanQuery_mem_NP`.
`normStep`, `normFinish` and `scan_norm` are adapted from the private `natStep`, `natFinish`,
`scan_nat_aux` and `scan_nat` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, with a Boolean
state that records whether the last bit read is `false`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignments

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyPair polyAppend polyDelimit)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- A certificate `(pos, mark, s)`: positions `pos`, weights `mark` and a slack `s`. -/
private abbrev Certificate := List ℕ × List ℕ × ℕ

/-- An operand `v` of an assignment at position `pu`: its own assignment does not run before
position `pu`, or its weight is nonzero. -/
private def readOk (pos mark : List ℕ) (pu v : ℕ) : Bool :=
  !decide (pos.getD v 0 < pu) || !decide (mark.getD v 0 = 0)

/-- The check of a certificate against a decoded instance. -/
private def check (i : CodeGenerationParallelAssignmentsInstance) (c : Certificate) : Bool :=
  decide (i.2.1.length = i.1) &&
    i.2.1.all (fun b => decide b.Nodup && b.all fun v => decide (v < i.1)) &&
    decide (0 < i.2.2) &&
    decide (c.1.length = i.1) && c.1.all (fun p => decide (p < i.1)) && decide c.1.Nodup &&
    decide (c.2.1.length = i.1) &&
    (decide (i.2.1.length = c.1.length) &&
      (i.2.1.zip c.1).all fun p => p.1.all (readOk c.1 c.2.1 p.2)) &&
    decide ((c.2.1 ++ [c.2.2]).sum = i.2.2)

/-- The number of entries of a list of natural numbers that are nonzero is at most its sum. -/
private theorem card_ne_zero_le_sum {n : ℕ} (l : List ℕ) (hl : l.length = n) :
    (Finset.univ.filter fun v : Fin n => l.getD v 0 ≠ 0).card ≤ l.sum := by
  subst hl
  calc (Finset.univ.filter fun v : Fin l.length => l.getD v 0 ≠ 0).card
      ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin l.length => l.getD v 0 ≠ 0), l.getD v 0 := by
        simpa using Finset.card_nsmul_le_sum _ (fun v : Fin l.length => l.getD v 0) 1
          (fun v hv => Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hv).2)
    _ ≤ ∑ v : Fin l.length, l.getD v 0 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = l.sum := by
        rw [← Fin.sum_univ_getElem l]
        exact Finset.sum_congr rfl fun v _ => List.getD_eq_getElem _ _ v.2

/-- **Soundness.** A passing certificate gives a well-formed instance with an order of at most
`K` counted positions. -/
private theorem check_sound {i : CodeGenerationParallelAssignmentsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ CodeGenerationParallelAssignmentsFeasible i := by
  obtain ⟨n, B, K⟩ := i
  obtain ⟨pos, mark, s⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hBn, hrows⟩, hK⟩, hpn⟩, hplt⟩, hnd⟩, hmn⟩, -, hreads⟩, hsum⟩ := h
  refine ⟨⟨hBn, hrows, hK⟩, ?_⟩
  -- `pos` sends each variable to its position; it is injective, so it is an order.
  let σ : Fin n → Fin n := fun v =>
    ⟨pos[(v : ℕ)]'(hpn ▸ v.2), hplt _ (List.getElem_mem _)⟩
  have hσ : Function.Injective σ := by
    intro a b hab
    simp only [σ, Fin.mk.injEq] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
  have hpos : ∀ p : Fin n, pos.getD (e.symm p : ℕ) 0 = p := by
    intro p
    have he : σ (e.symm p) = p := e.apply_symm_apply p
    rw [List.getD_eq_getElem _ _ (by rw [hpn]; exact (e.symm p).2)]
    exact congrArg Fin.val he
  refine ⟨e.symm, ?_⟩
  -- The variable of every counted position has a nonzero weight.
  have hsub : (fun p => e.symm p) ''
      {p : Fin n | ∃ q, p < q ∧ ((e.symm p : ℕ) ∈ B.getD (e.symm q) [])} ⊆
        ↑(Finset.univ.filter fun v : Fin n => mark.getD v 0 ≠ 0) := by
    rintro _ ⟨p, ⟨q, hpq, hmem⟩, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    change mark.getD (e.symm p : ℕ) 0 ≠ 0
    have hu : ((e.symm q : Fin n) : ℕ) < (B.zip pos).length := by
      simp [hBn, hpn]
    have hz := hreads _ (List.getElem_mem hu)
    rw [List.getElem_zip] at hz
    rw [List.getD_eq_getElem _ _ (by rw [hBn]; exact (e.symm q).2)] at hmem
    have hr := hz _ hmem
    have hq : pos[((e.symm q : Fin n) : ℕ)]'(by rw [hpn]; exact (e.symm q).2) = q := by
      rw [← List.getD_eq_getElem _ 0]
      exact hpos q
    simp only [readOk, hq, hpos p, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt] at hr
    rcases hr with hr | hr
    · exact absurd hpq (not_lt.mpr (Fin.le_iff_val_le_val.mpr hr))
    · exact hr
  calc {p : Fin n | ∃ q, p < q ∧ ((e.symm p : ℕ) ∈ B.getD (e.symm q) [])}.ncard
      = ((fun p => e.symm p) '' {p : Fin n | ∃ q, p < q ∧
          ((e.symm p : ℕ) ∈ B.getD (e.symm q) [])}).ncard :=
        (Set.ncard_image_of_injective _ e.symm.injective).symm
    _ ≤ (↑(Finset.univ.filter fun v : Fin n => mark.getD v 0 ≠ 0) : Set (Fin n)).ncard :=
        Set.ncard_le_ncard hsub
    _ = (Finset.univ.filter fun v : Fin n => mark.getD v 0 ≠ 0).card := Set.ncard_coe_finset _
    _ ≤ mark.sum := card_ne_zero_le_sum mark hmn
    _ ≤ K := by
        rw [← hsum, List.sum_append]
        exact Nat.le_add_right _ _

open Classical in
/-- The certificate of an order `π`: the position `π⁻¹(v)` of each variable `v`, the weight `1`
for the variables of the counted positions and `0` for the others, and the bound minus the
number of counted positions. -/
private noncomputable def certificateOf (i : CodeGenerationParallelAssignmentsInstance)
    (π : Equiv.Perm (Fin i.1)) : Certificate :=
  (List.ofFn fun v => (π.symm v : ℕ),
    List.ofFn fun v => if ∃ q, π.symm v < q ∧ ((v : ℕ) ∈ i.2.1.getD (π q) []) then 1 else 0,
    i.2.2 - {p : Fin i.1 | ∃ q, p < q ∧ ((π p : ℕ) ∈ i.2.1.getD (π q) [])}.ncard)

/-- **Completeness.** An order with at most `K` counted positions of a well-formed instance passes
its certificate. -/
private theorem check_complete {i : CodeGenerationParallelAssignmentsInstance} (hw : WellFormed i)
    (π : Equiv.Perm (Fin i.1))
    (hπ : {p : Fin i.1 | ∃ q, p < q ∧ ((π p : ℕ) ∈ i.2.1.getD (π q) [])}.ncard ≤ i.2.2) :
    check i (certificateOf i π) = true := by
  classical
  obtain ⟨n, B, K⟩ := i
  obtain ⟨hBn, hrows, hK⟩ := hw
  dsimp only at hBn hrows hK π hπ ⊢
  set S := {p : Fin n | ∃ q, p < q ∧ ((π p : ℕ) ∈ B.getD (π q) [])}
  set pos := List.ofFn fun v : Fin n => (π.symm v : ℕ) with hpos
  set mark := List.ofFn fun v : Fin n =>
    if ∃ q, π.symm v < q ∧ ((v : ℕ) ∈ B.getD (π q) []) then 1 else 0 with hmark
  have hc : certificateOf (n, B, K) π = (pos, mark, K - S.ncard) := rfl
  -- The weights sum to the number of counted positions.
  have hcount : mark.sum = S.ncard := by
    rw [hmark, List.sum_ofFn, Set.ncard_eq_toFinset_card', ← Equiv.sum_comp π]
    simp only [Equiv.symm_apply_apply, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext p
    simp [S]
  have hposn : pos.length = n := List.length_ofFn
  have hmarkn : mark.length = n := List.length_ofFn
  have hposv : ∀ v (hv : v < n), pos.getD v 0 = (π.symm ⟨v, hv⟩ : ℕ) := by
    intro v hv
    simp [pos, List.getD_eq_getElem?_getD, hv]
  rw [hc]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hBn, hrows⟩, hK⟩, hposn⟩, ?_⟩, ?_⟩, hmarkn⟩, ⟨by rw [hBn, hposn], ?_⟩⟩, ?_⟩
  · intro p hp
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
    exact (π.symm v).2
  · rw [hpos, List.nodup_ofFn]
    exact fun a b hab => π.symm.injective (Fin.ext hab)
  · intro pr hpr v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hpr
    have hkn : k < n := by simpa [hBn, hposn] using hk
    rw [List.getElem_zip] at hv ⊢
    have hvn : v < n := (hrows _ (List.getElem_mem _)).2 v hv
    have hpk : pos[k] = (π.symm ⟨k, hkn⟩ : ℕ) := by
      rw [← List.getD_eq_getElem _ 0]
      exact hposv k hkn
    simp only [readOk, hpk, hposv v hvn, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    by_cases hle : (π.symm ⟨k, hkn⟩ : ℕ) ≤ (π.symm ⟨v, hvn⟩ : ℕ)
    · exact Or.inl hle
    · right
      have hex : ∃ q, π.symm ⟨v, hvn⟩ < q ∧ (v ∈ B.getD (π q) []) := by
        refine ⟨π.symm ⟨k, hkn⟩, lt_of_not_ge (fun h => hle (Fin.le_iff_val_le_val.mp h)), ?_⟩
        rw [Equiv.apply_symm_apply, List.getD_eq_getElem _ _ (by rw [hBn]; exact hkn)]
        exact hv
      simpa [mark, List.getD_eq_getElem?_getD, hvn] using hex
  · rw [List.sum_append, hcount, List.sum_singleton]
    omega

/-! ### The check on raw bit strings -/

-- Adapted from the private `natStep` of `KAnonymityMemNP.lean`.
/-- One step of the scan that copies a payload and records whether its last bit is `false`. -/
private def normStep (_ : Bool) (b : Bool) : Bool × List Bool := (!b, [b])

-- Adapted from the private `natFinish` of `KAnonymityMemNP.lean`.
/-- The end of that scan: a payload whose last bit is `false` gets a final bit `true`. -/
private def normFinish (q : Bool) : List Bool := if q then [true] else []

/-- The payload of every frame, normalized as a binary natural number. -/
private def normFrames : List Bool → List Bool :=
  FrameMap.frameMap normStep normFinish false

-- Adapted from the private `scan_nat_aux` and `scan_nat` of `KAnonymityMemNP.lean`.
/-- The scan normalizes the payload as a binary natural number. -/
private theorem scan_norm (p : List Bool) :
    scan normStep normFinish false p = FramedCNF.normalizeNat p := by
  -- From any state `q`, the scan copies `p` and ends in the state of the last bit of `p`, or in
  -- `q` if `p` is empty.
  have hscan (q : Bool) :
      scan normStep normFinish q p = p ++ normFinish ((p.getLast?.map (!·)).getD q) := by
    induction p generalizing q with
    | nil => rfl
    | cons b p ih =>
      rw [scan, ih]
      cases p with
      | nil => rfl
      | cons c p => simp [normStep, List.getLast?_cons]
  rw [hscan, FramedCNF.normalizeNat]
  rcases p.getLast? with _ | _ | _ <;> simp [normFinish]

/-- On a list of natural numbers, `normFrames` writes the canonical encoding. -/
private theorem normFrames_eq {x : List Bool} {as : List ℕ} (h : bitDecode x = some as) :
    normFrames x = bitEncode as := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb, normFrames, FrameMap.frameMap_frames, encode_decoded_nat_blocks]
  simp only [scan_norm]

/-- On a list of natural numbers, the multiplicity check on the normalized frames says that the
numbers are distinct. -/
private theorem countCheck_normFrames {x : List Bool} {as : List ℕ} (h : bitDecode x = some as) :
    FrameCount.countCheck false (normFrames x) [true, true] = decide as.Nodup := by
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [normFrames_eq h]
  change FrameCount.countCheck false (((as.map encodeNat).map delimit).flatten) [true, true] = _
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit, Bool.eq_iff_iff, List.all_eq_true,
    decide_eq_true_iff, ← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
  constructor
  · intro hc s
    by_cases hs : s ∈ as.map encodeNat
    · have := hc s hs
      omega
    · rw [List.count_eq_zero_of_not_mem hs]
      omega
  · intro hc s _
    have := hc s
    omega

/-- On a list `as` of natural numbers, the value of the frame at a binary index `j` is the entry
of `as` at the value of `j`, and `0` past its end. -/
private theorem decodeNat_frameAt {x : List Bool} {as : List ℕ} (h : bitDecode x = some as)
    (j : List Bool) : decodeNat (frameAt j x) = as.getD (decodeNat j) 0 := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [frameAt, hb]
  by_cases hj : decodeNat j < bs.length
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simpa using hj),
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (not_lt.mp hj), List.getD_eq_default _ _ (by simpa using hj)]
    rfl

private theorem isEmpty_eq (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, decodeNat_eq_zero_iff]

/-- An operand `v`, read on `delimit (delimit P ++ M) ++ pu`, for the positions `P` and the
weights `M`. -/
private def readRaw (c v : List Bool) : Bool :=
  !decide (decodeNat (frameAt v (firstFrame (firstFrame c))) < decodeNat (afterFrame c)) ||
    !(frameAt v (afterFrame (firstFrame c))).isEmpty

/-- The operands `b` of an assignment at position `pu`, read on `delimit P ++ M`. -/
private def rowRaw (c b pu : List Bool) : Bool :=
  allF readRaw (delimit c ++ pu) b

/-- An operand set `b` of distinct variables below the value of `N`. -/
private def operandsOkRaw (N b : List Bool) : Bool :=
  FrameCount.countCheck false (normFrames b) [true, true] &&
    allF (fun N v => decide (decodeNat v < decodeNat N)) N b

/-- The SUBSET-SUM instance of the weights `M` and the slack `s`, with target the value of `K`. -/
private def budgetRaw (K M s : List Bool) : List Bool :=
  delimit (FramedCNF.normalizeNat K) ++ (normFrames M ++ delimit (FramedCNF.normalizeNat s))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  frameCountEq (firstFrame x) (firstFrame (afterFrame x)) &&
    allF operandsOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    !(afterFrame (afterFrame x)).isEmpty &&
    frameCountEq (firstFrame x) (firstFrame w) &&
    allF (fun N p => decide (decodeNat p < decodeNat N)) (firstFrame x) (firstFrame w) &&
    FrameCount.countCheck false (normFrames (firstFrame w)) [true, true] &&
    frameCountEq (firstFrame x) (firstFrame (afterFrame w)) &&
    all2 rowRaw (delimit (firstFrame w) ++ firstFrame (afterFrame w))
      (firstFrame (afterFrame x)) (firstFrame w) &&
    Karp.SSVerify.ssCheck
      (budgetRaw (afterFrame (afterFrame x)) (firstFrame (afterFrame w))
        (afterFrame (afterFrame w)))
      (FrameMap.frameMarks (firstFrame (afterFrame w)) ++ [true])

/-! ### The raw check reads the decoded instance -/

private theorem readRaw_eq (P M pu v : List Bool) {pos mark : List ℕ}
    (hP : bitDecode P = some pos) (hM : bitDecode M = some mark) :
    readRaw (delimit (delimit P ++ M) ++ pu) v = readOk pos mark (decodeNat pu) (decodeNat v) := by
  simp only [readRaw, readOk, firstFrame_delimit, afterFrame_delimit, decodeNat_frameAt hP,
    decodeNat_frameAt hM, isEmpty_eq]

private theorem rowRaw_eq (P M b pu : List Bool) {pos mark bl : List ℕ}
    (hP : bitDecode P = some pos) (hM : bitDecode M = some mark) (hb : bitDecode b = some bl) :
    rowRaw (delimit P ++ M) b pu = bl.all (readOk pos mark (decodeNat pu)) := by
  rw [rowRaw, allF_decode hb]
  intro v e hv
  rw [readRaw_eq P M pu v hP hM, (Option.some.inj hv : decodeNat v = e)]

private theorem operandsOkRaw_eq (N b : List Bool) {bl : List ℕ} (hb : bitDecode b = some bl) :
    operandsOkRaw N b = (decide bl.Nodup && bl.all fun v => decide (v < decodeNat N)) := by
  rw [operandsOkRaw, countCheck_normFrames hb, allF_decode hb]
  intro v e hv
  rw [(Option.some.inj hv : decodeNat v = e)]

private theorem budgetRaw_eq (K M s : List Bool) {mark : List ℕ} (hM : bitDecode M = some mark) :
    Karp.SSVerify.ssCheck (budgetRaw K M s) (FrameMap.frameMarks M ++ [true]) =
      decide ((mark ++ [decodeNat s]).sum = decodeNat K) := by
  have hb := hM
  rw [decode_list_nat] at hb
  obtain ⟨bs, hbs, hmark⟩ := Option.map_eq_some_iff.mp hb
  have hE : bitEncode mark = mark.flatMap fun a => delimit (encodeNat a) := by
    change ((mark.map bitEncode).map delimit).flatten = _
    rw [List.map_map]
    rfl
  have hinst : budgetRaw K M s = Karp.encodeSS (mark ++ [decodeNat s]) (decodeNat K) := by
    rw [budgetRaw, normFrames_eq hM, FramedCNF.normalizeNat_eq_encode_decode,
      FramedCNF.normalizeNat_eq_encode_decode, Karp.encodeSS, List.flatMap_append, hE]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hmask : FrameMap.frameMarks M ++ [true] =
      List.replicate (mark ++ [decodeNat s]).length true := by
    rw [blocks_decode_sound hbs, FrameMap.frameMarks_frames, ← hmark]
    simp [List.replicate_succ']
  rw [hinst, hmask, Bool.eq_iff_iff, Karp.SSVerify.ssCheck_encode,
    SSVerifierSum.pick_all _ _ le_rfl, decide_eq_true_iff]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : CodeGenerationParallelAssignmentsInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, B, K⟩ := i
  obtain ⟨pos, mark, s⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hB, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hP, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hM, hs⟩ := decode_pair_fields hw₁
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have es : decodeNat (afterFrame (afterFrame w)) = s := Option.some.inj hs
  simp only [checkRaw, check]
  rw [frameCountEq_decode hB, allF_decode hB (fun b bl hb => operandsOkRaw_eq _ b hb),
    frameCountEq_decode hP, allF_decode hP (fun p e hp => by
      rw [(Option.some.inj hp : decodeNat p = e)]),
    countCheck_normFrames hP, frameCountEq_decode hM,
    all2_decode hB hP (fun b pu bl e hb hpu => by
      rw [rowRaw_eq _ _ b pu hP hM hb, (Option.some.inj hpu : decodeNat pu = e)]),
    budgetRaw_eq _ _ _ hM, isEmpty_eq, en, eK, es]
  simp only [Nat.pos_iff_ne_zero, ne_eq, decide_not]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hNorm : IsPolyTime normFrames := FrameMap.polyFrameMap _ _ _
  have hMarks : IsPolyTime FrameMap.frameMarks := polyScan _ _ _
  have hLt : IsPolyTime fun s => decide (decodeNat (afterFrame s) < decodeNat (firstFrame s)) :=
    polyNatLt hA hF
  have hDistinct {f : List Bool → List Bool} (hf : IsPolyTime f) :
      IsPolyTime fun s => FrameCount.countCheck false (normFrames (f s)) [true, true] :=
    (polyPair (hf.comp hNorm) (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
      [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  have hOperands : IsPolyTime fun s => operandsOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (hDistinct hA) (polyAllF hLt hF hA)
  have hRead : IsPolyTime fun s => readRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatLt (polyFrameAt hA ((hF.comp hF).comp hF)) (hF.comp hA)))
      (polyNotB ((polyFrameAt hA ((hF.comp hF).comp hA)).comp polyIsEmpty))
  have hRow : IsPolyTime fun s =>
      rowRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAllF hRead (polyPack hF (hA.comp hA)) (hA.comp hF)
  have hN := hX.comp hF
  have hB := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hP := hW.comp hF
  have hM := (hW.comp hA).comp hF
  have hS := (hW.comp hA).comp hA
  have hNat := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hBudget : IsPolyTime fun s => Karp.SSVerify.ssCheck
      (budgetRaw (afterFrame (afterFrame (X s))) (firstFrame (afterFrame (W s)))
        (afterFrame (afterFrame (W s))))
      (FrameMap.frameMarks (firstFrame (afterFrame (W s))) ++ [true]) :=
    (polyPair (polyPack (hK.comp hNat)
        (polyAppend (hM.comp hNorm) ((hS.comp hNat).comp polyDelimit)))
      (polyAppend (hM.comp hMarks)
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true]))).comp
      Karp.isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (polyFrameCountEq hN hB)
      (polyAllF hOperands hN hB)) (polyNotB (hK.comp polyIsEmpty))) (polyFrameCountEq hN hP))
      (polyAllF hLt hN hP)) (hDistinct hP)) (polyFrameCountEq hN hM))
      (polyAll2 hRow (polyPack hP hM) hB hP)) hBudget

/-! ### Copied helpers -/

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CodeGenerationParallelAssignmentsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

-- Adapted from the private `verify_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode {x w : List Bool} {i : CodeGenerationParallelAssignmentsInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable CodeGenerationParallelAssignmentsInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- **The certificate is short.** The certificate of an order of a well-formed instance is at
most `9 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : CodeGenerationParallelAssignmentsInstance} (hx : bitDecode x = some i) (hw : WellFormed i)
    (π : Equiv.Perm (Fin i.1)) :
    (bitEncode (certificateOf i π)).length ≤ 9 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨n, B, K⟩ := i
  have hn : n ≤ x.length := by
    have h₁ := decoded_middle_list_length_le hx
    have h₂ : B.length = n := hw.1
    omega
  obtain ⟨Np, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨Bp, Kp, rfl, -, hKp⟩ := decoded_pair_parts hr
  have eK : decodeNat Kp = K := Option.some.inj hKp
  dsimp only at π hn ⊢
  have hpos : (bitEncode (List.ofFn fun v : Fin n => (π.symm v : ℕ))).length ≤ n * (2 * n + 1) :=
    bounded_nat_list_encode_length_le _ _ (by simp) (by
      intro a ha
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
      exact (π.symm v).2)
  have hmark : (bitEncode (List.ofFn fun v : Fin n =>
      if ∃ q, π.symm v < q ∧ ((v : ℕ) ∈ B.getD (π q) []) then 1 else 0)).length ≤
        n * (2 * 1 + 1) := by
    refine (list_nat_encode_length_le _ 1 ?_).trans (by simp)
    intro a ha
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
    split <;> simp
  have hslack : (encodeNat (K - {p : Fin n | ∃ q, p < q ∧
      ((π p : ℕ) ∈ B.getD (π q) [])}.ncard)).length ≤ Kp.length + 1 := by
    rw [BinaryNatEncoding.length_encodeNat]
    refine (Nat.size_le_size (Nat.sub_le _ _)).trans ?_
    rw [← eK, ← BinaryNatEncoding.length_encodeNat,
      ← FramedCNF.normalizeNat_eq_encode_decode]
    exact FramedCNF.length_normalizeNat_le Kp
  change (delimit (bitEncode (List.ofFn fun v : Fin n => (π.symm v : ℕ))) ++
    (delimit (bitEncode (List.ofFn fun v : Fin n =>
      if ∃ q, π.symm v < q ∧ ((v : ℕ) ∈ B.getD (π q) []) then 1 else 0)) ++
    encodeNat (K - {p : Fin n | ∃ q, p < q ∧ ((π p : ℕ) ∈ B.getD (π q) [])}.ncard))).length ≤ _
  simp only [List.length_append, length_delimit] at hn ⊢
  nlinarith

/-- **CODE GENERATION FOR PARALLEL ASSIGNMENTS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem codeGenerationParallelAssignments_mem_NP :
    codeGenerationParallelAssignmentsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CodeGenerationParallelAssignmentsInstance) x with
  | none => simp [codeGenerationParallelAssignmentsDec, hx, verify]
  | some i =>
    simp only [codeGenerationParallelAssignmentsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, π, hπ⟩
      refine ⟨bitEncode (certificateOf i π), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw π
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw π hπ
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignments
