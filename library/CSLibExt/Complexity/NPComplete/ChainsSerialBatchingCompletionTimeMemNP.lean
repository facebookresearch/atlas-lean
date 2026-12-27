/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Serial batching with chains and total completion time belongs to NP

Number the occupied batches starting at one. Each job's certificate row lists one copy
of the set-up cost per batch through its own, and one processing cost per job (zero for
later jobs). The lengths of the set-up lists are the batch numbers. Gaps can only
increase the certified cost. The verifier checks each row sum and the grand total with
an all-selected SUBSET-SUM mask. It never loops up to a binary input value.

The witness encodes the job count, a list of job indices, the labels, the completion times,
the cost rows and the grand total, in that order. To check that every index occurs, the
verifier checks that every positive index and the job count (if positive) have predecessors
in the list. Duplicates are harmless: sums run over fixed-length cost and time lists, not
the index enumeration. The instance decoder need not return canonical payloads; only the
certificate supplied for completeness uses canonical encodings throughout.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTime

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck ssCheck_encode decodeSS decodeSS_eq_some pick)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Inst := ChainsSerialBatchingCompletionTimeInstance

/-! ### Summing and quantifying over framed lists -/

private def sumCheck (xs t : Bits) : Bool := ssCheck (delimit t ++ xs) (frameMarks xs)

private theorem encodeList (l : List ℕ) :
    bitEncode l = l.flatMap (fun a => delimit (encodeNat a)) := by
  change ((l.map encodeNat).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

private theorem sum_encoded (l : List ℕ) (t : ℕ) :
    sumCheck (bitEncode l) (encodeNat t) = true ↔ l.sum = t := by
  have hm : frameMarks (bitEncode l) = List.replicate l.length true := by
    have h := frameMarks_frames (l.map encodeNat)
    rw [List.length_map] at h
    exact h
  have hp : pick l (List.replicate l.length true) = l := by
    clear hm
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.replicate_succ, pick, ih]
  unfold sumCheck
  rw [hm, encodeList]
  exact (ssCheck_encode l t _).trans (by rw [hp])

private theorem sum_sound {xs t : Bits} {l : List ℕ} (hd : bitDecode xs = some l)
    (h : sumCheck xs t = true) : l.sum = decodeNat t ∧ t = encodeNat (decodeNat t) := by
  cases he : decodeSS (delimit t ++ xs) with
  | none => simp [sumCheck, ssCheck, he] at h
  | some q =>
    obtain ⟨a, b⟩ := q
    have eq := decodeSS_eq_some.mp he
    rw [encodeSS, ← encodeList] at eq
    have ht := congrArg firstFrame eq
    have hx := congrArg afterFrame eq
    simp only [firstFrame_delimit, afterFrame_delimit] at ht hx
    subst t xs
    rw [bitDecode_bitEncode, Option.some.injEq] at hd
    subst l
    exact by simpa using (sum_encoded a b).mp h

private def every (xs : Bits) (p : Bits → Bool) : Bool := allF (fun _ => p) [] xs

private theorem polyEvery {xs : Bits → Bits} {p : Bits → Bits → Bool}
    (hx : IsPolyTime xs) (hp : IsPolyTime fun s => p (firstFrame s) (afterFrame s)) :
    IsPolyTime fun s => every (xs s) (p s) := by
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  have he : (fun s => every (xs s) (p s)) = fun s => allF p (id s) (xs s) := by
    funext s
    simp only [every, allF, id_eq]
  rw [he]
  exact polyAllF hp hid hx

private theorem polySum {xs t : Bits → Bits} (hxs : IsPolyTime xs) (ht : IsPolyTime t) :
    IsPolyTime fun s => sumCheck (xs s) (t s) :=
  (polyPair (polyPack ht hxs) (hxs.comp (polyScan marksStep (fun _ => []) false))).comp
    isPolyTime_ssCheck

private def hasPrev (ids k : Bits) : Bool :=
  k.isEmpty || !every ids (fun j => !sumCheck (delimit j ++ delimit [true]) k)

private def indexCheck (ids n : Bits) : Bool :=
  hasPrev ids n && every ids fun k => decide (decodeNat k < decodeNat n) && hasPrev ids k

private def Covers (ids : Bits) (n : ℕ) : Prop :=
  ∃ bs, undelimitBlocks ids = some bs ∧ ∀ b, b ∈ bs ↔ ∃ j : Fin n, b = encodeNat j.val

private theorem every_iff {ids : Bits} {n : ℕ} (hc : Covers ids n) (p : Bits → Bool) :
    every ids p = true ↔ ∀ j : Fin n, p (encodeNat j.val) = true := by
  obtain ⟨bs, hb, hm⟩ := hc
  simp [every, allF, hb, hm]

private theorem prev_iff {ids : Bits} {bs : List Bits} (hb : undelimitBlocks ids = some bs)
    (k : Bits) : hasPrev ids k = true ↔ k = [] ∨ ∃ j ∈ bs,
      sumCheck (delimit j ++ delimit [true]) k = true := by
  simp [hasPrev, every, allF, hb]

private theorem step_sound {j k : Bits} (h : sumCheck (delimit j ++ delimit [true]) k = true) :
    decodeNat j + 1 = decodeNat k ∧ k = encodeNat (decodeNat k) := by
  have hd : bitDecode (delimit j ++ delimit [true]) = some [decodeNat j, 1] := by
    rw [decode_list_nat, show delimit j ++ delimit [true] =
      ([j, [true]].map delimit).flatten by simp, undelimitBlocks_flatten_delimit]
    rfl
  simpa using sum_sound hd h

private theorem covers_of_check {ids n : Bits} (h : indexCheck ids n = true) :
    Covers ids (decodeNat n) := by
  obtain ⟨hn, hall⟩ := Bool.and_eq_true_iff.mp h
  cases hb : undelimitBlocks ids with
  | none => simp [every, allF, hb] at hall
  | some bs =>
    simp only [every, allF, hb, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
    have canon (j) (hj : j ∈ bs) : j = encodeNat (decodeNat j) := by
      rcases (prev_iff hb j).mp (hall j hj).2 with rfl | ⟨_, _, hs⟩
      · rfl
      · exact (step_sound hs).2
    refine ⟨bs, hb, fun b => ⟨fun hmem => ⟨⟨_, (hall b hmem).1⟩, canon b hmem⟩, ?_⟩⟩
    rintro ⟨j, rfl⟩
    suffices aux : ∀ k, hasPrev ids k = true → j.val < decodeNat k → encodeNat j.val ∈ bs from
      aux n hn j.isLt
    intro k hp hj
    induction hk : decodeNat k generalizing k with
    | zero => omega
    | succ m ih =>
      rcases (prev_iff hb k).mp hp with rfl | ⟨b, hm, hs⟩
      · contradiction
      have he := (step_sound hs).1
      by_cases h : j.val = decodeNat b
      · rwa [h, ← canon b hm]
      · exact ih b (hall b hm).2 (by omega) (by omega)

private theorem index_complete (n : ℕ) :
    indexCheck (bitEncode (List.range n)) (encodeNat n) = true := by
  have hb : undelimitBlocks (bitEncode (List.range n)) = some ((List.range n).map encodeNat) :=
    undelimitBlocks_flatten_delimit _
  have step (k : ℕ) (hk : k ≤ n) : hasPrev (bitEncode (List.range n)) (encodeNat k) = true := by
    rw [prev_iff hb]
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      refine Or.inr ⟨encodeNat k, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ?_⟩
      have hs := (sum_encoded [k, 1] (k+1)).mpr (by simp)
      rw [encodeList] at hs
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hs
      exact hs
  refine Bool.and_eq_true_iff.mpr ⟨step n le_rfl, ?_⟩
  simp only [every, allF, hb, List.all_eq_true, List.mem_map, List.mem_range]
  rintro _ ⟨k, hk, rfl⟩
  simp [step k hk.le, hk]

/-! ### The strict order and its covers -/

private def edge (es a b : Bits) : Bool :=
  anyF (fun _ e => decide (decodeNat (firstFrame e) = decodeNat a) &&
    decide (decodeNat (afterFrame e) = decodeNat b)) [] es

private def immediate (ids es a b : Bits) : Bool :=
  edge es a b && every ids fun c => !(edge es a c && edge es c b)

private def chains (ids es ps : Bits) : Bool :=
  every es (fun e => frameLt (firstFrame e) ps && frameLt (afterFrame e) ps) &&
  (every ids fun j => !edge es j j) &&
  (every ids fun j => every ids fun a => every ids fun b =>
    !(edge es j a && edge es a b && !edge es j b)) &&
  (every ids fun j => every ids fun a => every ids fun b =>
    !(immediate ids es a j && immediate ids es b j && !decide (decodeNat a = decodeNat b))) &&
  (every ids fun j => every ids fun a => every ids fun b =>
    !(immediate ids es j a && immediate ids es j b && !decide (decodeNat a = decodeNat b)))

private theorem nat_field {x : Bits} {a : ℕ} (h : bitDecode x = some a) : decodeNat x = a :=
  Option.some.inj h

private theorem edge_iff {i : Inst} {es : Bits} (he : bitDecode es = some i.2.1) (j k : Job i) :
    edge es (encodeNat j.val) (encodeNat k.val) = true ↔ Prec i j k := by
  unfold edge
  rw [anyF_decode (Q := fun e => decide (e = (j.val, k.val))) he]
  · simp [Prec]
  intro b e hb
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
  simp [nat_field h₁, nat_field h₂, Prod.ext_iff]

private theorem immediate_iff {i : Inst} {ids es : Bits} (hc : Covers ids i.1.length)
    (he : bitDecode es = some i.2.1) (j k : Job i) :
    immediate ids es (encodeNat j.val) (encodeNat k.val) = true ↔ ImmediatePredecessor i j k := by
  simp only [immediate, Bool.and_eq_true, every_iff hc, Bool.not_eq_true',
    ← Bool.not_eq_true, edge_iff (i := i) he, ImmediatePredecessor]

private theorem chains_iff {i : Inst} {ids es ps : Bits} (hc : Covers ids i.1.length)
    (he : bitDecode es = some i.2.1) (hp : bitDecode ps = some i.1) :
    chains ids es ps = true ↔ WellFormed i := by
  have bounds : every es (fun e => frameLt (firstFrame e) ps && frameLt (afterFrame e) ps) = true ↔
      ∀ p ∈ i.2.1, p.1 < i.1.length ∧ p.2 < i.1.length := by
    unfold every
    rw [allF_decode (Q := fun e => decide (e.1 < i.1.length ∧ e.2 < i.1.length)) he]
    · simp
    intro b e hb
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    simp [frameLt_decode hp, nat_field h₁, nat_field h₂]
  have strict : IsStrictOrder (Job i) (Prec i) ↔ (∀ j, ¬ Prec i j j) ∧
      ∀ j a b, Prec i j a → Prec i a b → Prec i j b :=
    ⟨fun h => ⟨h.irrefl, h.trans⟩, fun h => { irrefl := h.1, trans := h.2 }⟩
  simp only [chains, Bool.and_eq_true, bounds, every_iff hc, Bool.not_eq_true',
    ← Bool.not_eq_true, edge_iff (i := i) he, immediate_iff hc he, decode_encodeNat,
    decide_eq_true_eq, ← Fin.ext_iff, WellFormed, strict, not_and, not_not, and_assoc]

/-! ### Reading the batch assignment and checking costs -/

private def label (labels j : Bits) : ℕ := decodeNat (frameAt j labels)

private def assignment (i : Inst) (labels : Bits) (j : Job i) : ℕ :=
  label labels (encodeNat j.val)

private def rowCheck (n ids ps es setup labels times rows j : Bits) : Bool :=
  let setups := firstFrame (frameAt j rows)
  let costs := afterFrame (frameAt j rows)
  !(frameAt j labels).isEmpty && frameCountEq (frameAt j labels) setups &&
    every setups (fun s => decide (decodeNat s = decodeNat setup)) &&
    frameCountEq n costs && sumCheck (setups ++ costs) (frameAt j times) &&
    every ids fun k =>
      let later := decide (label labels j < label labels k)
      !(edge es k j && later) &&
        decide (decodeNat (frameAt k costs) = decodeNat (if later then [] else frameAt k ps))

private def check (ps es setup bound n ids labels times rows total : Bits) : Bool :=
  frameCountEq n ps && indexCheck ids n && chains ids es ps && frameCountEq n times &&
    sumCheck times total && !decide (decodeNat bound < decodeNat total) &&
    every ids (rowCheck n ids ps es setup labels times rows)

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let z := afterFrame (afterFrame x)
  let c := afterFrame (afterFrame w)
  let r := afterFrame (afterFrame c)
  (bitDecode (α := Inst) x).isSome &&
    check (firstFrame x) (firstFrame (afterFrame x)) (firstFrame z) (afterFrame z)
      (firstFrame w) (firstFrame (afterFrame w)) (firstFrame c) (firstFrame (afterFrame c))
      (firstFrame r) (afterFrame r)

private theorem count_spec {n xs : Bits} (h : frameCountEq n xs = true) :
    ∃ l : List ℕ, bitDecode xs = some l ∧ l.length = decodeNat n := by
  cases hb : undelimitBlocks xs with
  | none => simp [frameCountEq, hb] at h
  | some bs =>
    exact ⟨bs.map decodeNat, by simp [decode_list_nat, hb], by simpa [frameCountEq, hb] using h⟩

private theorem decode_append {xs ys : Bits} {a b : List ℕ}
    (hx : bitDecode xs = some a) (hy : bitDecode ys = some b) :
    bitDecode (xs ++ ys) = some (a ++ b) := by
  rw [decode_list_nat] at hx hy ⊢
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hy
  rw [blocks_decode_sound hu, blocks_decode_sound hv, ← List.flatten_append, ← List.map_append,
    undelimitBlocks_flatten_delimit, Option.map_some, List.map_append]

private theorem frame_spec {xs : Bits} {l : List ℕ} (hx : bitDecode xs = some l)
    (k : ℕ) (hk : k < l.length) : decodeNat (frameAt (encodeNat k) xs) = l[k] := by
  simpa only [decode_encodeNat] using nat_field
    (frameAt_decode hx (j := encodeNat k) (by simpa))

private theorem list_sum {xs : Bits} {l : List ℕ} (hx : bitDecode xs = some l)
    {n : ℕ} (hl : l.length = n) :
    l.sum = ∑ j : Fin n, decodeNat (frameAt (encodeNat j.val) xs) := by
  subst n
  have eq : l = List.ofFn (fun j : Fin l.length => decodeNat (frameAt (encodeNat j.val) xs)) := by
    apply List.ext_getElem (by simp)
    intro k hk _
    rw [List.getElem_ofFn, frame_spec hx k hk]
  exact (congrArg List.sum eq).trans (Fin.sum_ofFn _)

private def cost (i : Inst) (β : Job i → ℕ) (j : Job i) : ℕ :=
  i.2.2.1 * β j + ∑ k ∈ Finset.univ.filter (fun k => β k ≤ β j), processingTime i k

private theorem row_sound {i : Inst} {n ids ps es setup labels times rows : Bits}
    (hn : decodeNat n = i.1.length) (hc : Covers ids i.1.length)
    (hp : bitDecode ps = some i.1) (he : bitDecode es = some i.2.1)
    (hs : decodeNat setup = i.2.2.1) (j : Job i)
    (h : rowCheck n ids ps es setup labels times rows (encodeNat j.val) = true) :
    0 < assignment i labels j ∧
    (∀ k, Prec i k j → assignment i labels k ≤ assignment i labels j) ∧
    cost i (assignment i labels) j = decodeNat (frameAt (encodeNat j.val) times) := by
  simp only [rowCheck, Bool.and_eq_true, every_iff hc, Bool.not_eq_true',
    ← Bool.not_eq_true, edge_iff (i := i) he, not_and, decide_eq_true_eq, not_lt] at h
  obtain ⟨⟨⟨⟨⟨hpos, ha⟩, ha'⟩, hb⟩, hsum⟩, hj⟩ := h
  obtain ⟨a, hda, hla⟩ := count_spec ha
  obtain ⟨b, hdb, hlb⟩ := count_spec hb
  rw [hn] at hlb
  have htotal := (sum_sound (decode_append hda hdb) hsum).1
  rw [List.sum_append] at htotal
  refine ⟨Nat.pos_of_ne_zero (fun hz => hpos (by
    simp [(decodeNat_eq_zero_iff _).mp hz])), fun k => (hj k).1, ?_⟩
  have hall : ∀ x ∈ a, x = i.2.2.1 := by
    unfold every at ha'
    rw [allF_decode (Q := fun v => decide (v = i.2.2.1)) hda] at ha'
    · simpa using ha'
    · intro v x hv
      rw [nat_field hv, hs]
  have haeq : a.sum = i.2.2.1 * assignment i labels j := by
    have eq := List.eq_replicate_iff.mpr ⟨hla, hall⟩
    rw [eq, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    rfl
  rw [← htotal, cost, haeq, list_sum hdb hlb, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hj k).2]
  change (if label labels (encodeNat k.val) ≤ label labels (encodeNat j.val) then
    i.1[k.val] else 0) = _
  by_cases hle : label labels (encodeNat k.val) ≤ label labels (encodeNat j.val)
  · rw [ite_eq_left hle, ite_eq_right (not_lt.mpr hle), frame_spec hp k.val k.isLt]
  · rw [ite_eq_right hle, ite_eq_left (lt_of_not_ge hle)]
    rfl

private theorem cost_bound (i : Inst) (β : Job i → ℕ) (hβ : ∀ j, 0 < β j) (j : Job i) :
    completionTime i β j ≤ cost i β j := by
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  have sub : ((Finset.univ.image β).filter fun b => b ≤ β j) ⊆ Finset.Icc 1 (β j) := by
    intro b hb
    obtain ⟨hm, hle⟩ := Finset.mem_filter.mp hb
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Icc.mpr ⟨hβ k, hle⟩
  simpa using Finset.card_le_card sub

private theorem sound {i : Inst} {ps es setup bound n ids labels times rows total : Bits}
    (hp : bitDecode ps = some i.1) (he : bitDecode es = some i.2.1)
    (hs : decodeNat setup = i.2.2.1) (hb : decodeNat bound = i.2.2.2)
    (h : check ps es setup bound n ids labels times rows total = true) :
    WellFormed i ∧ ChainsSerialBatchingCompletionTimeFeasible i := by
  simp only [check, Bool.and_eq_true, frameCountEq_decode hp, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hi⟩, hw⟩, ht⟩, hsum⟩, hle⟩, hr⟩ := h
  have hc := covers_of_check hi
  rw [← hn] at hc
  obtain ⟨t, hdt, hlt⟩ := count_spec ht
  have hrow := fun j => row_sound hn.symm hc hp he hs j ((every_iff hc _).mp hr j)
  refine ⟨(chains_iff hc he hp).mp hw, assignment i labels, fun j k => (hrow k).2.1 j, ?_⟩
  rw [← hb]
  apply le_trans _ hle
  rw [← (sum_sound hdt hsum).1, list_sum hdt (hlt.trans hn.symm)]
  exact Finset.sum_le_sum fun j _ => (cost_bound i _ (fun k => (hrow k).1) j).trans_eq (hrow j).2.2

/-! ### Polynomial time on arbitrary raw inputs -/

private theorem polyUse {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => f (g s) := hg.comp hf

private theorem polyEdge {es a b : Bits → Bits} (he : IsPolyTime es) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => edge (es s) (a s) (b s) := by
  let p := fun c e => decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))
  have h := polyAnyF (P := p) (combine Bool.and
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyFirstFrame))
    (polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyAfterFrame)))
    (polyPack ha hb) he
  simpa only [edge, anyF, p, firstFrame_delimit, afterFrame_delimit] using h

private theorem polyPrev {ids k : Bits → Bits} (hi : IsPolyTime ids) (hk : IsPolyTime k) :
    IsPolyTime fun s => hasPrev (ids s) (k s) := by
  apply combine Bool.or (hk.comp polyIsEmpty)
  apply polyNotB
  apply polyEvery hi
  exact polyNotB (polySum (polyPack polyAfterFrame (polyConst _)) (polyFirstFrame.comp hk))

private theorem polyImmediate {ids es a b : Bits → Bits} (hi : IsPolyTime ids)
    (he : IsPolyTime es) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => immediate (ids s) (es s) (a s) (b s) := by
  apply combine Bool.and (polyEdge he ha hb)
  apply polyEvery hi
  exact polyNotB (combine Bool.and
    (polyEdge (polyFirstFrame.comp he) (polyFirstFrame.comp ha) polyAfterFrame)
    (polyEdge (polyFirstFrame.comp he) polyAfterFrame (polyFirstFrame.comp hb)))

private theorem polyChains {ids es ps : Bits → Bits} (hi : IsPolyTime ids)
    (he : IsPolyTime es) (hp : IsPolyTime ps) :
    IsPolyTime fun s => chains (ids s) (es s) (ps s) := by
  unfold chains
  repeat' first
    | assumption
    | apply polyImmediate
    | apply combine Bool.and
    | apply polyEvery
    | apply polyNotB
    | apply polyEdge
    | apply polyNatEq
    | apply polyFrameLt
    | exact polyFirstFrame
    | exact polyAfterFrame
    | apply polyUse hi
    | apply polyUse he
    | apply polyUse hp
    | apply polyUse polyFirstFrame
    | apply polyUse polyAfterFrame

private theorem polyRow {n ids ps es setup labels times rows j : Bits → Bits}
    (hn : IsPolyTime n) (hi : IsPolyTime ids) (hp : IsPolyTime ps) (he : IsPolyTime es)
    (hs : IsPolyTime setup) (hl : IsPolyTime labels) (ht : IsPolyTime times)
    (hr : IsPolyTime rows) (hj : IsPolyTime j) : IsPolyTime fun s =>
    rowCheck (n s) (ids s) (ps s) (es s) (setup s) (labels s) (times s) (rows s) (j s) := by
  have ha := (polyFrameAt hj hr).comp polyFirstFrame
  have hb := (polyFrameAt hj hr).comp polyAfterFrame
  have hjl := polyFrameAt hj hl
  have hset : IsPolyTime fun s => every (firstFrame (frameAt (j s) (rows s)))
      (fun b => decide (decodeNat b = decodeNat (setup s))) := by
    apply polyEvery ha
    exact polyNatEq polyAfterFrame (polyFirstFrame.comp hs)
  apply combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (hjl.comp polyIsEmpty)) (polyFrameCountEq hjl ha)) hset)
    (polyFrameCountEq hn hb)) (polySum (polyAppend ha hb) (polyFrameAt hj ht)))
  apply polyEvery hi
  have hlate := polyNatLt (polyFirstFrame.comp hjl)
    (polyFrameAt polyAfterFrame (polyFirstFrame.comp hl))
  exact combine Bool.and (polyNotB (combine Bool.and
    (polyEdge (polyFirstFrame.comp he) polyAfterFrame (polyFirstFrame.comp hj)) hlate))
    (polyNatEq (polyFrameAt polyAfterFrame (polyFirstFrame.comp hb))
      (polyIte hlate (polyConst []) (polyFrameAt polyAfterFrame (polyFirstFrame.comp hp))))

private theorem polyCheck {ps es setup bound n ids labels times rows total : Bits → Bits}
    (hp : IsPolyTime ps) (he : IsPolyTime es) (hs : IsPolyTime setup) (hb : IsPolyTime bound)
    (hn : IsPolyTime n) (hi : IsPolyTime ids) (hl : IsPolyTime labels) (ht : IsPolyTime times)
    (hr : IsPolyTime rows) (hT : IsPolyTime total) : IsPolyTime fun s =>
    check (ps s) (es s) (setup s) (bound s) (n s) (ids s) (labels s) (times s) (rows s)
      (total s) := by
  have hidx : IsPolyTime fun s => indexCheck (ids s) (n s) := by
    apply combine Bool.and (polyPrev hi hn)
    apply polyEvery hi
    exact combine Bool.and (polyNatLt polyAfterFrame (polyFirstFrame.comp hn))
      (polyPrev (polyFirstFrame.comp hi) polyAfterFrame)
  apply combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyFrameCountEq hn hp) hidx) (polyChains hi he hp))
    (polyFrameCountEq hn ht)) (polySum ht hT)) (polyNotB (polyNatLt hb hT)))
  apply polyEvery hi
  exact polyRow (polyFirstFrame.comp hn) (polyFirstFrame.comp hi) (polyFirstFrame.comp hp)
    (polyFirstFrame.comp he) (polyFirstFrame.comp hs) (polyFirstFrame.comp hl)
    (polyFirstFrame.comp ht) (polyFirstFrame.comp hr) polyAfterFrame

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hz := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hc := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hr := (hc.comp polyAfterFrame).comp polyAfterFrame
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hd : PolyDecodable Inst := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_prod (polyDecodable_list hpair) hpair)
  have h := combine Bool.and (hd _ hx) (polyCheck (hx.comp polyFirstFrame)
    ((hx.comp polyAfterFrame).comp polyFirstFrame) (hz.comp polyFirstFrame) (hz.comp polyAfterFrame)
    (hw.comp polyFirstFrame) ((hw.comp polyAfterFrame).comp polyFirstFrame) (hc.comp polyFirstFrame)
    ((hc.comp polyAfterFrame).comp polyFirstFrame) (hr.comp polyFirstFrame)
    (hr.comp polyAfterFrame))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Compact labels and a passing certificate -/

private theorem compact {i : Inst} (hf : ChainsSerialBatchingCompletionTimeFeasible i) :
    ∃ β : Job i → ℕ, (∀ j, 0 < β j ∧ β j ≤ i.1.length) ∧
      (∀ j k, Prec i j k → β j ≤ β k) ∧ ∑ j, cost i β j ≤ i.2.2.2 := by
  obtain ⟨b, hb, ht⟩ := hf
  let s := Finset.univ.image b
  let through := fun j => s.filter fun c => c ≤ b j
  have mem (j) : b j ∈ through j := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
    (Finset.mem_univ j), le_rfl⟩
  have sub (j k) (h : b j ≤ b k) : through j ⊆ through k :=
    Finset.monotone_filter_right _ fun _ _ h' => h'.trans h
  have rel (j k) : (through j).card ≤ (through k).card ↔ b j ≤ b k := by
    refine ⟨fun h => le_of_not_gt fun hlt => ?_, fun h => Finset.card_le_card (sub j k h)⟩
    have hss : through k ⊂ through j :=
      ⟨sub k j hlt.le, fun h' => hlt.not_ge (Finset.mem_filter.mp (h' (mem j))).2⟩
    exact (Finset.card_lt_card hss).not_ge h
  refine ⟨fun j => (through j).card, fun j => ⟨Finset.card_pos.mpr ⟨_, mem j⟩, ?_⟩,
    fun j k h => (rel j k).mpr (hb j k h), ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp [Job]))
  · apply le_trans _ ht
    apply Finset.sum_le_sum
    intro j _
    simp only [cost, rel]
    exact le_rfl

private def row (i : Inst) (β : Job i → ℕ) (j : Job i) : List ℕ × List ℕ :=
  (List.replicate (β j) i.2.2.1,
    List.ofFn fun k => if β k ≤ β j then processingTime i k else 0)

private def certificate (i : Inst) (β : Job i → ℕ) : Bits :=
  bitEncode (i.1.length, List.range i.1.length, List.ofFn β, List.ofFn (cost i β),
    List.ofFn (row i β), ∑ j, cost i β j)

private theorem frame_ofFn {α : Type} [BitstringEncoding α] {n : ℕ} (f : Fin n → α) (j : Fin n) :
    frameAt (encodeNat j.val) (bitEncode (List.ofFn f)) = bitEncode (f j) := by
  have hb : undelimitBlocks (bitEncode (List.ofFn f)) = some ((List.ofFn f).map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  simp [frameAt, hb, List.getD, j.isLt]

private theorem row_sum (i : Inst) (β : Job i → ℕ) (j : Job i) :
    ((row i β j).1 ++ (row i β j).2).sum = cost i β j := by
  simp only [row, List.sum_append, List.sum_replicate, smul_eq_mul, Fin.sum_ofFn, cost,
    Finset.sum_filter, Nat.mul_comm]

private theorem row_complete {i : Inst} {ps es setup : Bits} (hp : bitDecode ps = some i.1)
    (he : bitDecode es = some i.2.1) (hs : decodeNat setup = i.2.2.1)
    {β : Job i → ℕ} (hβ : ∀ j, 0 < β j ∧ β j ≤ i.1.length)
    (hm : ∀ j k, Prec i j k → β j ≤ β k) (j : Job i) :
    rowCheck (encodeNat i.1.length) (bitEncode (List.range i.1.length)) ps es setup
      (bitEncode (List.ofFn β)) (bitEncode (List.ofFn (cost i β))) (bitEncode (List.ofFn (row i β)))
      (encodeNat j.val) = true := by
  have hc := covers_of_check (index_complete i.1.length)
  rw [decode_encodeNat] at hc
  have hrow : bitEncode (row i β j) =
      delimit (bitEncode (row i β j).1) ++ bitEncode (row i β j).2 := rfl
  simp only [rowCheck, frame_ofFn, hrow, firstFrame_delimit, afterFrame_delimit,
    Bool.and_eq_true, every_iff hc, label, BinaryNatEncoding.bitEncode_nat, decode_encodeNat,
    Bool.not_eq_true', ← Bool.not_eq_true, edge_iff (i := i) he, decide_eq_true_eq, not_and, not_lt]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, fun k => ⟨hm k j, ?_⟩⟩
  · intro hz
    have h := (decodeNat_eq_zero_iff _).mpr (List.isEmpty_iff.mp hz)
    rw [decode_encodeNat] at h
    exact (hβ j).1.ne' h
  · rw [frameCountEq_decode (bitDecode_bitEncode (row i β j).1)]
    simp [row]
  · unfold every
    rw [allF_decode (Q := fun x => decide (x = i.2.2.1)) (bitDecode_bitEncode (row i β j).1)]
    · simp [row]
    · intro b x hx
      rw [nat_field hx, hs]
  · rw [frameCountEq_decode (bitDecode_bitEncode (row i β j).2)]
    simp [row]
  · have ha : bitEncode (row i β j).1 ++ bitEncode (row i β j).2 =
        bitEncode ((row i β j).1 ++ (row i β j).2) := by simp only [encodeList, List.flatMap_append]
    rw [ha, sum_encoded, row_sum]
  · simp only [row, frame_ofFn, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
    by_cases hk : β k ≤ β j
    · simp [hk, not_lt.mpr hk, frame_spec hp k.val k.isLt, processingTime]
    · simp [hk, lt_of_not_ge hk, show decodeNat [] = 0 from rfl]

private theorem complete {i : Inst} {ps es setup bound : Bits} (hp : bitDecode ps = some i.1)
    (he : bitDecode es = some i.2.1) (hs : decodeNat setup = i.2.2.1)
    (hb : decodeNat bound = i.2.2.2) (hw : WellFormed i)
    {β : Job i → ℕ} (hβ : ∀ j, 0 < β j ∧ β j ≤ i.1.length)
    (hm : ∀ j k, Prec i j k → β j ≤ β k) (ht : ∑ j, cost i β j ≤ i.2.2.2) :
    check ps es setup bound (encodeNat i.1.length) (bitEncode (List.range i.1.length))
      (bitEncode (List.ofFn β)) (bitEncode (List.ofFn (cost i β))) (bitEncode (List.ofFn (row i β)))
      (encodeNat (∑ j, cost i β j)) = true := by
  have hc := covers_of_check (index_complete i.1.length)
  rw [decode_encodeNat] at hc
  simp only [check, Bool.and_eq_true, index_complete, frameCountEq_decode hp, decode_encodeNat,
    frameCountEq_decode (bitDecode_bitEncode (List.ofFn (cost i β))), List.length_ofFn,
    decide_true, chains_iff hc he hp, sum_encoded, Fin.sum_ofFn, hb, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, every_iff hc]
  simp only [true_and, and_true]
  exact ⟨⟨hw, ht⟩, row_complete hp he hs hβ hm⟩

/-! ### Certificate size on yes-instances -/

private theorem pair_length {α γ : Type} [BitstringEncoding α] [BitstringEncoding γ]
    (a : α) (b : γ) : (bitEncode (a, b)).length =
      2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem rows_length (rs : List (List ℕ × List ℕ)) (L : ℕ)
    (h : ∀ r ∈ rs, (bitEncode r.1).length ≤ L ∧ (bitEncode r.2).length ≤ L) :
    (bitEncode rs).length ≤ rs.length * (2 * (3 * L + 1) + 1) := by
  induction rs with
  | nil =>
    change 0 ≤ _
    exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨ha, hb⟩ := h r (by simp)
    have ht := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    change (delimit (bitEncode (r.1, r.2)) ++ bitEncode rs).length ≤ _
    rw [List.length_append, length_delimit, pair_length, List.length_cons, Nat.succ_mul rs.length]
    omega

private noncomputable def certBound : Polynomial ℕ :=
  let m := Polynomial.X
  let L := m * (2 * (m + 1) + 1)
  let R := m * (2 * (3 * L + 1) + 1)
  2 * (m + 3 * L + R) + 5 + (m + 1)

private theorem cert_length {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    {β : Job i → ℕ} (hβ : ∀ j, 0 < β j ∧ β j ≤ i.1.length)
    (ht : ∑ j, cost i β j ≤ i.2.2.2) : (certificate i β).length ≤ certBound.eval x.length := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hk : i.2.2.2.size ≤ x.length + 1 := by
    obtain ⟨p, r, ex, _, h₁⟩ := decoded_pair_parts hx
    obtain ⟨e, q, er, _, h₂⟩ := decoded_pair_parts h₁
    obtain ⟨s, b, eq, _, h₃⟩ := decoded_pair_parts h₂
    rw [← nat_field h₃, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, ex, er, eq]
    simp only [List.length_append, length_delimit]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le b).trans (by omega)
  let L := x.length * (2 * (x.length + 1) + 1)
  have small (a : ℕ) (ha : a ≤ i.1.length) : a.size ≤ x.length :=
    Nat.size_le.mpr ((ha.trans hn).trans_lt Nat.lt_two_pow_self)
  have below (a : ℕ) (ha : a ≤ i.2.2.2) : a.size ≤ x.length + 1 :=
    (Nat.size_le_size ha).trans hk
  have short (l : List ℕ) (hl : l.length ≤ i.1.length) (h : ∀ a ∈ l, a.size ≤ x.length + 1) :
      (bitEncode l).length ≤ L := (list_nat_encode_length_le l _ h).trans
        (Nat.mul_le_mul_right _ (hl.trans hn))
  have ids := short (List.range i.1.length) (by simp) fun a ha =>
    Nat.le_succ_of_le (small a (List.mem_range.mp ha).le)
  have labels := short (List.ofFn β) (by simp) (by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact Nat.le_succ_of_le (small _ (hβ j).2))
  have hcost (j : Job i) : cost i β j ≤ i.2.2.2 := by
    apply le_trans _ ht
    rw [← Fin.sum_ofFn]
    exact List.le_sum_of_mem (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have times := short (List.ofFn (cost i β)) (by simp) (by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact below _ (hcost j))
  have rows : (bitEncode (List.ofFn (row i β))).length ≤ x.length * (2 * (3 * L + 1) + 1) := by
    refine (rows_length _ L ?_).trans (Nat.mul_le_mul_right _ (by simpa))
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have hrow := (row_sum i β j).trans_le (hcost j)
    exact ⟨short _ (by simpa [row] using (hβ j).2) fun a ha =>
      below a ((List.le_sum_of_mem (List.mem_append_left _ ha)).trans hrow),
      short _ (by simp [row]) fun a ha =>
      below a ((List.le_sum_of_mem (List.mem_append_right _ ha)).trans hrow)⟩
  have hsize := small _ le_rfl
  have htotal := below _ ht
  simp only [certificate, pair_length, BinaryNatEncoding.length_bitEncode]
  have ev : certBound.eval x.length =
      2 * (x.length + 3 * L + x.length * (2 * (3 * L + 1) + 1)) + 5 + (x.length + 1) := by
    simp [certBound, L]
  rw [ev]
  omega

/-- **SERIAL BATCHING WITH CHAINS TO MINIMIZE TOTAL COMPLETION TIME belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem chainsSerialBatchingCompletionTime_mem_NP :
    chainsSerialBatchingCompletionTimeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨certBound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [chainsSerialBatchingCompletionTimeDec, hx, verify]
  | some i =>
    obtain ⟨hp, h₁⟩ := decode_pair_fields hx
    obtain ⟨he, h₂⟩ := decode_pair_fields h₁
    obtain ⟨hs, hb⟩ := decode_pair_fields h₂
    simp only [chainsSerialBatchingCompletionTimeDec, hx, decide_eq_true_eq, verify,
      Option.isSome_some, Bool.true_and]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨β, hβ, hm, ht⟩ := compact hf
      refine ⟨certificate i β, cert_length hx hβ ht, ?_⟩
      have pair {α γ : Type} [BitstringEncoding α] [BitstringEncoding γ] (a : α) (b : γ) :
          bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
      simp only [certificate, pair, firstFrame_delimit, afterFrame_delimit]
      exact complete hp he (nat_field hs) (nat_field hb) hw hβ hm ht
    · rintro ⟨w, -, hw⟩
      exact sound hp he (nat_field hs) (nat_field hb) hw

end MetaMathlibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTime
