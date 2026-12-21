/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumSumOfSquaresFixedKDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# MINIMUM SUM OF SQUARES with a fixed number of sets belongs to NP

The certificate gives a binary part index for each item. For each of the fixed `K` indices,
scan the sizes and indices in parallel, adding the sizes assigned to that part. Square the
result by binary shift and add, then add the `K` squares and compare with the bound. Both
loops use bounded iteration on bit strings; addition uses the target field of the PARTITION
to SUBSET-SUM reduction, which sums even noncanonical binary payloads.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquaresFixedK

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF

private abbrev Word := List Bool

/-! ### Arithmetic on binary payloads -/

private theorem polyPlus {x y : Word → Word} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => encodeNat (decodeNat (x s) + decodeNat (y s)) := by
  have h := (polyPack hx (hy.comp polyDelimit)).comp
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame)
  convert h using 1
  funext s
  have hd : bitDecode (α := List ℕ) (delimit (x s) ++ delimit (y s)) =
      some [decodeNat (x s), decodeNat (y s)] := by
    simpa [decode_list_nat] using congrArg (Option.map (List.map decodeNat))
      (undelimitBlocks_flatten_delimit [x s, y s])
  simp [Function.comp_def, Partition.reduceToSubsetSum, hd, Cslib.Complexity.Karp.encodeSS]

private theorem width (x : Word) : (decodeNat x).size ≤ x.length + 1 := by
  simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
    length_normalizeNat_le x

private theorem plus_width (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  have ha : a < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_left _ _)
  have hb : b < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_right _ _)
  rw [Nat.size_le, pow_succ]
  omega

-- Let `r` be the value of the unprocessed bits. Store the partial product plus the shifted
-- multiplicand `d` in `a`. Thus the answer is `a + d * (r - 1)` for `r ≥ 1`.
-- The offset ensures `d ≤ a`, so even after a long run of zero bits the next addition grows
-- the accumulator by at most two bits. Check that inequality even on unreachable states.
private def shiftAdd (s : Word) : Word :=
  let a := decodeNat (firstFrame s)
  let d := decodeNat (firstFrame (afterFrame s))
  let r := afterFrame (afterFrame s)
  if decide (decodeNat r < 2) || decide (a < d) then s else
    delimit (encodeNat (a + (if r.headD false then d + d else d))) ++
      (delimit (encodeNat (d + d)) ++ r.tail)

private theorem polyShiftAdd : IsPolyTime shiftAdd := by
  have hi : IsPolyTime (fun s : Word => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hd := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have h₂ := polyPlus hd hd
  have hp := polyIte (combine Bool.or (polyNatLt hr (polyConst (encodeNat 2)))
    (polyNatLt polyFirstFrame hd)) hi
    (polyPack (polyPlus polyFirstFrame (polyIte (polyHead hr) h₂ hd))
      (polyPack h₂ (hr.comp polyTail)))
  unfold shiftAdd
  simpa only [Function.comp_def, decode_encodeNat, apply_ite decodeNat] using hp

private theorem shiftAdd_width (s : Word) : (shiftAdd s).length ≤ s.length + 12 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  unfold shiftAdd
  dsimp only
  split
  · omega
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h
    have hm := Nat.size_le_size h.2
    have ht := plus_width (decodeNat (firstFrame (afterFrame s)))
      (decodeNat (firstFrame (afterFrame s)))
    have ha' := width (firstFrame s)
    have hd' := width (firstFrame (afterFrame s))
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
      List.length_tail]
    split
    · have := plus_width (decodeNat (firstFrame s))
        (decodeNat (firstFrame (afterFrame s)) + decodeNat (firstFrame (afterFrame s)))
      omega
    · have := plus_width (decodeNat (firstFrame s)) (decodeNat (firstFrame (afterFrame s)))
      omega

private def registers (a d r : ℕ) : Word :=
  delimit (encodeNat a) ++ (delimit (encodeNat d) ++ encodeNat r)

private theorem shiftAdd_run (t a d r : ℕ) (hd : d ≤ a) (ht : r.size ≤ t) :
    firstFrame (shiftAdd^[t] (registers a d r)) = encodeNat (a + d * (r - 1)) := by
  induction t generalizing a d r with
  | zero =>
    have hr : r = 0 := Nat.size_eq_zero.mp (by omega)
    simp [registers, hr]
  | succ t ih =>
    by_cases hr : r < 2
    · have hfix : shiftAdd (registers a d r) = registers a d r := by
        simp [shiftAdd, registers, hr]
      rw [Function.iterate_fixed hfix]
      simp [registers, show r - 1 = 0 by omega]
    let b := if r % 2 = 1 then d + d else d
    have hstep : shiftAdd (registers a d r) = registers (a + b) (d + d) (r / 2) := by
      simp only [shiftAdd, registers, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
        hr, not_lt.mpr hd, decide_false, Bool.or_false, Bool.false_eq_true, ite_false,
        Cslib.Complexity.Karp.SSVerify.tail_encodeNat,
        Cslib.Complexity.Karp.SSVerify.headD_encodeNat, decide_eq_true_eq, b]
    have hsize : (r / 2).size ≤ t := by
      rw [Nat.size_le] at ht ⊢
      rw [pow_succ] at ht
      omega
    rw [Function.iterate_succ_apply, hstep, ih _ _ _ (by unfold b; split <;> omega) hsize]
    have he : r - 1 = (if r % 2 = 1 then 2 else 1) + 2 * (r / 2 - 1) := by
      split <;> omega
    rw [he]
    unfold b
    split <;> congr 1 <;> ring

private theorem polySquare {x : Word → Word} (hx : IsPolyTime x) :
    IsPolyTime fun s => encodeNat (decodeNat (x s) ^ 2) := by
  have hn := hx.comp NormalizeMachine.isPolyTime_normalizeNat
  have hinit : IsPolyTime fun s => registers (decodeNat (x s)) (decodeNat (x s))
      (decodeNat (x s)) := by
    simpa only [registers, Function.comp_def, normalizeNat_eq_encode_decode] using
      polyPack hn (polyPack hn hn)
  have hiter := polyShiftAdd.iterate 36 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := shiftAdd_width s
    omega
  convert (hinit.comp hiter).comp polyFirstFrame using 1
  funext s
  simp only [Function.comp_apply]
  generalize decodeNat (x s) = n
  rw [shiftAdd_run _ _ _ _ le_rfl (by
    simp only [length_bitEncode_bits, registers, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat]
    omega)]
  cases n with
  | zero => rfl
  | succ n => simp only [Nat.add_sub_cancel]; congr 1; ring

/-! ### Summing one part -/

variable {K : ℕ}

-- Every certificate specifies a partition. Use part zero for an out-of-range index;
-- missing frames also give zero. There is no restriction on the input's binary payloads.
private def label (hK : 0 < K) (w : Word) : Fin K :=
  if h : decodeNat (firstFrame w) < K then ⟨_, h⟩ else ⟨0, hK⟩

private def assign (hK : 0 < K) (w : Word) (n : ℕ) (i : Fin n) : Fin K :=
  label hK (afterFrame^[i.val] w)

private theorem assign_encode (hK : 0 < K) {n : ℕ} (f : Fin n → Fin K) :
    assign hK (bitEncode (List.ofFn fun i => (f i).val)) n = f := by
  funext i
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ]
    change label hK (afterFrame^[i.val] (delimit (encodeNat (f 0).val) ++
      bitEncode (List.ofFn fun j : Fin n => (f j.succ).val))) = f i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [label, (f 0).isLt]
    · rw [Fin.val_succ, Function.iterate_succ_apply, afterFrame_delimit]
      exact ih (fun j => f j.succ) j

private def loadStep (hK : 0 < K) (k : Fin K) (s : Word) : Word :=
  let a := firstFrame s
  let xs := firstFrame (afterFrame s)
  let w := afterFrame (afterFrame s)
  if xs.isEmpty then s else
    delimit (if label hK w = k then encodeNat (decodeNat a + decodeNat (firstFrame xs)) else a) ++
      (delimit (afterFrame xs) ++ afterFrame w)

private theorem polyLoadStep (hK : 0 < K) (k : Fin K) : IsPolyTime (loadStep hK k) := by
  have hi : IsPolyTime (fun s : Word => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hx := polyAfterFrame.comp polyFirstFrame
  have hw := polyAfterFrame.comp polyAfterFrame
  have hl := hw.comp polyFirstFrame
  have he : IsPolyTime fun s => decide (label hK (afterFrame (afterFrame s)) = k) := by
    have h := polyNatEq (polyIte (polyNatLt hl (polyConst (encodeNat K))) hl
      (polyConst (encodeNat 0))) (polyConst (encodeNat k.val))
    convert h using 1
    funext s
    simp only [Function.comp_apply, decode_encodeNat, label, decide_eq_true_eq, Fin.ext_iff]
    split <;> simp
  unfold loadStep
  simpa only [decide_eq_true_eq, Function.comp_apply] using polyIte (hx.comp polyIsEmpty) hi
    (polyPack (polyIte he (polyPlus polyFirstFrame (hx.comp polyFirstFrame)) polyFirstFrame)
      (polyPack (hx.comp polyAfterFrame) (hw.comp polyAfterFrame)))

private theorem loadStep_width (hK : 0 < K) (k : Fin K) (s : Word) :
    (loadStep hK k s).length ≤ s.length + 6 := by
  have := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (firstFrame (afterFrame s))
  have h₃ := length_afterFrame_le (afterFrame (afterFrame s))
  have ha := width (firstFrame s)
  have hb := width (firstFrame (firstFrame (afterFrame s)))
  have hc := plus_width (decodeNat (firstFrame s))
    (decodeNat (firstFrame (firstFrame (afterFrame s))))
  unfold loadStep
  dsimp only
  split
  · omega
  · split <;> simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat] <;>
      omega

private def loadState (a : ℕ) (xs w : Word) : Word :=
  delimit (encodeNat a) ++ (delimit xs ++ w)

private theorem load_run (hK : 0 < K) (k : Fin K) (ps : List Word) (w : Word) (a t : ℕ)
    (ht : ps.length ≤ t) :
    firstFrame ((loadStep hK k)^[t] (loadState a (ps.map delimit).flatten w)) =
      encodeNat (a + ∑ i : Fin (ps.map decodeNat).length,
        if assign hK w _ i = k then (ps.map decodeNat).get i else 0) := by
  induction ps generalizing w a t with
  | nil =>
    have hfix : loadStep hK k (loadState a [] w) = loadState a [] w := by
      simp [loadStep, loadState]
    simp only [List.map_nil, List.flatten_nil, Function.iterate_fixed hfix]
    simp [loadState]
  | cons p ps ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      let b := if label hK w = k then decodeNat p else 0
      have hn : (delimit p ++ (ps.map delimit).flatten).isEmpty = false := by
        cases p <;> rfl
      have hs : loadStep hK k (loadState a (delimit p ++ (ps.map delimit).flatten) w) =
          loadState (a + b) (ps.map delimit).flatten (afterFrame w) := by
        simp only [loadStep, loadState, firstFrame_delimit, afterFrame_delimit, hn,
          Bool.false_eq_true, ite_false, decode_encodeNat, b]
        split <;> simp
      simp only [List.map_cons, List.flatten_cons, Function.iterate_succ_apply, hs,
        ih (afterFrame w) (a + b) t (by simpa using ht)]
      change _ = encodeNat (a + ∑ i : Fin ((ps.map decodeNat).length + 1),
        if assign hK w _ i = k then (decodeNat p :: ps.map decodeNat).get i else 0)
      rw [Fin.sum_univ_succ]
      simp only [assign, Fin.val_succ, Function.iterate_succ_apply, Fin.val_zero,
        Function.iterate_zero_apply, List.get_cons_zero, b, add_assoc]
      rfl

private def load (hK : 0 < K) (k : Fin K) (xs w : Word) : Word :=
  let s := loadState 0 xs w
  firstFrame ((loadStep hK k)^[(bitEncode s).length + 1] s)

private theorem polyLoad (hK : 0 < K) (k : Fin K) {x w : Word → Word}
    (hx : IsPolyTime x) (hw : IsPolyTime w) : IsPolyTime fun s => load hK k (x s) (w s) := by
  have h := (polyLoadStep hK k).iterate 18 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := loadStep_width hK k s
    omega
  exact ((polyPack (polyConst (encodeNat 0)) (polyPack hx hw)).comp h).comp polyFirstFrame

private theorem load_eq (hK : 0 < K) (k : Fin K) (w : Word) {xs : Word} {as : List ℕ}
    (hx : bitDecode xs = some as) :
    decodeNat (load hK k xs w) =
      ∑ i ∈ Finset.univ.filter (fun i => assign hK w as.length i = k), as.get i := by
  rw [decode_list_nat] at hx
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
  rw [blocks_decode_sound hp, Finset.sum_filter]
  unfold load
  dsimp only
  rw [load_run, decode_encodeNat, zero_add]
  have := blocks_length_le hp
  simp only [length_bitEncode_bits, loadState, List.length_append, length_delimit]
  rw [blocks_decode_sound hp] at this
  omega

/-! ### Checking the instance and its certificate -/

private def cost (hK : 0 < K) (xs w : Word) : ℕ :=
  ∑ k : Fin K, decodeNat (load hK k xs w) ^ 2

-- The index set is fixed, so this is a finite composition of binary adders.
private theorem polyCost (hK : 0 < K) {x w : Word → Word} (hx : IsPolyTime x)
    (hw : IsPolyTime w) : IsPolyTime fun s => encodeNat (cost hK (x s) (w s)) := by
  unfold cost
  generalize (Finset.univ : Finset (Fin K)) = ks
  induction ks using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using polyConst (encodeNat 0)
  | @insert k ks hk ih =>
    simpa only [Finset.sum_insert hk, decode_encodeNat] using
      polyPlus (polySquare (polyLoad hK k hx hw)) ih

private def verify (hK : 0 < K) (q : Word × Word) : Bool :=
  let xs := firstFrame q.1
  let j := afterFrame q.1
  (bitDecode (α := MinimumSumOfSquaresFixedKInstance) q.1).isSome &&
    allF (fun _ a => !a.isEmpty) [] xs && frameLt (encodeNat (K - 1)) xs &&
    !j.isEmpty && !decide (decodeNat j < cost hK xs q.2)

private theorem polyVerify (hK : 0 < K) : IsPolyTime (verify hK) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hs := hx.comp polyFirstFrame
  have hj := hx.comp polyAfterFrame
  have hd := polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat _ hx
  have hp := polyAllF (P := fun _ a => !a.isEmpty) (polyNotB (polyAfterFrame.comp polyIsEmpty))
    (polyConst []) hs
  have hl := polyFrameLt (polyConst (encodeNat (K - 1))) hs
  have hc := polyNotB (polyNatLt hj (polyCost hK hs hw))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hd hp) hl)
    (polyNotB (hj.comp polyIsEmpty))) hc
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, decode_encodeNat, verify]

private theorem verify_iff (hK : 0 < K) {x : Word} {as : List ℕ} {j : ℕ}
    (hx : bitDecode x = some (as, j)) (w : Word) :
    verify hK (x, w) = true ↔ WellFormed K (as, j) ∧
      MinimumSumOfSquares.sumOfSquares as (assign hK w as.length) ≤ j := by
  obtain ⟨hs, hj⟩ := decode_pair_fields hx
  have he : decodeNat (afterFrame x) = j := Option.some.inj hj
  have hp : allF (fun _ a => !a.isEmpty) [] (firstFrame x) = as.all (fun a => decide (0 < a)) := by
    apply allF_decode hs
    intro b a hb
    have ha : decodeNat b = a := Option.some.inj hb
    rw [← ha, Bool.eq_iff_iff]
    simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
  have hc : cost hK (firstFrame x) w =
      MinimumSumOfSquares.sumOfSquares as (assign hK w as.length) := by
    unfold cost MinimumSumOfSquares.sumOfSquares
    exact Finset.sum_congr rfl fun k _ => by rw [load_eq hK k w hs]
  have hj' : (afterFrame x).isEmpty = false ↔ 0 < j := by
    simp [← he, Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
  have hlen : K - 1 < as.length ↔ K ≤ as.length := by omega
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and, hp, List.all_eq_true,
    decide_eq_true_eq, frameLt_decode hs, decode_encodeNat, hlen, Bool.not_eq_true', hj',
    he, hc, decide_eq_false_iff_not, not_lt, WellFormed, MinimumSumOfSquares.WellFormed,
    withK, hK, and_assoc]

/-- **MINIMUM SUM OF SQUARES with a fixed number `K ≥ 2` of sets belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumSumOfSquaresFixedK_mem_NP (K : ℕ) (hK : 2 ≤ K) :
    minimumSumOfSquaresFixedKDec K ∈ Cslib.Complexity.NP := by
  classical
  have hk : 0 < K := by omega
  refine ⟨Polynomial.X * Polynomial.C (2 * K.size + 1), verify hk, polyVerify hk, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumSumOfSquaresFixedKInstance) x with
  | none => simp [minimumSumOfSquaresFixedKDec, hx, verify]
  | some i =>
    obtain ⟨as, j⟩ := i
    simp only [minimumSumOfSquaresFixedKDec, hx, decide_eq_true_eq, verify_iff hk hx]
    constructor
    · rintro ⟨hw, f, hf⟩
      change Fin as.length → Fin K at f
      refine ⟨bitEncode (List.ofFn fun i => (f i).val), ?_, hw, ?_⟩
      · have h := list_nat_encode_length_le (List.ofFn fun i => (f i).val) K.size (by
          intro a ha
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
          exact Nat.size_le_size (f i).isLt.le)
        simp only [List.length_ofFn] at h
        simpa using h.trans (Nat.mul_le_mul_right _ (decoded_fst_list_length_le hx))
      · rw [assign_encode hk f]
        exact hf
    · rintro ⟨w, -, hw, hf⟩
      exact ⟨hw, assign hk w as.length, hf⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquaresFixedK
