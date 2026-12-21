/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletionDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Membership in NP for weighted completion time with chains

* `chainsUnitReleaseWeightedCompletion_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletion

open BitstringEncoding ComplexityTheory Computability
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open Cslib.Complexity.PolynomialEncoding (decoded_pair_parts decoded_list_length_le
  decoded_fst_list_length_le)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.Karp (encodeSS)
open Partition (reduceToSubsetSum)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

section Helpers

private abbrev Bits := List Bool

private abbrev InstanceData := ChainsUnitReleaseWeightedCompletionInstance

/-- Each row gives the start time and weighted completion cost of the corresponding job. -/
private abbrev Certificate := List (ℕ × ℕ)

private theorem polyId : IsPolyTime (fun s : Bits => s) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyAnd {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x && g x) := IsPolyTime.combine Bool.and hf hg

private theorem nat_of_decode {b : Bits} {n : ℕ} (h : bitDecode b = some n) :
    decodeNat b = n := Option.some.inj h

private theorem size_decode_le (b : Bits) : (decodeNat b).size ≤ b.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le b

private theorem nat_pair_fields {s : Bits} {p : ℕ × ℕ} (h : bitDecode s = some p) :
    decodeNat (firstFrame s) = p.1 ∧ decodeNat (afterFrame s) = p.2 :=
  ⟨nat_of_decode (decode_pair_fields h).1, nat_of_decode (decode_pair_fields h).2⟩

/-- Read the sum of a framed list using the sum field of the PARTITION reduction. -/
private def sumBits (s : Bits) : Bits :=
  field true false (reduceToSubsetSum s)

private theorem polySum : IsPolyTime sumBits :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyField _ _)

private theorem sumBits_decode {s : Bits} {ns : List ℕ} (h : bitDecode s = some ns) :
    sumBits s = encodeNat ns.sum := by
  rw [sumBits, reduceToSubsetSum, h]
  simp [encodeSS, field_delimit]

private theorem sumBits_three (a b c : Bits) :
    sumBits (delimit a ++ (delimit b ++ delimit c)) =
      encodeNat (decodeNat a + decodeNat b + decodeNat c) := by
  have h : bitDecode (delimit a ++ (delimit b ++ delimit c)) =
      some [decodeNat a, decodeNat b, decodeNat c] := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit,
      Cslib.Complexity.PolynomialEncoding.decode_list_delimit]
    nth_rw 1 [← List.append_nil (delimit c)]
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit]
    rfl
  rw [sumBits_decode h]
  simp [Nat.add_assoc]

/-- Multiplication state, with the remaining bits of the multiplier first. -/
private def mulState (bs : Bits) (m acc : ℕ) : Bits :=
  delimit bs ++ (delimit (encodeNat m) ++ encodeNat acc)

/-- Consume the next multiplier bit. The accumulator is the sum of the partial product and
the current shifted multiplicand. -/
private def mulStep (s : Bits) : Bits :=
  let bs := firstFrame s
  let m := firstFrame (afterFrame s)
  let a := afterFrame (afterFrame s)
  if bs.isEmpty || decide (decodeNat a < decodeNat m) then s
  else
    delimit bs.tail ++
      (delimit (sumBits (delimit m ++ (delimit m ++ delimit []))) ++
        sumBits (delimit a ++ (delimit m ++ delimit (if bs.headD false then m else []))))

private theorem polyMulStep : IsPolyTime mulStep := by
  have hm := polyAfterFrame.comp polyFirstFrame
  have ha := polyAfterFrame.comp polyAfterFrame
  have hd := (polyPack hm (polyPack hm (polyConst (delimit [])))).comp polySum
  have hb := polyIte (polyHead polyFirstFrame) hm (polyConst [])
  have hs := (polyPack ha (polyPack hm (hb.comp polyDelimit))).comp polySum
  exact polyIte (IsPolyTime.combine Bool.or (polyFirstFrame.comp polyIsEmpty)
      (polyNatLt ha hm)) polyId (polyPack (polyFirstFrame.comp polyTail) (polyPack hd hs))

private theorem size_add_self_le (n : ℕ) : (n + n).size ≤ n.size + 1 := by
  have h := Nat.lt_size_self n
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

private theorem size_sum_three_le {m a : ℕ} (h : m ≤ a) (t : Bool) :
    (a + m + (if t then m else 0)).size ≤ a.size + 2 := by
  have ha := Nat.lt_size_self a
  apply Nat.size_le.mpr
  rw [pow_succ, pow_succ]
  cases t <;> simp <;> omega

private theorem mulStep_length (s : Bits) : (mulStep s).length ≤ s.length + 11 := by
  unfold mulStep
  dsimp only
  split
  · omega
  · rename_i h
    have hle : decodeNat (firstFrame (afterFrame s)) ≤ decodeNat (afterFrame (afterFrame s)) := by
      by_contra! hl
      exact h (by simp [hl])
    have h₁ := length_frames s
    have h₂ := length_frames (afterFrame s)
    have h₃ := size_add_self_le (decodeNat (firstFrame (afterFrame s)))
    have h₄ := size_sum_three_le hle ((firstFrame s).headD false)
    have h₅ := size_decode_le (firstFrame (afterFrame s))
    have h₆ := size_decode_le (afterFrame (afterFrame s))
    have h₇ : (firstFrame s).tail.length ≤ (firstFrame s).length := by
      cases firstFrame s <;> simp
    simp only [sumBits_three, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat]
    have hbit : decodeNat (if (firstFrame s).headD false then firstFrame (afterFrame s) else []) =
        (if (firstFrame s).headD false then decodeNat (firstFrame (afterFrame s)) else 0) := by
      split <;> rfl
    rw [hbit]
    simp only [show decodeNat ([] : Bits) = 0 from rfl, Nat.add_zero]
    omega

private theorem mulStep_nil (m a : ℕ) : mulStep (mulState [] m a) = mulState [] m a := by
  simp [mulStep, mulState]

private theorem mulStep_cons (b : Bool) (bs : Bits) {m a : ℕ} (h : m ≤ a) :
    mulStep (mulState (b :: bs) m a) =
      mulState bs (m + m) (a + m + if b then m else 0) := by
  cases b <;> simp [mulStep, mulState, sumBits_three, decode_encodeNat,
    show decodeNat ([] : Bits) = 0 from rfl, Nat.not_lt.mpr h]

private theorem mul_iterate (bs : Bits) {m a fuel : ℕ} (h : m ≤ a) (hf : bs.length ≤ fuel) :
    ∃ m' a', mulStep^[fuel] (mulState bs m a) = mulState [] m' a' ∧
      a' + m = a + m' + MetaMathlibExt.TM2Recursive.bitsVal bs * m := by
  induction bs generalizing m a fuel with
  | nil =>
    refine ⟨m, a, ?_, by simp [MetaMathlibExt.TM2Recursive.bitsVal, Nat.add_comm]⟩
    exact Function.iterate_fixed (mulStep_nil m a) fuel
  | cons b bs ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [Function.iterate_succ_apply, mulStep_cons b bs h]
      obtain ⟨m', a', he, hv⟩ := ih (m := m + m) (a := a + m + if b then m else 0)
        (by omega) (by simpa using hf)
      refine ⟨m', a', he, ?_⟩
      let v := MetaMathlibExt.TM2Recursive.bitsVal bs
      change a' + (m + m) = a + m + (if b then m else 0) + m' + v * (m + m) at hv
      change a' + m = a + m' + (2 * v + cond b 1 0) * m
      have hval : (2 * v + cond b 1 0) * m = v * (m + m) + cond b 1 0 * m := by ring
      rw [hval]
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.cond_false,
        Bool.cond_true, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hv ⊢ <;> omega

/-- Start multiplication with the canonical multiplier and equal initial multiplicand and
accumulator. -/
private def mulInit (s : Bits) : Bits :=
  let m := firstFrame s
  let n := firstFrame (afterFrame s)
  let a := sumBits (delimit m ++ (delimit [] ++ delimit []))
  delimit (sumBits (delimit n ++ (delimit [] ++ delimit []))) ++ (delimit a ++ a)

private theorem polyMulInit : IsPolyTime mulInit := by
  have hn := polyAfterFrame.comp polyFirstFrame
  have ha := (polyPack polyFirstFrame (polyConst (delimit [] ++ delimit []))).comp polySum
  exact polyPack ((polyPack hn (polyConst (delimit [] ++ delimit []))).comp polySum)
    (polyPack ha ha)

private def mulRun (s : Bits) : Bits :=
  mulStep^[(bitEncode (mulInit s)).length + 1] (mulInit s)

private theorem polyMulRun : IsPolyTime mulRun := by
  refine polyMulInit.comp (IsPolyTime.iterate polyMulStep 33 ?_)
  intro s
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have := mulStep_length s
  omega

/-- Compare the accumulator with the claimed product plus the final shifted multiplicand. -/
private def productEq (m n cost : Bits) : Bool :=
  let r := mulRun (delimit m ++ delimit n)
  let t := firstFrame (afterFrame r)
  decide (decodeNat (afterFrame (afterFrame r)) =
    decodeNat (sumBits (delimit cost ++ (delimit t ++ delimit []))))

private theorem polyProductEq {f g h : Bits → Bits} (hf : IsPolyTime f)
    (hg : IsPolyTime g) (hh : IsPolyTime h) :
    IsPolyTime fun s => productEq (f s) (g s) (h s) := by
  have hr := (polyPack hf (hg.comp polyDelimit)).comp polyMulRun
  have ht := (hr.comp polyAfterFrame).comp polyFirstFrame
  exact polyNatEq ((hr.comp polyAfterFrame).comp polyAfterFrame)
    ((polyPack hh (polyPack ht (polyConst (delimit [])))).comp polySum)

private theorem productEq_spec (m n cost : Bits) :
    productEq m n cost = decide (decodeNat cost = decodeNat m * decodeNat n) := by
  let bs := encodeNat (decodeNat n)
  let a := decodeNat m
  have hi : mulInit (delimit m ++ delimit n) = mulState bs a a := by
    simp [mulInit, mulState, bs, a, sumBits_three,
      show decodeNat ([] : Bits) = 0 from rfl,
      show firstFrame (delimit n) = n by simpa using firstFrame_delimit n []]
  have hf : bs.length ≤ (bitEncode (mulState bs a a)).length + 1 := by
    simp [length_bitEncode_bits, mulState]
    omega
  obtain ⟨m', a', he, hv⟩ := mul_iterate bs (m := a) (a := a) le_rfl hf
  rw [productEq, mulRun, hi, he]
  simp only [mulState, afterFrame_delimit, firstFrame_delimit, sumBits_three,
    decode_encodeNat, show decodeNat ([] : Bits) = 0 from rfl, Nat.add_zero]
  rw [MetaMathlibExt.TM2Recursive.bitsVal_encodeNat] at hv
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [Nat.mul_comm]
  dsimp [a] at hv
  omega

private theorem frames_repr {fuel : ℕ} {s : Bits} {ps : List Bits}
    (h : undelimitBlocksAux fuel s = some ps) : s = (ps.map delimit).flatten := by
  induction fuel generalizing s ps with
  | zero =>
    cases s with
    | nil =>
      have : ps = [] := Option.some.inj h.symm
      subst ps
      rfl
    | cons b s => simp [undelimitBlocksAux] at h
  | succ fuel ih =>
    cases s with
    | nil =>
      have : ps = [] := Option.some.inj h.symm
      subst ps
      rfl
    | cons b s =>
      change (undelimit (b :: s)).bind
        (fun q => (undelimitBlocksAux fuel q.2).map (q.1 :: ·)) = some ps at h
      obtain ⟨⟨q, t⟩, hqt, ht⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨qs, hqs, rfl⟩ := Option.map_eq_some_iff.mp ht
      have htail : t = (qs.map delimit).flatten := ih hqs
      rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hqt, htail]
      rfl

/-- Decode the raw frames of a list in order. -/
private theorem decode_list_repr {α : Type} [BitstringEncoding α]
    {s : Bits} {l : List α} (h : bitDecode s = some l) :
    ∃ ps : List Bits, s = (ps.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode b = some a) ps l := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some l at h
  obtain ⟨ps, hp, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, frames_repr hp, List.mapM_eq_some_iff_forall₂.mp h⟩

/-- The finite-state scan selecting either component of a pair payload. -/
private def projectionStep (left : Bool) : Option Bool → Bool → Option Bool × Bits
  | none, b => (none, if left then [] else [b])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, if left then [b] else [])

private def project (left : Bool) : Bits → Bits :=
  frameMap (projectionStep left) (fun _ => []) (some false)

private theorem polyProject (left : Bool) : IsPolyTime (project left) :=
  polyFrameMap _ _ _

private theorem projection_scan (left : Bool) (p r : Bits) :
    scan (projectionStep left) (fun _ => []) (some false) (delimit p ++ r) =
      if left then p else r := by
  have ht : scan (projectionStep left) (fun _ => []) none r =
      if left then [] else r := by
    induction r with
    | nil => cases left <;> rfl
    | cons b r ih => cases left <;> simp_all [scan, projectionStep]
  induction p with
  | nil => cases left <;> simpa [delimit, scan, projectionStep] using ht
  | cons b p ih => cases left <;> simp_all [delimit, scan, projectionStep]

private theorem project_decode (left : Bool) {s : Bits} {ps : Certificate}
    (h : bitDecode s = some ps) :
    bitDecode (project left s) = some (ps.map fun p => if left then p.1 else p.2) := by
  obtain ⟨bs, rfl, hs⟩ := decode_list_repr h
  rw [project, frameMap_frames, bitDecode, show
    (BitstringEncoding.toEncoding (α := List ℕ)).decode _ =
      (undelimitBlocks _).bind (List.mapM bitDecode) from rfl]
  have he : ((bs.map (scan (projectionStep left) (fun _ => []) (some false))).map delimit) =
      bs.map (fun p => delimit (scan (projectionStep left) (fun _ => []) (some false) p)) :=
    List.map_map
  rw [← he]
  rw [undelimitBlocks_flatten_delimit]
  change (bs.map (scan (projectionStep left) (fun _ => []) (some false))).mapM bitDecode = _
  clear h
  induction hs with
  | nil => rfl
  | cons hb _ ih =>
    obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hb
    cases left <;> simp [projection_scan, hp, hr, ih]

private def sameNat (p q : Bits) : Bool :=
  decide (decodeNat p = decodeNat q)

private def distinctStep (s : Bits) : Bits :=
  if s.headD false && !s.tail.isEmpty then
    if anyF sameNat (firstFrame s.tail) (afterFrame s.tail) then []
    else true :: afterFrame s.tail
  else s

private theorem polyDistinctStep : IsPolyTime distinctStep := by
  have htail := polyTail
  have hp := htail.comp polyFirstFrame
  have hr := htail.comp polyAfterFrame
  exact polyIte (polyAnd (polyHead polyId) (polyNotB (htail.comp polyIsEmpty)))
    (polyIte (polyAnyF (polyNatEq polyFirstFrame polyAfterFrame) hp hr)
      (polyConst []) (polyAppend (polyConst [true]) hr)) polyId

private theorem distinctStep_length (s : Bits) : (distinctStep s).length ≤ s.length := by
  unfold distinctStep
  split
  · split
    · simp
    · have ht := length_afterFrame_le s.tail
      cases s <;> simp_all
  · exact le_rfl

private def distinct (s : Bits) : Bool :=
  let t := true :: s
  (distinctStep^[(bitEncode t).length + 1] t).headD false

private theorem polyDistinct : IsPolyTime distinct := by
  apply polyHead
  refine (polyAppend (polyConst [true]) polyId).comp (IsPolyTime.iterate polyDistinctStep 0 ?_)
  intro s
  simpa only [length_bitEncode_bits, Nat.add_zero] using
    Nat.mul_le_mul_left 3 (distinctStep_length s)

private theorem distinct_iterate (ps : List Bits) (fuel : ℕ) (h : ps.length ≤ fuel) :
    (distinctStep^[fuel] (true :: (ps.map delimit).flatten)).headD false = true ↔
      (ps.map decodeNat).Nodup := by
  induction ps generalizing fuel with
  | nil =>
    rw [show true :: (([] : List Bits).map delimit).flatten = [true] from rfl,
      Function.iterate_fixed (show distinctStep [true] = [true] from rfl)]
    simp
  | cons p ps ih =>
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      have hne : (delimit p ++ (ps.map delimit).flatten).isEmpty = false := by
        cases p <;> rfl
      simp only [List.map_cons, List.flatten_cons, Function.iterate_succ_apply, distinctStep,
        List.headD_cons, List.tail_cons, hne, Bool.not_false, Bool.and_self, ↓reduceIte,
        firstFrame_delimit, afterFrame_delimit, anyF, undelimitBlocks_flatten_delimit,
        List.nodup_cons]
      have hmem : ps.any (sameNat p) = true ↔ decodeNat p ∈ ps.map decodeNat := by
        simp only [List.any_eq_true, sameNat, decide_eq_true_eq, List.mem_map]
        exact exists_congr fun b => and_congr_right fun _ => eq_comm
      by_cases hp : decodeNat p ∈ ps.map decodeNat
      · have hb := hmem.mpr hp
        simp only [hb, ite_true, Function.iterate_fixed (show distinctStep [] = [] from rfl),
          List.headD_nil, Bool.false_eq_true, hp, not_true_eq_false, false_and]
      · have hb := Bool.eq_false_iff.mpr (mt hmem.mp hp)
        simp only [hb, Bool.false_eq_true, ite_false, hp, not_false_eq_true, true_and]
        exact ih fuel (by simpa using h)

private theorem distinct_decode {s : Bits} {ns : List ℕ} (h : bitDecode s = some ns) :
    distinct s = true ↔ ns.Nodup := by
  obtain ⟨ps, rfl, hp⟩ := decode_list_repr h
  have he : ps.map decodeNat = ns := by
    clear h
    induction hp with
    | nil => rfl
    | cons hb _ ih => simp [nat_of_decode hb, ih]
  unfold distinct
  rw [← he]
  apply distinct_iterate
  have := length_le_length_flatten_delimit ps
  simp only [length_bitEncode_bits, List.length_cons]
  omega

/-- Check release dates and the claimed product at a single job. -/
private def jobCheck (_ j row : Bits) : Bool :=
  !decide (decodeNat (firstFrame row) < decodeNat (firstFrame j)) &&
    productEq (afterFrame j)
      (sumBits (delimit (firstFrame row) ++ (delimit [true] ++ delimit []))) (afterFrame row)

private theorem polyJobCheck :
    IsPolyTime fun s => jobCheck (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hj := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have hs := hr.comp polyFirstFrame
  exact polyAnd (polyNotB (polyNatLt hs (hj.comp polyFirstFrame)))
    (polyProductEq (hj.comp polyAfterFrame)
      ((polyPack hs (polyConst (delimit [true] ++ delimit []))).comp polySum)
      (hr.comp polyAfterFrame))

private theorem jobCheck_decode (c : Bits) {j r : Bits} {a b : ℕ × ℕ}
    (hj : bitDecode j = some a) (hr : bitDecode r = some b) :
    jobCheck c j r = (decide (a.1 ≤ b.1) && decide (b.2 = a.2 * (b.1 + 1))) := by
  obtain ⟨ha₁, ha₂⟩ := nat_pair_fields hj
  obtain ⟨hb₁, hb₂⟩ := nat_pair_fields hr
  simp [jobCheck, productEq_spec, sumBits_three, ha₁, ha₂, hb₁, hb₂, decode_encodeNat,
    show decodeNat ([true] : Bits) = 1 from rfl, show decodeNat ([] : Bits) = 0 from rfl,
    ← decide_not]

/-- Check both endpoints of an arc and compare their start times. -/
private def edgeCheck (c e : Bits) : Bool :=
  frameLt (firstFrame e) (afterFrame c) && frameLt (afterFrame e) (afterFrame c) &&
    decide (decodeNat (frameAt (firstFrame e) (firstFrame c)) <
      decodeNat (frameAt (afterFrame e) (firstFrame c)))

private theorem polyEdgeCheck :
    IsPolyTime fun s => edgeCheck (firstFrame s) (afterFrame s) := by
  have h₁ := polyAfterFrame.comp polyFirstFrame
  have h₂ := polyAfterFrame.comp polyAfterFrame
  have hc := polyFirstFrame.comp polyFirstFrame
  have hj := polyFirstFrame.comp polyAfterFrame
  exact polyAnd (polyAnd (polyFrameLt h₁ hj) (polyFrameLt h₂ hj))
    (polyNatLt (polyFrameAt h₁ hc) (polyFrameAt h₂ hc))

private theorem edgeCheck_decode {s j e : Bits} {ns : List ℕ} {js : List (ℕ × ℕ)}
    {a : ℕ × ℕ} (hs : bitDecode s = some ns) (hj : bitDecode j = some js)
    (hl : ns.length = js.length) (he : bitDecode e = some a) :
    edgeCheck (delimit s ++ j) e = true ↔
      ∃ h₁ : a.1 < js.length, ∃ h₂ : a.2 < js.length,
        ns[a.1]'(by omega) < ns[a.2]'(by omega) := by
  obtain ⟨he₁, he₂⟩ := nat_pair_fields he
  simp only [edgeCheck, firstFrame_delimit, afterFrame_delimit, frameLt_decode hj, he₁, he₂,
    Bool.and_eq_true, decide_eq_true_eq]
  by_cases h₁ : a.1 < js.length
  · by_cases h₂ : a.2 < js.length
    · have h₃ : decodeNat (firstFrame e) < ns.length := by omega
      have h₄ : decodeNat (afterFrame e) < ns.length := by omega
      have h₅ := nat_of_decode (frameAt_decode hs h₃)
      have h₆ := nat_of_decode (frameAt_decode hs h₄)
      simp [h₁, h₂, h₅, h₆, he₁, he₂]
    · simp [h₂]
  · simp [h₁]

/-- All checks on the raw instance and certificate, including parsing both inputs. -/
private def verifyRaw (x w : Bits) : Bool :=
  let jobs := firstFrame x
  let arcs := firstFrame (afterFrame x)
  let cap := afterFrame (afterFrame x)
  let starts := project true w
  (bitDecode (α := InstanceData) x).isSome && (bitDecode (α := Certificate) w).isSome &&
    all2 jobCheck [] jobs w && distinct starts &&
    distinct (project true arcs) && distinct (project false arcs) &&
    allF edgeCheck (delimit starts ++ jobs) arcs &&
    !decide (decodeNat cap < decodeNat (sumBits (project false w)))

private theorem polyVerifyRaw {X W : Bits → Bits} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => verifyRaw (X s) (W s) := by
  have hj := hX.comp polyFirstFrame
  have ha := (hX.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hX.comp polyAfterFrame).comp polyAfterFrame
  have hs := hW.comp (polyProject true)
  have hp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi := polyDecodable_prod hp (polyDecodable_prod hp polyDecodable_nat)
  refine polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (hi X hX) (hp W hW))
    (polyAll2 polyJobCheck (polyConst []) hj hW)) (hs.comp polyDistinct))
    ((ha.comp (polyProject true)).comp polyDistinct))
    ((ha.comp (polyProject false)).comp polyDistinct))
    (polyAllF polyEdgeCheck (polyPack hs hj) ha)) ?_
  exact polyNotB (polyNatLt hk ((hW.comp (polyProject false)).comp polySum))

private def verify (q : Bits × Bits) : Bool := verifyRaw q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine polyFromRaw (polyVerifyRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) ?_
  rintro ⟨x, w⟩
  change verifyRaw (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
  simp [unframeBits_encode, verify]

private def certificateOf (i : InstanceData) (σ : Job i → ℕ) : Certificate :=
  List.ofFn fun j => (σ j, weight i j * (σ j + 1))

private theorem all_zip_iff {α β : Type} {as : List α} {bs : List β}
    (hl : as.length = bs.length) {P : α → β → Prop} :
    (∀ q ∈ as.zip bs, P q.1 q.2) ↔
      ∀ j : Fin as.length, P (as.get j) (bs[j.val]'(by omega)) := by
  constructor
  · intro h j
    have hj : j.val < (as.zip bs).length := by
      simpa only [List.length_zip, ← hl, min_self] using j.isLt
    have he := h _ (List.getElem_mem hj)
    simpa [List.getElem_zip] using he
  · intro h q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zip, hl, min_self] at hj
    simpa [List.getElem_zip] using h ⟨j, by omega⟩

private theorem row_sum {i : InstanceData} (rows : Certificate)
    (h : rows.length = i.1.length) :
    (rows.map Prod.snd).sum = ∑ j : Job i, (rows.get ⟨j.val, by omega⟩).2 := by
  have he : rows = List.ofFn (fun j : Job i => rows.get ⟨j.val, by omega⟩) := by
    apply List.ext_getElem
    · simp [h]
    · simp
  conv_lhs => rw [he, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem starts_nodup {i : InstanceData} {rows : Certificate}
    (h : rows.length = i.1.length) :
    (rows.map Prod.fst).Nodup ↔
      Function.Injective (fun j : Job i => (rows.get ⟨j.val, by omega⟩).1) := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h₁ j k hjk
    have hh := h₁ (a₁ := ⟨j.val, by simp [h]⟩)
      (a₂ := ⟨k.val, by simp [h]⟩) (by simpa using hjk)
    exact Fin.ext (congrArg (fun a : Fin (rows.map Prod.fst).length => a.val) hh)
  · intro h₁ j k hjk
    have hj : j.val < i.1.length := by simpa [← h] using j.isLt
    have hk : k.val < i.1.length := by simpa [← h] using k.isLt
    exact Fin.ext (congrArg (fun a : Job i => a.val) (h₁ (a₁ := ⟨j.val, hj⟩) (a₂ := ⟨k.val, hk⟩)
      (by simpa using hjk)))

private theorem path_lt {i : InstanceData} {σ : Job i → ℕ}
    (h : ∀ j k, Arc i j k → σ j < σ k) :
    ∀ j k, Precedes i j k → σ j < σ k := by
  intro j k hjk
  induction hjk with
  | single e => exact h _ _ e
  | tail _ e ih => exact ih.trans (h _ _ e)

private theorem verify_decode {x w : Bits} {i : InstanceData} {rows : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rows) :
    verify (x, w) = true ↔ WellFormed i ∧
      ∃ σ : Job i → ℕ, rows = certificateOf i σ ∧
        IsOneProcessorSchedule (fun _ => 1) σ ∧
        (∀ j, releaseDate i j ≤ σ j) ∧
        (∀ j k, Precedes i j k → σ j + 1 ≤ σ k) ∧
        ∑ j, weight i j * (σ j + 1) ≤ i.2.2 := by
  classical
  obtain ⟨jobs, arcs, K⟩ := i
  obtain ⟨jb, rest, rfl, hj, hrest⟩ := decoded_pair_parts hx
  obtain ⟨ab, kb, rfl, ha, hk⟩ := decoded_pair_parts hrest
  have hstart := project_decode true hw
  have hcost := project_decode false hw
  have htail := project_decode true ha
  have hhead := project_decode false ha
  simp only [ite_true] at hstart htail
  simp only [Bool.false_eq_true, ite_false] at hcost hhead
  have hzip := all2_decode hj hw (fun _ _ _ _ h₁ h₂ => jobCheck_decode [] h₁ h₂)
  simp only [verify, verifyRaw, hx, hw, Option.isSome_some, Bool.true_and, firstFrame_delimit,
    afterFrame_delimit, hzip, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hl : rows.length = jobs.length
  · let i : InstanceData := (jobs, arcs, K)
    let σ : Job i → ℕ := fun j => (rows.get ⟨j.val, by simp [i, hl]⟩).1
    let edgeOk (a : ℕ × ℕ) : Prop :=
      ∃ h₁ : a.1 < jobs.length, ∃ h₂ : a.2 < jobs.length, σ ⟨a.1, h₁⟩ < σ ⟨a.2, h₂⟩
    have he : allF edgeCheck (delimit (project true w) ++ jb) ab = arcs.all (fun a =>
        decide (edgeOk a)) := by
      apply allF_decode ha
      intro e a h
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, edgeCheck_decode hstart hj (by simpa using hl) h]
      simp [edgeOk, σ]
    rw [he, distinct_decode hstart, distinct_decode htail, distinct_decode hhead,
      sumBits_decode hcost, decode_encodeNat, nat_of_decode hk]
    simp only [hl, true_and, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rw [all_zip_iff hl.symm (P := fun a b => a.1 ≤ b.1 ∧ b.2 = a.2 * (b.1 + 1)),
      starts_nodup (i := i) (rows := rows) hl, row_sum (i := i) rows hl]
    constructor
    · rintro ⟨⟨⟨⟨⟨hjobs, hinj⟩, ht⟩, hh⟩, he⟩, hc⟩
      have hp : ∀ j k : Job i, Precedes i j k → σ j < σ k :=
        path_lt fun j k hjk => by
          obtain ⟨_, _, h⟩ := he (j.val, k.val) hjk
          exact h
      have hr : rows = certificateOf i σ := by
        apply List.ext_getElem
        · simpa [certificateOf, i] using hl
        · intro j hj hj'
          exact Prod.ext (by simp [certificateOf, σ]) (by
            simpa [certificateOf, i, σ, weight] using (hjobs ⟨j, by omega⟩).2)
      refine ⟨⟨fun a ha => ?_, ht, hh, fun j h => (Nat.lt_irrefl _) (hp j j h)⟩,
        σ, hr, ⟨hinj, fun _ _ h => h⟩, fun j => (hjobs j).1,
        hp, ?_⟩
      · obtain ⟨h₁, h₂, -⟩ := he a ha
        exact ⟨h₁, h₂⟩
      · exact (Finset.sum_le_sum fun j _ => le_of_eq (hjobs j).2.symm).trans hc
    · rintro ⟨hwf, τ, hr, hσ, hrel, hp, hc⟩
      have ht : ∀ j : Job i, rows.get ⟨j.val, by simp [i, hl]⟩ =
          (τ j, weight i j * (τ j + 1)) := by
        intro j
        simp [hr, certificateOf]
        rfl
      have hstartEq (j : Job i) : σ j = τ j := congrArg Prod.fst (ht j)
      refine ⟨⟨⟨⟨⟨fun j => ?_, ?_⟩, hwf.2.1⟩, hwf.2.2.1⟩, ?_⟩, ?_⟩
      · change releaseDate i j ≤ σ j ∧
          (rows.get ⟨j.val, by simp [hl]⟩).2 = weight i j * (σ j + 1)
        rw [hstartEq]
        exact ⟨hrel j, congrArg Prod.snd (ht j)⟩
      · intro j k hjk
        exact hσ.1 ((hstartEq j).symm.trans (hjk.trans (hstartEq k)))
      · intro a ha
        obtain ⟨h₁, h₂⟩ := hwf.1 a ha
        exact ⟨h₁, h₂, by
          rw [hstartEq, hstartEq]
          exact hp _ _ (.single ha)⟩
      · simpa only [ht] using hc
  · simp only [hl, eq_comm (a := jobs.length), false_and, false_iff]
    rintro ⟨_, σ, he, _⟩
    apply hl
    rw [he, certificateOf, List.length_ofFn]

/-- Moving late jobs earlier in their existing order preserves feasibility. -/
private theorem compress {i : InstanceData} {limit : ℕ}
    (hr : ∀ j, releaseDate i j ≤ limit)
    (hf : ChainsUnitReleaseWeightedCompletionFeasible i) :
    ∃ σ : Job i → ℕ, (∀ j, σ j ≤ limit + i.1.length) ∧
      IsOneProcessorSchedule (fun _ => 1) σ ∧
      (∀ j, releaseDate i j ≤ σ j) ∧
      (∀ j k, Precedes i j k → σ j + 1 ≤ σ k) ∧
      ∑ j, weight i j * (σ j + 1) ≤ i.2.2 := by
  obtain ⟨τ, hτ, hrel, hp, hc⟩ := hf
  let earlier (j : Job i) := Finset.univ.filter fun k => τ k < τ j
  let σ (j : Job i) := min (τ j) (limit + (earlier j).card)
  have hmono : ∀ j k, τ j < τ k → σ j < σ k := by
    intro j k hjk
    have hs : earlier j ⊂ earlier k := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun t ht => ?_, fun he => ?_⟩
      · simp only [earlier, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ht.trans hjk
      · have hm : j ∈ earlier k := by simp [earlier, hjk]
        rw [← he] at hm
        simp [earlier] at hm
    exact min_lt_min hjk (Nat.add_lt_add_left (Finset.card_lt_card hs) _)
  refine ⟨σ, fun j => ?_, ⟨?_, fun _ _ h => h⟩, fun j => ?_,
    fun j k h => hmono j k (hp j k h), ?_⟩
  · have hcard : (earlier j).card ≤ i.1.length := by
      simpa using (Finset.card_le_univ (earlier j))
    exact (min_le_right _ _).trans (Nat.add_le_add_left hcard _)
  · intro j k he
    apply hτ.1
    rcases lt_trichotomy (τ j) (τ k) with h | h | h
    · exact False.elim ((hmono j k h).ne he)
    · exact h
    · exact False.elim ((hmono k j h).ne he.symm)
  · exact le_min (hrel j) ((hr j).trans (Nat.le_add_right _ _))
  · exact (Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_left _ _) _)).trans hc

private theorem input_bounds {x : Bits} {i : InstanceData} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ (∀ j, (releaseDate i j).size ≤ x.length + 1) ∧
      i.2.2.size ≤ x.length + 1 := by
  obtain ⟨jobs, arcs, K⟩ := i
  obtain ⟨jb, r, rfl, hj, hr⟩ := decoded_pair_parts hx
  obtain ⟨ab, kb, rfl, -, hk⟩ := decoded_pair_parts hr
  refine ⟨decoded_fst_list_length_le hx, ?_, ?_⟩
  · intro j
    have h := sum_le_of_decode (fun p : ℕ × ℕ => p.1.size) (fun b p hb => by
      obtain ⟨a, r, rfl, ha, _⟩ := decoded_pair_parts hb
      have h := size_decode_le a
      rw [nat_of_decode ha] at h
      simp only [List.length_append, length_delimit]
      omega) hj
    have hj' : jobs.get j ∈ jobs := List.get_mem ..
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : ℕ × ℕ => p.1.size) hj')
    simp only [List.length_append, length_delimit] at *
    exact this.trans (h.trans (by omega))
  · have h := size_decode_le kb
    rw [nat_of_decode hk] at h
    simp only [List.length_append, length_delimit]
    omega

private theorem certificate_length {i : InstanceData} {x : Bits} (hx : bitDecode x = some i)
    {σ : Job i → ℕ} (hσ : ∀ j, (σ j).size ≤ x.length + 2)
    (hc : ∑ j, weight i j * (σ j + 1) ≤ i.2.2) :
    (bitEncode (certificateOf i σ)).length ≤ 17 * (x.length + 1)^2 := by
  obtain ⟨hn, _, hk⟩ := input_bounds hx
  have hlen (l : Certificate)
      (h : ∀ p ∈ l, p.1.size ≤ x.length + 2 ∧ p.2.size ≤ x.length + 1) :
      (bitEncode l).length ≤ l.length * (6 * x.length + 13) := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons p ps ih =>
      obtain ⟨ha, hb⟩ := h p (by simp)
      have ht := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      change (delimit (bitEncode p) ++ bitEncode ps).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
        List.length_cons, Nat.add_mul]
      omega
  have he := hlen (certificateOf i σ) (fun p hp => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨hσ j, (Nat.size_le_size ?_).trans hk⟩
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hc)
  have hcount : (certificateOf i σ).length ≤ x.length := by
    simpa [certificateOf] using hn
  exact he.trans ((Nat.mul_le_mul_right _ hcount).trans (by nlinarith))

end Helpers

/-- **SINGLE-MACHINE WEIGHTED COMPLETION TIME with chains, unit processing times and release dates
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem chainsUnitReleaseWeightedCompletion_mem_NP :
    chainsUnitReleaseWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 17 * (Polynomial.X + 1)^2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := InstanceData) x with
  | none => simp [chainsUnitReleaseWeightedCompletionDec, verify, verifyRaw, hx]
  | some i =>
    simp only [chainsUnitReleaseWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨hn, hr, _⟩ := input_bounds hx
      have hrel j : releaseDate i j ≤ 2 ^ (x.length + 1) :=
        (Nat.size_le.mp (hr j)).le
      obtain ⟨σ, hs, hσ, hr, hp, hc⟩ := compress hrel hf
      have hsize j : (σ j).size ≤ x.length + 2 := by
        apply Nat.size_le.mpr
        have hpow : x.length < 2 ^ (x.length + 1) :=
          (Nat.lt_two_pow_self (n := x.length)).trans_le (by rw [pow_succ]; omega)
        rw [show x.length + 2 = (x.length + 1) + 1 by omega, pow_succ]
        have := hs j
        omega
      refine ⟨bitEncode (certificateOf i σ), ?_, ?_⟩
      · simpa using certificate_length hx hsize hc
      · exact (verify_decode hx (bitDecode_bitEncode _)).mpr
          ⟨hw, σ, rfl, hσ, hr, hp, hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, verifyRaw, hw] at hv
      | some rows =>
        obtain ⟨hwf, σ, -, hσ, hr, hp, hc⟩ := (verify_decode hx hw).mp hv
        exact ⟨hwf, σ, hσ, hr, hp, hc⟩

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletion
