/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Fold
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Weighted completion time on a fixed number of processors belongs to NP

The certificate lists the start times in task order. Since all weights are positive, a total
cost at most `K` bounds each start by `K`. It suffices to count running tasks at each start:
if any tasks are running at a given time, they were all running at the latest of their starts.

The verifier sums over pairs of frames, once for the objective and once per start for the
counts. Its loops use `IsPolyTime.iterate`, including for binary addition and multiplication;
no loop counts up to a value given in binary. The frame operations follow
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`, and the transfer of the
verifier to encoded pairs follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
The adder uses the equations from `CSLibExt.Computability.Complexity.Karp.SubsetSumVerify`.

Source: direct proof for the definitions in `ParallelFixedMachinesWeightedCompletionTimeDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.TM2Recursive (encodeNat_eq_cons encodeNat_zero)

/-! ### Binary arithmetic -/

private theorem add_size (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Nat.size_le.mp (le_max_left a.size b.size)
  have := Nat.size_le.mp (le_max_right a.size b.size)
  omega

-- A fold with bounded growth. Its state is the unread bits followed by the accumulator.
private theorem polyBitFold (f : Bits → Bool → Bits)
    (hf : ∀ {x : Bits → Bits} {b : Bits → Bool}, IsPolyTime x → IsPolyTime b →
      IsPolyTime fun s => f (x s) (b s))
    (hlen : ∀ x b, (f x b).length ≤ x.length + 4)
    {xs z : Bits → Bits} (hx : IsPolyTime xs) (hz : IsPolyTime z) :
    IsPolyTime fun s => (xs s).foldl f (z s) := by
  let step (s : Bits) := if (firstFrame s).isEmpty then s else
    delimit (firstFrame s).tail ++ f (afterFrame s) ((firstFrame s).headD false)
  have hp : IsPolyTime step := polyIte (polyFirstFrame.comp polyIsEmpty)
    (isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst)
    (polyPack (polyFirstFrame.comp polyTail) (hf polyAfterFrame (polyHead polyFirstFrame)))
  have hi := hp.iterate 15 fun s => by
    have := length_frames s
    have := hlen (afterFrame s) ((firstFrame s).headD false)
    simp only [step, length_bitEncode_bits]
    split
    · omega
    rw [List.length_append, length_delimit, List.length_tail]
    omega
  have run (l a : Bits) (n : ℕ) (h : l.length ≤ n) :
      afterFrame (step^[n] (delimit l ++ a)) = l.foldl f a := by
    induction l generalizing a n with
    | nil =>
      rw [Function.iterate_fixed (show step (delimit [] ++ a) = delimit [] ++ a by simp [step])]
      simp
    | cons b l ih =>
      cases n with
      | zero => simp at h
      | succ n =>
        rw [Function.iterate_succ_apply, List.foldl_cons]
        have he : step (delimit (b :: l) ++ a) = delimit l ++ f a b := by simp [step]
        rw [he, ih _ _ (by simpa using h)]
  convert ((polyPack hx hz).comp hi).comp polyAfterFrame using 2 with s
  exact (run _ _ _ (by rw [length_bitEncode_bits, List.length_append, length_delimit]; omega)).symm

open Cslib.Complexity.Karp.SSVerify (incB addB carry addB_encodeNat)

-- As each bit of the second operand arrives, keep the unread first operand, the carry
-- and the low bits already written. Finish by propagating the last carry.
private def addDigit (s : Bits) (b : Bool) : Bits :=
  let x := firstFrame s
  let a := x.headD false
  let c := (afterFrame s).headD false
  delimit x.tail ++ (carry a b c :: ((afterFrame s).tail ++ [a ^^ b ^^ c]))

private def finishAdd (s : Bits) : Bits :=
  (afterFrame s).tail ++ incB ((afterFrame s).headD false) (firstFrame s)

private theorem polyNatAdd {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => encodeNat (decodeNat (x s) + decodeNat (y s)) := by
  have hi (c : Bool) : IsPolyTime (incB c) := by
    let step (d a : Bool) := (a && d, [a ^^ d])
    let done (d : Bool) := if d then [true] else []
    have he : incB c = scan step done c := by
      funext u
      induction u generalizing c with
      | nil => rfl
      | cons a u ih => simp [incB, scan, step, ih]
    rw [he]
    exact polyScan _ _ _
  have hf : IsPolyTime finishAdd := by
    have h := polyIte (polyHead polyAfterFrame) (polyFirstFrame.comp (hi true))
      (polyFirstFrame.comp (hi false))
    convert polyAppend (polyAfterFrame.comp polyTail) h using 2 with s
    simp only [finishAdd, Function.comp_apply]
    cases (afterFrame s).headD false <;> rfl
  have hd : ∀ {s : Bits → Bits} {b : Bits → Bool}, IsPolyTime s → IsPolyTime b →
      IsPolyTime fun t => addDigit (s t) (b t) := by
    intro s b hs hb
    have ha := polyHead (hs.comp polyFirstFrame)
    have hc := polyHead (hs.comp polyAfterFrame)
    have hab := combine Bool.xor ha hb
    have hcarry := combine Bool.or (combine Bool.and ha hb) (combine Bool.and hc hab)
    have hout := (combine Bool.xor hab hc).comp isPolyTime_singleton
    exact polyPack ((hs.comp polyFirstFrame).comp polyTail)
      (polyAppend (hcarry.comp isPolyTime_singleton)
        (polyAppend ((hs.comp polyAfterFrame).comp polyTail) hout))
  have hl (s : Bits) (b : Bool) : (addDigit s b).length ≤ s.length + 4 := by
    have := length_frames s
    simp only [addDigit, List.length_append, length_delimit, List.length_tail, List.length_cons,
      List.length_nil]
    omega
  have he (v u z : Bits) (c : Bool) :
      finishAdd (v.foldl addDigit (delimit u ++ (c :: z))) = z ++ addB c u v := by
    induction v generalizing u c z with
    | nil => simp [finishAdd, addB]
    | cons b v ih =>
      rw [List.foldl_cons, addB]
      simp only [addDigit, firstFrame_delimit, afterFrame_delimit, List.headD_cons, List.tail_cons]
      rw [ih, List.append_assoc, List.singleton_append]
  have norm := NormalizeMachine.isPolyTime_normalizeNat
  have hp := polyBitFold addDigit hd hl (hy.comp norm) (polyPack (hx.comp norm) (polyConst [false]))
  convert hp.comp hf using 2 with s
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode, he, addB_encodeNat,
    Bool.toNat_false, Nat.add_zero, List.nil_append]

-- The leading one initializes the partial product to the multiplicand. For smaller partial
-- products (unreachable), skip the update to bound growth even on arbitrary states.
private def mulDigit (s : Bits) (b : Bool) : Bits :=
  let x := firstFrame s
  let z := afterFrame s
  let a := decodeNat x
  let p := decodeNat z
  delimit x ++ (if decide (p < a) then z else encodeNat (p + p + (if b then a else 0)))

private theorem mulDigit_length (s : Bits) (b : Bool) : (mulDigit s b).length ≤ s.length + 4 := by
  have := length_frames s
  simp only [mulDigit, List.length_append, length_delimit, decide_eq_true_eq]
  split
  · omega
  next h =>
    rw [BinaryNatEncoding.length_encodeNat]
    let p := decodeNat (afterFrame s)
    let a := decodeNat (firstFrame s)
    have hp := length_normalizeNat_le (afterFrame s)
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at hp
    have ha : (if b then a else 0).size ≤ p.size := Nat.size_le_size (by split <;> omega)
    have h₁ := add_size p p
    have h₂ := add_size (p + p) (if b then a else 0)
    dsimp only [p, a] at ha h₁ h₂
    omega

private theorem mul_run (a b : ℕ) (ha : 0 < a) :
    (encodeNat a).reverse.tail.foldl mulDigit (delimit (encodeNat b) ++ encodeNat b) =
      delimit (encodeNat b) ++ encodeNat (a * b) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases h : a = 1
    · subst a
      rw [one_mul]
      rfl
    have hp : 0 < a / 2 := by omega
    have hn : (encodeNat (a / 2)).reverse ≠ [] := by
      rw [encodeNat_eq_cons hp.ne']
      simp
    rw [encodeNat_eq_cons ha.ne', List.reverse_cons, List.tail_append_of_ne_nil hn,
      List.foldl_append, ih _ (by omega) hp, List.foldl_cons, List.foldl_nil]
    have hle : b ≤ a / 2 * b := Nat.le_mul_of_pos_left _ hp
    have hev : a / 2 * b + a / 2 * b + (if a % 2 = 1 then b else 0) = a * b := by
      rw [← add_mul]
      split
      · rw [← Nat.succ_mul, show (a / 2 + a / 2).succ = a by omega]
      · rw [add_zero, show a / 2 + a / 2 = a by omega]
    simp [mulDigit, decode_encodeNat, not_lt.mpr hle, hev]

private theorem polyNatMul {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => encodeNat (decodeNat (x s) * decodeNat (y s)) := by
  have norm := NormalizeMachine.isPolyTime_normalizeNat
  have hrev : IsPolyTime fun s => (normalizeNat (x s)).reverse := by
    have hf := polyBitFold (fun z b => b :: z)
      (fun hz hb => polyAppend (hb.comp isPolyTime_singleton) hz)
      (by intros; simp) (hx.comp norm) (polyConst [])
    convert hf using 2 with s
    exact List.foldl_cons_nil.symm
  have hd : ∀ {s : Bits → Bits} {b : Bits → Bool}, IsPolyTime s → IsPolyTime b →
      IsPolyTime fun t => mulDigit (s t) (b t) := by
    intro s b hs hb
    have ha := hs.comp polyFirstFrame
    have hp := hs.comp polyAfterFrame
    have hsum := polyNatAdd (polyNatAdd hp hp) (polyIte hb ha (polyConst []))
    have ht := polyPack ha (polyIte (polyNatLt hp ha) hp hsum)
    convert ht using 2 with t
    simp only [mulDigit, Function.comp_apply, decode_encodeNat]
    cases b t <;> rfl
  have hy' := hy.comp norm
  have hprod := polyBitFold mulDigit hd mulDigit_length (hrev.comp polyTail) (polyPack hy' hy')
  have hr := polyIte (hrev.comp polyIsEmpty) (polyConst []) (hprod.comp polyAfterFrame)
  convert hr using 2 with s
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode]
  by_cases h : decodeNat (x s) = 0
  · simp [h, encodeNat_zero]
  · rw [mul_run _ _ (by omega), afterFrame_delimit]
    have hn : encodeNat (decodeNat (x s)) ≠ [] := by rw [encodeNat_eq_cons h]; simp
    simp [hn]

/-! ### Sum a contribution from each job and its start time -/

-- Keep a parameter (the time for a capacity check), two unread lists and the binary sum.
private def tallyState (c x y z : Bits) : Bits :=
  delimit c ++ (delimit x ++ (delimit y ++ z))

private def tallyStep (f : Bits → Bits → Bits → ℕ) (s : Bits) : Bits :=
  let c := firstFrame s
  let x := firstFrame (afterFrame s)
  let y := firstFrame (afterFrame (afterFrame s))
  let z := afterFrame (afterFrame (afterFrame s))
  if x.isEmpty then s else
    tallyState c (afterFrame x) (afterFrame y)
      (encodeNat (decodeNat z + f c (firstFrame x) (firstFrame y)))

private def tally (f : Bits → Bits → Bits → ℕ) (c x y : Bits) : Bits :=
  let s := tallyState c x y []
  afterFrame (afterFrame (afterFrame ((tallyStep f)^[(bitEncode s).length + 1] s)))

-- The removed frames pay for the growth of the sum, even on malformed inputs.
private theorem polyTally (f : Bits → Bits → Bits → ℕ)
    (hf : ∀ {c x y : Bits → Bits}, IsPolyTime c → IsPolyTime x → IsPolyTime y →
      IsPolyTime fun s => encodeNat (f (c s) (x s) (y s)))
    (hl : ∀ c x y, (f c x y).size ≤ x.length + y.length + 4)
    {c x y : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => tally f (c s) (x s) (y s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX := hA.comp hF
  have hY := (hA.comp hA).comp hF
  have hZ := (hA.comp hA).comp hA
  have hp : IsPolyTime (tallyStep f) := by
    have ht := polyNatAdd hZ (hf hF (hX.comp hF) (hY.comp hF))
    simp only [decode_encodeNat] at ht
    exact polyIte (hX.comp polyIsEmpty) (isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst)
      (polyPack hF (polyPack (hX.comp hA) (polyPack (hY.comp hA) ht)))
  have hi := hp.iterate 24 fun s => by
    have := length_frames s
    have := length_frames (afterFrame s)
    have := length_frames (afterFrame (afterFrame s))
    have := length_frames (firstFrame (afterFrame s))
    have := length_frames (firstFrame (afterFrame (afterFrame s)))
    have hz := length_normalizeNat_le (afterFrame (afterFrame (afterFrame s)))
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at hz
    have hl' := hl (firstFrame s) (firstFrame (firstFrame (afterFrame s)))
      (firstFrame (firstFrame (afterFrame (afterFrame s))))
    simp only [length_bitEncode_bits, tallyStep]
    split
    · omega
    simp only [tallyState, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    have hsum := add_size (decodeNat (afterFrame (afterFrame (afterFrame s))))
      (f (firstFrame s) (firstFrame (firstFrame (afterFrame s)))
        (firstFrame (firstFrame (afterFrame (afterFrame s)))))
    omega
  exact ((polyPack hc (polyPack hx (polyPack hy (polyConst [])))).comp hi).comp hZ

open SchedulingToMinimizeWeightedCompletionTime
  (SchedulingToMinimizeWeightedCompletionTimeInstance Task taskLength weight running
    weightedCompletionTime)

private theorem tally_decode (f : Bits → Bits → Bits → ℕ) (c : Bits) (g : ℕ × ℕ → ℕ → ℕ)
    (hf : ∀ p q j t, bitDecode p = some j → bitDecode q = some t → f c p q = g j t)
    {n : ℕ} {x y : Bits} (jobs : Fin n → ℕ × ℕ) (σ : Fin n → ℕ)
    (hx : bitDecode x = some (List.ofFn jobs)) (hy : bitDecode y = some (List.ofFn σ)) :
    tally f c x y = encodeNat (∑ i, g (jobs i) (σ i)) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = _ at hx
  change (undelimitBlocks y).bind (List.mapM bitDecode) = _ at hy
  obtain ⟨xs, hxs, hj⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨ys, hys, ht⟩ := Option.bind_eq_some_iff.mp hy
  have run {k : ℕ} (J : Fin k → ℕ × ℕ) (T : Fin k → ℕ) (ps qs : List Bits)
      (hp : List.Forall₂ (fun p j => bitDecode p = some j) ps (List.ofFn J))
      (hq : List.Forall₂ (fun q t => bitDecode q = some t) qs (List.ofFn T))
      (z r : ℕ) (hr : k ≤ r) :
      afterFrame (afterFrame (afterFrame ((tallyStep f)^[r]
        (tallyState c (ps.map delimit).flatten (qs.map delimit).flatten (encodeNat z))))) =
        encodeNat (z + ∑ i, g (J i) (T i)) := by
    induction k generalizing ps qs z r with
    | zero =>
      simp only [List.ofFn_zero, List.forall₂_nil_right_iff] at hp hq
      subst ps qs
      have he : tallyStep f (tallyState c [] [] (encodeNat z)) =
          tallyState c [] [] (encodeNat z) := by simp [tallyStep, tallyState]
      simp only [List.map_nil, List.flatten_nil, Function.iterate_fixed he]
      simp [tallyState]
    | succ k ih =>
      rw [List.ofFn_succ, List.forall₂_cons_right_iff] at hp hq
      obtain ⟨p, ps, hp, hp', rfl⟩ := hp
      obtain ⟨q, qs, hq, hq', rfl⟩ := hq
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
      have hn : (delimit p ++ (ps.map delimit).flatten).isEmpty = false := by
        cases p <;> rfl
      rw [Function.iterate_succ_apply, Fin.sum_univ_succ]
      simp only [List.map_cons, List.flatten_cons, tallyStep, tallyState, firstFrame_delimit,
        afterFrame_delimit, hn, Bool.false_eq_true, ↓reduceIte, decode_encodeNat, hf _ _ _ _ hp hq]
      rw [← add_assoc]
      exact ih _ _ ps qs hp' hq' _ r (by omega)
  have lb : n ≤ x.length := by
    rw [← List.length_ofFn (f := jobs)]
    exact decoded_list_length_le hx
  have hrun := run jobs σ xs ys (List.mapM_eq_some_iff_forall₂.mp hj)
    (List.mapM_eq_some_iff_forall₂.mp ht) 0 ((bitEncode (tallyState c x y [])).length + 1)
    (by simp only [length_bitEncode_bits, tallyState, List.length_append, length_delimit]; omega)
  rw [← blocks_decode_sound hxs, ← blocks_decode_sound hys, zero_add] at hrun
  exact hrun

/-! ### The polynomial-time verifier -/

private def charge (p t : Bits) : ℕ :=
  (decodeNat t + decodeNat (firstFrame p)) * decodeNat (afterFrame p)

private def active (u p t : Bits) : ℕ :=
  if !decide (decodeNat u < decodeNat t) &&
      decide (decodeNat u < decodeNat t + decodeNat (firstFrame p)) then 1 else 0

private def capacity (m : ℕ) (ctx u : Bits) : Bool :=
  !decide (m < decodeNat (tally active u (firstFrame ctx) (afterFrame ctx)))

private def positiveJob (p : Bits) : Bool :=
  decide (0 < decodeNat (firstFrame p)) && decide (0 < decodeNat (afterFrame p))

private def check (m : ℕ) (x w : Bits) : Bool :=
  let jobs := firstFrame (afterFrame x)
  let bound := afterFrame (afterFrame x)
  decide (decodeNat (firstFrame x) = m) && decide (0 < decodeNat bound) &&
    allF (fun _ => positiveJob) [] jobs &&
    !decide (decodeNat bound < decodeNat (tally (fun _ => charge) [] jobs w)) &&
    allF (capacity m) (delimit jobs ++ w) w

private def verify (m : ℕ) (q : Bits × Bits) : Bool :=
  (bitDecode (α := SchedulingToMinimizeWeightedCompletionTimeInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome &&
    all2 (fun _ _ _ => true) [] (firstFrame (afterFrame q.1)) q.2 && check m q.1 q.2

private theorem polyCharges {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => tally (fun _ => charge) [] (x s) (y s) := by
  refine polyTally _ ?_ ?_ (polyConst []) hx hy
  · intro c p t _ hp ht
    have h := polyNatMul (polyNatAdd ht (hp.comp polyFirstFrame)) (hp.comp polyAfterFrame)
    simpa only [charge, Function.comp_apply, decode_encodeNat] using h
  · intro c p t
    have hp := length_normalizeNat_le (firstFrame p)
    have hq := length_normalizeNat_le (afterFrame p)
    have ht := length_normalizeNat_le t
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at hp hq ht
    have := length_frames p
    have := add_size (decodeNat t) (decodeNat (firstFrame p))
    unfold charge
    apply Nat.size_le.mpr
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)) ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem polyCapacity (m : ℕ) :
    IsPolyTime fun s => capacity m (firstFrame s) (afterFrame s) := by
  have hcount : IsPolyTime fun s => tally active (afterFrame s)
      (firstFrame (firstFrame s)) (afterFrame (firstFrame s)) := by
    refine polyTally _ ?_ ?_ polyAfterFrame (polyFirstFrame.comp polyFirstFrame)
      (polyFirstFrame.comp polyAfterFrame)
    · intro u p t hu hp ht
      have hlt := polyNatLt hu (polyNatAdd ht (hp.comp polyFirstFrame))
      simp only [decode_encodeNat] at hlt
      have h := combine Bool.and (polyNotB (polyNatLt hu ht)) hlt
      simpa only [active, apply_ite encodeNat, Function.comp_apply] using
        polyIte h (polyConst (encodeNat 1)) (polyConst (encodeNat 0))
    · intro u p t
      unfold active
      split <;> simp
  simpa only [capacity, decode_encodeNat] using
    polyNotB (polyNatLt (polyConst (encodeNat m)) hcount)

private theorem polyVerify (m : ℕ) : IsPolyTime (verify m) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hinst : PolyDecodable SchedulingToMinimizeWeightedCompletionTimeInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hdec := combine Bool.and (hinst _ hx) (polyDecodable_list polyDecodable_nat _ hw)
  have hj := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hm := polyNatEq (hx.comp polyFirstFrame) (polyConst (encodeNat m))
  simp only [decode_encodeNat] at hm
  have hpos : IsPolyTime fun s => positiveJob (afterFrame s) :=
    combine Bool.and (polyNatLt (polyConst []) (polyAfterFrame.comp polyFirstFrame))
      (polyNatLt (polyConst []) (polyAfterFrame.comp polyAfterFrame))
  have hv := combine Bool.and (combine Bool.and hm (polyNatLt (polyConst []) hk))
    (polyAllF (P := fun _ => positiveJob) hpos (polyConst []) hj)
  have hcost := polyNotB (polyNatLt hk (polyCharges hj hw))
  have hcap := polyAllF (polyCapacity m) (polyPack hj hw) hw
  have hlen := polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst []) hj hw
  have h := combine Bool.and (combine Bool.and hdec hlen)
    (combine Bool.and (combine Bool.and hv hcost) hcap)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### Correctness on all bit strings -/

variable {i : SchedulingToMinimizeWeightedCompletionTimeInstance} {m : ℕ} {x w : Bits}

private theorem capacity_at_starts (σ : Task i → ℕ) :
    (∀ u ∈ List.ofFn σ, (running i σ u).card ≤ m) ↔ ∀ u, (running i σ u).card ≤ m := by
  refine ⟨fun h u => ?_, fun h u _ => h u⟩
  by_cases hu : (running i σ u).Nonempty
  · obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image _ σ hu
    have ht' := (Finset.mem_filter.mp ht).2.1
    refine (Finset.card_le_card ?_).trans (h (σ t) (List.mem_ofFn.mpr ⟨t, rfl⟩))
    intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax s hs,
      ht'.trans_lt (Finset.mem_filter.mp hs).2.2⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hu]

private theorem check_iff (hm : 0 < m) (hx : bitDecode x = some i) (σ : Task i → ℕ)
    (hw : bitDecode w = some (List.ofFn σ)) :
    check m x w = true ↔ WellFormed m i ∧ (∀ u, (running i σ u).card ≤ i.1) ∧
      weightedCompletionTime i σ ≤ i.2.2 := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨hj, hk⟩ := decode_pair_fields hr
  have hn' : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have hk' : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  let jobs := firstFrame (afterFrame x)
  have hpos : allF (fun _ => positiveJob) [] jobs =
      i.2.1.all (fun j => decide (0 < j.1) && decide (0 < j.2)) := by
    refine allF_decode hj ?_
    intro p j hp
    obtain ⟨hl, hv⟩ := decode_pair_fields hp
    rw [positiveJob, show decodeNat (firstFrame p) = j.1 from Option.some.inj hl,
      show decodeNat (afterFrame p) = j.2 from Option.some.inj hv]
  have hj' : bitDecode jobs = some (List.ofFn i.2.1.get) := by rw [List.ofFn_get]; exact hj
  have hcost : tally (fun _ => charge) [] jobs w = encodeNat (weightedCompletionTime i σ) := by
    refine tally_decode _ _ (fun j t => (t + j.1) * j.2) ?_ i.2.1.get σ hj' hw
    intro p q j t hp hq
    obtain ⟨hl, hv⟩ := decode_pair_fields hp
    rw [charge, show decodeNat q = t from Option.some.inj hq,
      show decodeNat (firstFrame p) = j.1 from Option.some.inj hl,
      show decodeNat (afterFrame p) = j.2 from Option.some.inj hv]
  have hcap : allF (capacity m) (delimit jobs ++ w) w =
      (List.ofFn σ).all (fun u => decide ((running i σ u).card ≤ m)) := by
    refine allF_decode hw ?_
    intro r u hr
    have hcnt : tally active r jobs w = encodeNat (running i σ u).card := by
      rw [running, Finset.card_filter]
      refine tally_decode _ _ (fun j t => if t ≤ u ∧ u < t + j.1 then 1 else 0) ?_
        i.2.1.get σ hj' hw
      intro p q j t hp hq
      obtain ⟨hl, -⟩ := decode_pair_fields hp
      simp [active, show decodeNat r = u from Option.some.inj hr,
        show decodeNat q = t from Option.some.inj hq,
        show decodeNat (firstFrame p) = j.1 from Option.some.inj hl]
    rw [Bool.eq_iff_iff]
    simp [capacity, hcnt, decode_encodeNat]
  dsimp only [check]
  rw [hn', hk', hpos, hcost, hcap, decode_encodeNat]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, List.all_eq_true, capacity_at_starts, WellFormed,
    SchedulingToMinimizeWeightedCompletionTime.WellFormed]
  by_cases h : i.1 = m
  · subst m
    simp only [hm, true_and, and_true]
    tauto
  · simp [h]

private theorem verify_iff (hm : 0 < m) (hx : bitDecode x = some i) (w : Bits) :
    verify m (x, w) = true ↔ WellFormed m i ∧ ∃ σ : Task i → ℕ,
      bitDecode w = some (List.ofFn σ) ∧ (∀ u, (running i σ u).card ≤ i.1) ∧
        weightedCompletionTime i σ ≤ i.2.2 := by
  have hj := (decode_pair_fields (decode_pair_fields hx).2).1
  unfold verify
  cases hw : bitDecode (α := List ℕ) w with
  | none => simp
  | some ts =>
    have hlen := all2_decode (P := fun _ _ _ => true) (Q := fun _ _ => true) (c := [])
      hj hw (by intros; rfl)
    simp only [hx, Option.isSome_some, hlen, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, forall_const, implies_true, and_true, Option.some.injEq]
    constructor
    · rintro ⟨he, h⟩
      obtain ⟨σ, hσ⟩ : ∃ σ : Task i → ℕ, ts = List.ofFn σ := by
        unfold SchedulingToMinimizeWeightedCompletionTime.Task
        rw [he]
        exact ⟨ts.get, (List.ofFn_get ts).symm⟩
      subst ts
      obtain ⟨hf, hs⟩ := (check_iff hm hx σ hw).mp h
      exact ⟨hf, σ, rfl, hs⟩
    · rintro ⟨hf, σ, rfl, hs⟩
      exact ⟨List.length_ofFn.symm, (check_iff hm hx σ hw).mpr ⟨hf, hs⟩⟩

-- Since each weight is positive, each start is at most the entire cost. The cost bound
-- itself is a binary field of the input, possibly with a noncanonical payload.
private theorem certificate_bound (hx : bitDecode x = some i)
    (hf : SchedulingToMinimizeWeightedCompletionTime.WellFormed i) (σ : Task i → ℕ)
    (hk : weightedCompletionTime i σ ≤ i.2.2) :
    (bitEncode (List.ofFn σ)).length ≤ x.length * (2 * (x.length + 1) + 1) := by
  have hsize : i.2.2.size ≤ x.length + 1 := by
    have h := (decode_pair_fields (decode_pair_fields hx).2).2
    have hb := length_normalizeNat_le (afterFrame (afterFrame x))
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
      show decodeNat (afterFrame (afterFrame x)) = i.2.2 from Option.some.inj h] at hb
    exact hb.trans (Nat.add_le_add_right
      ((length_afterFrame_le _).trans (length_afterFrame_le x)) 1)
  refine (list_nat_encode_length_le _ (x.length + 1) ?_).trans
    (Nat.mul_le_mul_right _ (by rw [List.length_ofFn]; exact decoded_middle_list_length_le hx))
  intro s hs
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hs
  have hw : 0 < weight i t := (hf.2.1 _ (List.get_mem _ _)).2
  refine (Nat.size_le_size ?_).trans hsize
  calc
    σ t ≤ σ t + taskLength i t := Nat.le_add_right _ _
    _ ≤ (σ t + taskLength i t) * weight i t := Nat.le_mul_of_pos_right _ hw
    _ ≤ weightedCompletionTime i σ := Finset.single_le_sum
      (f := fun j => (σ j + taskLength i j) * weight i j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)
    _ ≤ i.2.2 := hk

/-- **SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP for every fixed number `m ≥ 2`
of processors (`Pm||Σw_iC_i`).** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem parallelFixedMachinesWeightedCompletionTime_mem_NP (m : ℕ) (hm : 2 ≤ m) :
    parallelFixedMachinesWeightedCompletionTimeDec m ∈ Cslib.Complexity.NP := by
  have hm' : 0 < m := by omega
  refine ⟨Polynomial.X * (Polynomial.C 2 * (Polynomial.X + 1) + 1), verify m, polyVerify m, ?_⟩
  intro x
  unfold parallelFixedMachinesWeightedCompletionTimeDec
  cases hx : bitDecode (α := SchedulingToMinimizeWeightedCompletionTimeInstance) x with
  | none => simp [verify, hx]
  | some i =>
    simp only [decide_eq_true_eq, verify_iff hm' hx, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    constructor
    · rintro ⟨hf, σ, hr, hk⟩
      exact ⟨bitEncode (List.ofFn σ), certificate_bound hx hf.1 σ hk, hf, σ,
        bitDecode_bitEncode _, hr, hk⟩
    · rintro ⟨w, -, hf, σ, -, hr, hk⟩
      exact ⟨hf, σ, hr, hk⟩

end MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime
