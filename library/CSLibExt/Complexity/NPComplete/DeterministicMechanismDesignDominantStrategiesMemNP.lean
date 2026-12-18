/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategiesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# DETERMINISTIC MECHANISM DESIGN WITH DOMINANT STRATEGIES (two agents) belongs to NP

This module proves `deterministicMechanismDesignDominantStrategies_mem_NP`: the two-agent decision
problem `deterministicMechanismDesignDominantStrategiesDec` belongs to `Cslib.Complexity.NP`.

A certificate for an instance `(m, a₁, a₂, g, G)` contains:
* running partial-sum traces witnessing that each agent's prior probabilities sum to `1`;
* for each type `θ₁` of agent 1 and each type `θ₂` of agent 2, the chosen outcome `o(θ₁, θ₂) < m`,
  the objective entry `g(θ₁, θ₂, o(θ₁, θ₂))`, and the inner running partial sum of
  `∑ θ₂, p₂(θ₂) * g(θ₁, θ₂, o(θ₁, θ₂))`;
* for each type `θ₁` of agent 1, the row total `R(θ₁)` and the outer running partial sum of
  `∑ θ₁, p₁(θ₁) * R(θ₁)`, together with the final expected objective `E`.

All rational comparisons and step equations are reduced by clearing positive denominators to
natural-number additions, multiplications, and comparisons on canonical binary encodings. The
verifier reads the raw bit strings with `Cslib.Complexity.PolynomialEncoding.FrameLoop` and
bounded iterations of `MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`, handling noncanonical
binary natural-number payloads and rejecting undecodable inputs and certificates.

## References

* [V. Conitzer and T. Sandholm, *Complexity of Mechanism Design*
  (Definitions 1-3 and 5, Theorem 1, pp. 3-4)][conitzer2002mechanism]
-/

namespace MetaMathlibExt.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategies

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open Cslib.Complexity.Karp.EmitSS (bitsVal_nil bitsVal_cons bitsVal_eq_zero
  encodeNat_bitsVal_rev)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open QuadraticProgramming (RatCode ratVal)

/-! ### Polynomial-time binary arithmetic on raw bit strings -/

private def revStep (s : List Bool) : List Bool :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ ((firstFrame s).headD false :: afterFrame s)

private theorem length_revStep (s : List Bool) : (revStep s).length ≤ s.length := by
  unfold revStep
  split_ifs with h
  · exact le_rfl
  · have hf := length_frames s
    have hne : firstFrame s ≠ [] := fun he => by simp [he] at h
    have htl : (firstFrame s).tail.length + 1 = (firstFrame s).length := by
      cases hq : firstFrame s with
      | nil => exact absurd hq hne
      | cons _ _ => simp
    simp only [List.length_append, length_delimit, List.length_cons]
    omega

private theorem polyRevStep : IsPolyTime revStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hid : IsPolyTime (fun s : List Bool => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  exact polyIte (hF.comp polyIsEmpty) hid
    (polyPack (hF.comp polyTail) (polyAppend ((polyHead hF).comp isPolyTime_singleton) hA))

private theorem revStep_iterate : ∀ (k : ℕ) (a acc : List Bool), a.length ≤ k →
    revStep^[k] (delimit a ++ acc) = delimit [] ++ (a.reverse ++ acc)
  | 0, a, acc, h => by
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0)]
    simp
  | k + 1, [], acc, _ => by
    have hfix : revStep (delimit [] ++ acc) = delimit [] ++ acc := by
      simp [revStep]
    rw [Function.iterate_fixed hfix]
    simp
  | k + 1, b :: a, acc, h => by
    rw [Function.iterate_succ_apply]
    have hs : revStep (delimit (b :: a) ++ acc) = delimit a ++ (b :: acc) := by
      simp [revStep]
    rw [hs, revStep_iterate k a (b :: acc) (by simp at h; omega)]
    simp

private def revBits (x : List Bool) : List Bool :=
  afterFrame (revStep^[(bitEncode (delimit x)).length + 1] (delimit x))

private theorem revBits_eq (x : List Bool) : revBits x = x.reverse := by
  unfold revBits
  have h : delimit x = delimit x ++ [] := (List.append_nil _).symm
  rw [h, revStep_iterate]
  · simp
  · rw [length_bitEncode_bits, List.append_nil, length_delimit]
    omega

private theorem polyRevBits : IsPolyTime revBits := by
  have hiter := IsPolyTime.iterate polyRevStep 0 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_revStep t
    omega
  exact (polyDelimit.comp hiter).comp polyAfterFrame

private def dropFalseStep (seen b : Bool) : Bool × List Bool :=
  if seen || b then (true, [b]) else (false, [])

private theorem scan_dropFalse (l : List Bool) :
    scan dropFalseStep (fun _ => []) false l = l.dropWhile (!·) := by
  have keep : ∀ t : List Bool, scan dropFalseStep (fun _ => []) true t = t := by
    intro t
    induction t with
    | nil => rfl
    | cons b t ih => simp [scan, dropFalseStep, ih]
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · simp [scan, dropFalseStep, ih]
    · simp [scan, dropFalseStep, keep]

private def trimBits (x : List Bool) : List Bool :=
  revBits (scan dropFalseStep (fun _ => []) false (revBits x))

private theorem trimBits_eq (x : List Bool) : trimBits x = encodeNat (bitsVal x) := by
  rw [trimBits, revBits_eq, revBits_eq, scan_dropFalse, encodeNat_bitsVal_rev]

private theorem polyTrimBits : IsPolyTime trimBits :=
  (polyRevBits.comp (polyScan dropFalseStep (fun _ => []) false)).comp polyRevBits

private def addSt (a b : List Bool) (c : Bool) (acc : List Bool) : List Bool :=
  delimit a ++ (delimit b ++ (delimit [c] ++ acc))

private def addStep (s : List Bool) : List Bool :=
  let a := firstFrame s
  let r₁ := afterFrame s
  let b := firstFrame r₁
  let r₂ := afterFrame r₁
  let c := (firstFrame r₂).headD false
  let acc := afterFrame r₂
  if a.isEmpty && b.isEmpty && !c then s
  else
    let x := a.headD false
    let y := b.headD false
    addSt a.tail b.tail ((x && y) || (c && (x ^^ y))) (acc ++ [x ^^ y ^^ c])

private theorem length_addStep (s : List Bool) : (addStep s).length ≤ s.length + 6 := by
  dsimp only [addStep]
  split_ifs
  · omega
  · have h₁ := length_frames s
    have h₂ := length_frames (afterFrame s)
    have h₃ := length_frames (afterFrame (afterFrame s))
    simp only [addSt, List.length_append, length_delimit, List.length_tail, List.length_cons,
      List.length_nil]
    omega

private theorem polyAddStep : IsPolyTime addStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hid : IsPolyTime (fun s : List Bool => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hb := hA.comp hF
  have hr₂ := hA.comp hA
  have hc := polyHead (hr₂.comp hF)
  have hacc := hr₂.comp hA
  have hx := polyHead hF
  have hy := polyHead hb
  have hstop := combine Bool.and (combine Bool.and (hF.comp polyIsEmpty) (hb.comp polyIsEmpty))
    (polyNotB hc)
  have hxy := combine xor hx hy
  have hcarry := combine Bool.or (combine Bool.and hx hy) (combine Bool.and hc hxy)
  have hbit := combine xor hxy hc
  exact polyIte hstop hid
    (polyPack (hF.comp polyTail)
      (polyPack (hb.comp polyTail)
        (polyPack (hcarry.comp isPolyTime_singleton)
          (polyAppend hacc (hbit.comp isPolyTime_singleton)))))

private def rawAdd : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, [], y :: b => (y ^^ c) :: rawAdd (y && c) [] b
  | c, x :: a, [] => (x ^^ c) :: rawAdd (x && c) a []
  | c, x :: a, y :: b =>
    (x ^^ y ^^ c) :: rawAdd ((x && y) || (c && (x ^^ y))) a b

private theorem bitsVal_rawAdd : ∀ (c : Bool) (a b : List Bool),
    bitsVal (rawAdd c a b) = bitsVal a + bitsVal b + c.toNat
  | false, [], [] => by simp [rawAdd]
  | true, [], [] => by simp [rawAdd, bitsVal]
  | c, [], y :: b => by
    rw [rawAdd, bitsVal_cons, bitsVal_rawAdd]
    cases c <;> cases y <;> simp [bitsVal_cons, bitsVal_nil] <;> omega
  | c, x :: a, [] => by
    rw [rawAdd, bitsVal_cons, bitsVal_rawAdd]
    cases c <;> cases x <;> simp [bitsVal_cons, bitsVal_nil] <;> omega
  | c, x :: a, y :: b => by
    rw [rawAdd, bitsVal_cons, bitsVal_rawAdd]
    cases c <;> cases x <;> cases y <;> simp [bitsVal_cons] <;> omega

private theorem length_rawAdd_bounds : ∀ (c : Bool) (a b : List Bool),
    max a.length b.length ≤ (rawAdd c a b).length ∧
      (rawAdd c a b).length ≤ max a.length b.length + 1
  | false, [], [] => by simp [rawAdd]
  | true, [], [] => by simp [rawAdd]
  | c, [], y :: b => by
    have ih := length_rawAdd_bounds (y && c) [] b
    simp [rawAdd] at ih ⊢; omega
  | c, x :: a, [] => by
    have ih := length_rawAdd_bounds (x && c) a []
    simp [rawAdd] at ih ⊢; omega
  | c, x :: a, y :: b => by
    have ih := length_rawAdd_bounds ((x && y) || (c && (x ^^ y))) a b
    simp [rawAdd] at ih ⊢; omega

private theorem addStep_iterate : ∀ (k : ℕ) (a b acc : List Bool) (c : Bool),
    a.length + 1 ≤ k → b.length + 1 ≤ k →
      addStep^[k] (addSt a b c acc) = addSt [] [] false (acc ++ rawAdd c a b)
  | 0, _, _, _, _, ha, _ => by omega
  | k + 1, [], [], acc, false, _, _ => by
    have hfix : addStep (addSt [] [] false acc) = addSt [] [] false acc := by
      simp [addStep, addSt]
    rw [Function.iterate_fixed hfix]
    simp [rawAdd]
  | k + 1, [], [], acc, true, _, _ => by
    rw [Function.iterate_succ_apply]
    have hs : addStep (addSt [] [] true acc) = addSt [] [] false (acc ++ [true]) := by
      simp [addStep, addSt]
    have hfix : addStep (addSt [] [] false (acc ++ [true])) =
        addSt [] [] false (acc ++ [true]) := by
      simp [addStep, addSt]
    rw [hs, Function.iterate_fixed hfix]
    simp [rawAdd]
  | k + 1, [], y :: b, acc, c, _, hb => by
    rw [Function.iterate_succ_apply]
    have hs : addStep (addSt [] (y :: b) c acc) =
        addSt [] b (y && c) (acc ++ [y ^^ c]) := by
      cases y <;> cases c <;> simp [addStep, addSt]
    rw [hs, addStep_iterate k [] b (acc ++ [y ^^ c]) (y && c)
      (by simp at hb ⊢; omega) (by simp at hb ⊢; omega)]
    simp [rawAdd]
  | k + 1, x :: a, [], acc, c, ha, _ => by
    rw [Function.iterate_succ_apply]
    have hs : addStep (addSt (x :: a) [] c acc) =
        addSt a [] (x && c) (acc ++ [x ^^ c]) := by
      cases x <;> cases c <;> simp [addStep, addSt]
    rw [hs, addStep_iterate k a [] (acc ++ [x ^^ c]) (x && c)
      (by simp at ha ⊢; omega) (by simp at ha ⊢; omega)]
    simp [rawAdd]
  | k + 1, x :: a, y :: b, acc, c, ha, hb => by
    rw [Function.iterate_succ_apply]
    have hs : addStep (addSt (x :: a) (y :: b) c acc) =
        addSt a b ((x && y) || (c && (x ^^ y))) (acc ++ [x ^^ y ^^ c]) := by
      simp [addStep, addSt]
    rw [hs, addStep_iterate k a b (acc ++ [x ^^ y ^^ c]) ((x && y) || (c && (x ^^ y)))
      (by simp at ha ⊢; omega) (by simp at hb ⊢; omega)]
    simp [rawAdd]

private def addBitsRaw (a b : List Bool) : List Bool :=
  let t := addSt a b false []
  afterFrame (afterFrame (afterFrame (addStep^[(bitEncode t).length + 1] t)))

private theorem addBitsRaw_eq (a b : List Bool) : addBitsRaw a b = rawAdd false a b := by
  dsimp only [addBitsRaw]
  rw [addStep_iterate]
  · simp [addSt]
  · rw [length_bitEncode_bits]
    simp only [addSt, List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega
  · rw [length_bitEncode_bits]
    simp only [addSt, List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega

private theorem polyAddBitsRaw :
    IsPolyTime fun s => addBitsRaw (firstFrame s) (afterFrame s) := by
  have hinit : IsPolyTime fun s => addSt (firstFrame s) (afterFrame s) false [] :=
    polyPack polyFirstFrame
      (polyPack polyAfterFrame (polyPack (polyConst [false]) (polyConst [])))
  have hiter := IsPolyTime.iterate polyAddStep 18 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_addStep t
    omega
  exact (hinit.comp hiter).comp (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame))

private def addN (a b : List Bool) : List Bool :=
  trimBits (addBitsRaw (normalizeNat a) (normalizeNat b))

private theorem addN_eq (a b : List Bool) :
    addN a b = encodeNat (decodeNat a + decodeNat b) := by
  rw [addN, addBitsRaw_eq, trimBits_eq, bitsVal_rawAdd, normalizeNat_eq_encode_decode,
    normalizeNat_eq_encode_decode, bitsVal_encodeNat, bitsVal_encodeNat]
  simp

private theorem decodeNat_addN (a b : List Bool) :
    decodeNat (addN a b) = decodeNat a + decodeNat b := by
  rw [addN_eq, decode_encodeNat]

private theorem polyAddN {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => addN (f s) (g s) := by
  have h := ((polyPack (hf.comp isPolyTime_normalizeNat)
    (hg.comp isPolyTime_normalizeNat)).comp polyAddBitsRaw).comp polyTrimBits
  simpa [Function.comp_def, addN] using h

private def mulSt (a b acc : List Bool) : List Bool :=
  delimit a ++ (delimit b ++ acc)

private def mulStepRaw (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame s)
  mulSt a.tail (false :: b) (if a.headD false then addBitsRaw acc b else acc)

private def mulStep (s : List Bool) : List Bool :=
  if !(firstFrame s).isEmpty && decide ((mulStepRaw s).length ≤ (s ++ [false]).length) then
    mulStepRaw s
  else s

private theorem length_mulStep (s : List Bool) : (mulStep s).length ≤ s.length + 1 := by
  unfold mulStep
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.length_cons,
      List.length_nil] at h
    exact h.2
  · omega

private theorem polyMulStep : IsPolyTime mulStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hid : IsPolyTime (fun s : List Bool => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hb := hA.comp hF
  have hacc := hA.comp hA
  have hsum : IsPolyTime fun s =>
      addBitsRaw (afterFrame (afterFrame s)) (firstFrame (afterFrame s)) := by
    have := (polyPack hacc hb).comp polyAddBitsRaw
    simpa [Function.comp_def] using this
  have hraw : IsPolyTime mulStepRaw :=
    polyPack (hF.comp polyTail)
      (polyPack (polyAppend (polyConst [false]) hb)
        (polyIte (polyHead hF) hsum hacc))
  have hok : IsPolyTime fun s =>
      !(firstFrame s).isEmpty && decide ((mulStepRaw s).length ≤ (s ++ [false]).length) :=
    combine Bool.and (polyNotB (hF.comp polyIsEmpty))
      ((polyPair (polyAppend hid (polyConst [false])) hraw).comp polyLengthLe)
  exact polyIte hok hraw hid

private theorem mulStep_iterate : ∀ (k : ℕ) (a b acc : List Bool),
    a.length ≤ k → a.length + b.length ≤ acc.length →
      ∃ b' acc', mulStep^[k] (mulSt a b acc) = mulSt [] b' acc' ∧
        bitsVal acc' = bitsVal acc + bitsVal a * bitsVal b
  | 0, a, b, acc, ha, _ => by
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0)]
    exact ⟨b, acc, rfl, by simp [bitsVal_nil]⟩
  | k + 1, [], b, acc, _, _ => by
    have hfix : mulStep (mulSt [] b acc) = mulSt [] b acc := by
      simp [mulStep, mulSt]
    rw [Function.iterate_fixed hfix]
    exact ⟨b, acc, rfl, by simp [bitsVal_nil]⟩
  | k + 1, x :: a, b, acc, ha, hlen => by
    rw [Function.iterate_succ_apply]
    let acc₁ := if x then addBitsRaw acc b else acc
    have hraw : mulStepRaw (mulSt (x :: a) b acc) = mulSt a (false :: b) acc₁ := by
      simp [mulStepRaw, mulSt, acc₁]
    have hbl : b.length ≤ acc.length := by simp at hlen; omega
    have hacc₁_le : acc₁.length ≤ acc.length + 1 := by
      cases x
      · simp [acc₁]
      · simp only [acc₁, ite_true, addBitsRaw_eq]
        have := (length_rawAdd_bounds false acc b).2
        omega
    have hacc₁_ge : acc.length ≤ acc₁.length := by
      cases x
      · simp [acc₁]
      · simp only [acc₁, ite_true, addBitsRaw_eq]
        have := (length_rawAdd_bounds false acc b).1
        omega
    have hstep : mulStep (mulSt (x :: a) b acc) = mulSt a (false :: b) acc₁ := by
      have hl : (mulStepRaw (mulSt (x :: a) b acc)).length ≤
          (mulSt (x :: a) b acc ++ [false]).length := by
        rw [hraw]
        simp only [mulSt, List.length_append, length_delimit, List.length_cons, List.length_nil]
        omega
      have hne : (firstFrame (mulSt (x :: a) b acc)).isEmpty = false := by
        simp [mulSt]
      unfold mulStep
      rw [hne, Bool.not_false, Bool.true_and, decide_eq_true hl]
      simpa using hraw
    rw [hstep]
    obtain ⟨b', acc', hrun, hval⟩ := mulStep_iterate k a (false :: b) acc₁
      (by simp at ha; omega) (by simp at hlen ⊢; omega)
    refine ⟨b', acc', hrun, ?_⟩
    rw [hval, bitsVal_cons false b, bitsVal_cons x a]
    cases x
    · simp only [acc₁, Bool.false_eq_true, ite_false, Bool.toNat_false, zero_add]
      ring
    · simp only [acc₁, ite_true, addBitsRaw_eq, bitsVal_rawAdd, Bool.toNat_false, add_zero,
        Bool.toNat_true]
      ring

private def zeros : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) ()

private theorem zeros_eq (l : List Bool) : zeros l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons _ l ih =>
    change false :: zeros l = List.replicate (l.length + 1) false
    rw [ih, List.replicate_succ]

private def mulBitsRaw (a b : List Bool) : List Bool :=
  let t := mulSt a b (zeros a ++ zeros b)
  afterFrame (afterFrame (mulStep^[(bitEncode t).length + 1] t))

private theorem bitsVal_mulBitsRaw (a b : List Bool) :
    bitsVal (mulBitsRaw a b) = bitsVal a * bitsVal b := by
  dsimp only [mulBitsRaw]
  obtain ⟨b', acc', hrun, hval⟩ := mulStep_iterate
    ((bitEncode (mulSt a b (zeros a ++ zeros b))).length + 1) a b (zeros a ++ zeros b)
    (by
      rw [length_bitEncode_bits]
      simp only [mulSt, List.length_append, length_delimit]
      omega)
    (by simp [zeros_eq])
  rw [hrun]
  simp only [mulSt, afterFrame_delimit, hval]
  have hz : bitsVal (zeros a ++ zeros b) = 0 := by
    apply bitsVal_eq_zero
    intro c hc
    simp only [zeros_eq, List.mem_append, List.mem_replicate] at hc
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  rw [hz, zero_add]

private theorem polyMulBitsRaw :
    IsPolyTime fun s => mulBitsRaw (firstFrame s) (afterFrame s) := by
  have hz : IsPolyTime zeros := polyScan _ _ _
  have hinit : IsPolyTime fun s =>
      mulSt (firstFrame s) (afterFrame s) (zeros (firstFrame s) ++ zeros (afterFrame s)) :=
    polyPack polyFirstFrame
      (polyPack polyAfterFrame
        (polyAppend (polyFirstFrame.comp hz) (polyAfterFrame.comp hz)))
  have hiter := IsPolyTime.iterate polyMulStep 3 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_mulStep t
    omega
  exact (hinit.comp hiter).comp (polyAfterFrame.comp polyAfterFrame)

private def mulN (a b : List Bool) : List Bool :=
  trimBits (mulBitsRaw (normalizeNat a) (normalizeNat b))

private theorem mulN_eq (a b : List Bool) :
    mulN a b = encodeNat (decodeNat a * decodeNat b) := by
  rw [mulN, trimBits_eq, bitsVal_mulBitsRaw, normalizeNat_eq_encode_decode,
    normalizeNat_eq_encode_decode, bitsVal_encodeNat, bitsVal_encodeNat]

private theorem decodeNat_mulN (a b : List Bool) :
    decodeNat (mulN a b) = decodeNat a * decodeNat b := by
  rw [mulN_eq, decode_encodeNat]

private theorem polyMulN {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => mulN (f s) (g s) := by
  have h := ((polyPack (hf.comp isPolyTime_normalizeNat)
    (hg.comp isPolyTime_normalizeNat)).comp polyMulBitsRaw).comp polyTrimBits
  simpa [Function.comp_def, mulN] using h

/-! ### Rational and probability predicates -/

private def ratPosDen (r : RatCode) : Bool := decide (0 < r.2)

private def probPosDen (q : ℕ × ℕ) : Bool := decide (0 < q.2)

private def ratLe (r₁ r₂ : RatCode) : Bool :=
  !decide (r₂.1.1 * r₁.2 + r₁.1.2 * r₂.2 < r₁.1.1 * r₂.2 + r₂.1.2 * r₁.2)

private def ratEq (r₁ r₂ : RatCode) : Bool :=
  decide (r₁.1.1 * r₂.2 + r₂.1.2 * r₁.2 = r₂.1.1 * r₁.2 + r₁.1.2 * r₂.2)

private def probEq (q₁ q₂ : ℕ × ℕ) : Bool :=
  decide (q₁.1 * q₂.2 = q₂.1 * q₁.2)

private def probAddOk (u q v : ℕ × ℕ) : Bool :=
  decide (v.1 * (u.2 * q.2) = u.1 * (v.2 * q.2) + q.1 * (v.2 * u.2))

private def ratAddProbMulOk (u : RatCode) (q : ℕ × ℕ) (r v : RatCode) : Bool :=
  let A := u.2 * (q.2 * r.2)
  let B := v.2 * (q.2 * r.2)
  let C := q.1 * (v.2 * u.2)
  decide (v.1.1 * A + u.1.2 * B + r.1.2 * C = v.1.2 * A + u.1.1 * B + r.1.1 * C)

private theorem ratLe_iff {r₁ r₂ : RatCode} (h₁ : 0 < r₁.2) (h₂ : 0 < r₂.2) :
    ratLe r₁ r₂ = true ↔ ratVal r₁ ≤ ratVal r₂ := by
  have h1 : (0 : ℚ) < r₁.2 := Nat.cast_pos.mpr h₁
  have h2 : (0 : ℚ) < r₂.2 := Nat.cast_pos.mpr h₂
  simp only [ratLe, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, ratVal]
  rw [div_le_div_iff₀ h1 h2]
  constructor <;> intro h
  · have hq : ((r₁.1.1 * r₂.2 + r₂.1.2 * r₁.2 : ℕ) : ℚ) ≤
        ((r₂.1.1 * r₁.2 + r₁.1.2 * r₂.2 : ℕ) : ℚ) := Nat.cast_le.mpr h
    push_cast at hq
    linarith
  · exact (Nat.cast_le (α := ℚ)).mp (by push_cast; linarith)

private theorem ratEq_iff {r₁ r₂ : RatCode} (h₁ : 0 < r₁.2) (h₂ : 0 < r₂.2) :
    ratEq r₁ r₂ = true ↔ ratVal r₁ = ratVal r₂ := by
  have h1 : (r₁.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (r₂.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [ratEq, decide_eq_true_eq, ratVal]
  rw [div_eq_div_iff h1 h2]
  constructor <;> intro h
  · have hq : ((r₁.1.1 * r₂.2 + r₂.1.2 * r₁.2 : ℕ) : ℚ) =
        ((r₂.1.1 * r₁.2 + r₁.1.2 * r₂.2 : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hq
    linarith
  · exact (Nat.cast_inj (R := ℚ)).mp (by push_cast; linarith)

private theorem probEq_iff {q₁ q₂ : ℕ × ℕ} (h₁ : 0 < q₁.2) (h₂ : 0 < q₂.2) :
    probEq q₁ q₂ = true ↔ probVal q₁ = probVal q₂ := by
  have h1 : (q₁.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (q₂.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [probEq, decide_eq_true_eq, probVal]
  rw [div_eq_div_iff h1 h2]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

private theorem probAddOk_iff {u q v : ℕ × ℕ} (hu : 0 < u.2) (hq : 0 < q.2) (hv : 0 < v.2) :
    probAddOk u q v = true ↔ probVal v = probVal u + probVal q := by
  have hu' : (u.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq' : (q.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv' : (v.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [probAddOk, decide_eq_true_eq, probVal]
  constructor <;> intro h
  · have hq1 : ((v.1 * (u.2 * q.2) : ℕ) : ℚ) =
        ((u.1 * (v.2 * q.2) + q.1 * (v.2 * u.2) : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hq1
    field_simp
    linarith
  · apply (Nat.cast_inj (R := ℚ)).mp
    push_cast
    have hmul : ((v.1 : ℚ) / v.2) * (v.2 * u.2 * q.2) =
        ((u.1 : ℚ) / u.2 + (q.1 : ℚ) / q.2) * (v.2 * u.2 * q.2) := congrArg (· * _) h
    field_simp at hmul
    linarith

private theorem ratAddProbMulOk_iff {u : RatCode} {q : ℕ × ℕ} {r v : RatCode}
    (hu : 0 < u.2) (hq : 0 < q.2) (hr : 0 < r.2) (hv : 0 < v.2) :
    ratAddProbMulOk u q r v = true ↔ ratVal v = ratVal u + probVal q * ratVal r := by
  have hu' : (u.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq' : (q.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr' : (r.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv' : (v.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [ratAddProbMulOk, decide_eq_true_eq, ratVal, probVal]
  constructor <;> intro h
  · have hq1 : ((v.1.1 * (u.2 * (q.2 * r.2)) + u.1.2 * (v.2 * (q.2 * r.2)) +
        r.1.2 * (q.1 * (v.2 * u.2)) : ℕ) : ℚ) =
      ((v.1.2 * (u.2 * (q.2 * r.2)) + u.1.1 * (v.2 * (q.2 * r.2)) +
        r.1.1 * (q.1 * (v.2 * u.2)) : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hq1
    field_simp
    linarith
  · apply (Nat.cast_inj (R := ℚ)).mp
    push_cast
    have hmul : (((v.1.1 : ℚ) - v.1.2) / v.2) * (v.2 * u.2 * q.2 * r.2) =
        (((u.1.1 : ℚ) - u.1.2) / u.2 + (q.1 : ℚ) / q.2 * (((r.1.1 : ℚ) - r.1.2) / r.2)) *
          (v.2 * u.2 * q.2 * r.2) := congrArg (· * _) h
    field_simp at hmul
    linarith

private def rP (r : List Bool) : List Bool := firstFrame (firstFrame r)
private def rN (r : List Bool) : List Bool := afterFrame (firstFrame r)
private def rD (r : List Bool) : List Bool := afterFrame r

private def ratLeRaw (r₁ r₂ : List Bool) : Bool :=
  !decide (decodeNat (addN (mulN (rP r₂) (rD r₁)) (mulN (rN r₁) (rD r₂))) <
    decodeNat (addN (mulN (rP r₁) (rD r₂)) (mulN (rN r₂) (rD r₁))))

private def ratEqRaw (r₁ r₂ : List Bool) : Bool :=
  decide (decodeNat (addN (mulN (rP r₁) (rD r₂)) (mulN (rN r₂) (rD r₁))) =
    decodeNat (addN (mulN (rP r₂) (rD r₁)) (mulN (rN r₁) (rD r₂))))

private def probEqRaw (q₁ q₂ : List Bool) : Bool :=
  decide (decodeNat (mulN (firstFrame q₁) (afterFrame q₂)) =
    decodeNat (mulN (firstFrame q₂) (afterFrame q₁)))

private def probAddOkRaw (u q v : List Bool) : Bool :=
  decide (decodeNat (mulN (firstFrame v) (mulN (afterFrame u) (afterFrame q))) =
    decodeNat (addN (mulN (firstFrame u) (mulN (afterFrame v) (afterFrame q)))
      (mulN (firstFrame q) (mulN (afterFrame v) (afterFrame u)))))

private def ratAddProbMulOkRaw (u q r v : List Bool) : Bool :=
  let A := mulN (rD u) (mulN (afterFrame q) (rD r))
  let B := mulN (rD v) (mulN (afterFrame q) (rD r))
  let C := mulN (firstFrame q) (mulN (rD v) (rD u))
  decide (decodeNat (addN (addN (mulN (rP v) A) (mulN (rN u) B)) (mulN (rN r) C)) =
    decodeNat (addN (addN (mulN (rN v) A) (mulN (rP u) B)) (mulN (rP r) C)))

private theorem polyRP {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => rP (f s) :=
  (hf.comp polyFirstFrame).comp polyFirstFrame

private theorem polyRN {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => rN (f s) :=
  (hf.comp polyFirstFrame).comp polyAfterFrame

private theorem polyRD {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => rD (f s) :=
  hf.comp polyAfterFrame

private theorem polyRatLeRaw {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun s => ratLeRaw (f s) (g s) :=
  polyNotB (polyNatLt
    (polyAddN (polyMulN (polyRP hg) (polyRD hf)) (polyMulN (polyRN hf) (polyRD hg)))
    (polyAddN (polyMulN (polyRP hf) (polyRD hg)) (polyMulN (polyRN hg) (polyRD hf))))

private theorem polyRatEqRaw {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun s => ratEqRaw (f s) (g s) :=
  polyNatEq
    (polyAddN (polyMulN (polyRP hf) (polyRD hg)) (polyMulN (polyRN hg) (polyRD hf)))
    (polyAddN (polyMulN (polyRP hg) (polyRD hf)) (polyMulN (polyRN hf) (polyRD hg)))

private theorem polyProbEqRaw {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun s => probEqRaw (f s) (g s) :=
  polyNatEq
    (polyMulN (hf.comp polyFirstFrame) (hg.comp polyAfterFrame))
    (polyMulN (hg.comp polyFirstFrame) (hf.comp polyAfterFrame))

private theorem polyProbAddOkRaw {u q v : List Bool → List Bool} (hu : IsPolyTime u)
    (hq : IsPolyTime q) (hv : IsPolyTime v) :
    IsPolyTime fun s => probAddOkRaw (u s) (q s) (v s) :=
  polyNatEq
    (polyMulN (hv.comp polyFirstFrame)
      (polyMulN (hu.comp polyAfterFrame) (hq.comp polyAfterFrame)))
    (polyAddN
      (polyMulN (hu.comp polyFirstFrame)
        (polyMulN (hv.comp polyAfterFrame) (hq.comp polyAfterFrame)))
      (polyMulN (hq.comp polyFirstFrame)
        (polyMulN (hv.comp polyAfterFrame) (hu.comp polyAfterFrame))))

private theorem polyRatAddProbMulOkRaw {u q r v : List Bool → List Bool} (hu : IsPolyTime u)
    (hq : IsPolyTime q) (hr : IsPolyTime r) (hv : IsPolyTime v) :
    IsPolyTime fun s => ratAddProbMulOkRaw (u s) (q s) (r s) (v s) := by
  have hA := polyMulN (polyRD hu) (polyMulN (hq.comp polyAfterFrame) (polyRD hr))
  have hB := polyMulN (polyRD hv) (polyMulN (hq.comp polyAfterFrame) (polyRD hr))
  have hC := polyMulN (hq.comp polyFirstFrame) (polyMulN (polyRD hv) (polyRD hu))
  exact polyNatEq
    (polyAddN (polyAddN (polyMulN (polyRP hv) hA) (polyMulN (polyRN hu) hB))
      (polyMulN (polyRN hr) hC))
    (polyAddN (polyAddN (polyMulN (polyRN hv) hA) (polyMulN (polyRP hu) hB))
      (polyMulN (polyRP hr) hC))

private theorem decode_nat_eq {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem decode_rat_fields {p : List Bool} {r : RatCode} (h : bitDecode p = some r) :
    decodeNat (rP p) = r.1.1 ∧ decodeNat (rN p) = r.1.2 ∧ decodeNat (rD p) = r.2 := by
  obtain ⟨⟨a, b⟩, d⟩ := r
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  obtain ⟨ha, hb⟩ := decode_pair_fields h1
  exact ⟨decode_nat_eq ha, decode_nat_eq hb, decode_nat_eq h2⟩

private theorem decode_prob_fields {p : List Bool} {q : ℕ × ℕ} (h : bitDecode p = some q) :
    decodeNat (firstFrame p) = q.1 ∧ decodeNat (afterFrame p) = q.2 := by
  obtain ⟨a, d⟩ := q
  obtain ⟨ha, hd⟩ := decode_pair_fields h
  exact ⟨decode_nat_eq ha, decode_nat_eq hd⟩

private theorem isEmpty_eq_zero_nat {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    (!p.isEmpty) = decide (0 < n) := by
  rw [← decode_nat_eq h]
  have hz := decodeNat_eq_zero_iff p
  cases p with
  | nil => rfl
  | cons b l =>
    have hne : decodeNat (b :: l) ≠ 0 := by intro hc; exact List.cons_ne_nil b l (hz.mp hc)
    simp [Nat.pos_iff_ne_zero, hne]

private theorem ratLeRaw_eq {p₁ p₂ : List Bool} {r₁ r₂ : RatCode}
    (h₁ : bitDecode p₁ = some r₁) (h₂ : bitDecode p₂ = some r₂) :
    ratLeRaw p₁ p₂ = ratLe r₁ r₂ := by
  obtain ⟨hp₁, hn₁, hd₁⟩ := decode_rat_fields h₁
  obtain ⟨hp₂, hn₂, hd₂⟩ := decode_rat_fields h₂
  simp only [ratLeRaw, ratLe, decodeNat_addN, decodeNat_mulN, hp₁, hn₁, hd₁, hp₂, hn₂, hd₂]

private theorem ratEqRaw_eq {p₁ p₂ : List Bool} {r₁ r₂ : RatCode}
    (h₁ : bitDecode p₁ = some r₁) (h₂ : bitDecode p₂ = some r₂) :
    ratEqRaw p₁ p₂ = ratEq r₁ r₂ := by
  obtain ⟨hp₁, hn₁, hd₁⟩ := decode_rat_fields h₁
  obtain ⟨hp₂, hn₂, hd₂⟩ := decode_rat_fields h₂
  simp only [ratEqRaw, ratEq, decodeNat_addN, decodeNat_mulN, hp₁, hn₁, hd₁, hp₂, hn₂, hd₂]

private theorem probEqRaw_eq {p₁ p₂ : List Bool} {q₁ q₂ : ℕ × ℕ}
    (h₁ : bitDecode p₁ = some q₁) (h₂ : bitDecode p₂ = some q₂) :
    probEqRaw p₁ p₂ = probEq q₁ q₂ := by
  obtain ⟨ha₁, hd₁⟩ := decode_prob_fields h₁
  obtain ⟨ha₂, hd₂⟩ := decode_prob_fields h₂
  simp only [probEqRaw, probEq, decodeNat_mulN, ha₁, hd₁, ha₂, hd₂]

private theorem probAddOkRaw_eq {pu pq pv : List Bool} {u q v : ℕ × ℕ}
    (hu : bitDecode pu = some u) (hq : bitDecode pq = some q) (hv : bitDecode pv = some v) :
    probAddOkRaw pu pq pv = probAddOk u q v := by
  obtain ⟨ha₁, hd₁⟩ := decode_prob_fields hu
  obtain ⟨ha₂, hd₂⟩ := decode_prob_fields hq
  obtain ⟨ha₃, hd₃⟩ := decode_prob_fields hv
  simp only [probAddOkRaw, probAddOk, decodeNat_addN, decodeNat_mulN, ha₁, hd₁, ha₂, hd₂, ha₃, hd₃]

private theorem ratAddProbMulOkRaw_eq {pu pq pr pv : List Bool} {u : RatCode} {q : ℕ × ℕ}
    {r v : RatCode} (hu : bitDecode pu = some u) (hq : bitDecode pq = some q)
    (hr : bitDecode pr = some r) (hv : bitDecode pv = some v) :
    ratAddProbMulOkRaw pu pq pr pv = ratAddProbMulOk u q r v := by
  obtain ⟨hp₁, hn₁, hd₁⟩ := decode_rat_fields hu
  obtain ⟨ha₂, hd₂⟩ := decode_prob_fields hq
  obtain ⟨hp₃, hn₃, hd₃⟩ := decode_rat_fields hr
  obtain ⟨hp₄, hn₄, hd₄⟩ := decode_rat_fields hv
  simp only [ratAddProbMulOkRaw, ratAddProbMulOk, decodeNat_addN, decodeNat_mulN,
    hp₁, hn₁, hd₁, ha₂, hd₂, hp₃, hn₃, hd₃, hp₄, hn₄, hd₄]

/-! ### The check on decoded instances -/

private abbrev ProbTrace := List ((ℕ × ℕ) × (ℕ × ℕ))
private abbrev Cell := ℕ × RatCode × (RatCode × RatCode)
private abbrev OuterRow := List Cell × RatCode × (RatCode × RatCode)
private abbrev Certificate := ProbTrace × ProbTrace × List OuterRow × RatCode

private def probTraceOk (ps : List (ℕ × ℕ)) (tr : ProbTrace) : Bool :=
  !tr.isEmpty &&
  (tr.all fun uv => probPosDen uv.1 && probPosDen uv.2) &&
  decide ((tr.headD ((1, 1), (1, 1))).1.1 = 0) &&
  decide (ps.length = tr.length) &&
  ((ps.zip tr).all fun p => probAddOk p.2.1 p.1 p.2.2) &&
  decide (tr.length = (tr.tail ++ [((1, 1), (1, 1))]).length) &&
  ((tr.zip (tr.tail ++ [((1, 1), (1, 1))])).all fun p => probEq p.1.2 p.2.1)

private def agentShapeOk (m : ℕ) (a : AgentData) (tr : ProbTrace) : Bool :=
  a.1.all probPosDen &&
  probTraceOk a.1 tr &&
  decide (a.1.length = a.2.length) &&
  a.2.all fun row => decide (row.length = m) && row.all ratPosDen

private def objTableOk (m : ℕ) (p₁ p₂ : List (ℕ × ℕ)) (g : List (List (List RatCode))) : Bool :=
  decide (p₁.length = g.length) &&
  g.all fun row => decide (p₂.length = row.length) &&
    row.all fun col => decide (col.length = m) && col.all ratPosDen

private def cellObjOk (m : ℕ) (col : List RatCode) (c : Cell) : Bool :=
  decide (c.1 < m) && decide (c.1 < col.length) && ratPosDen c.2.1 &&
  ratEq c.2.1 (col.getD c.1 ((0, 0), 1))

private def outerRowObjOk (m : ℕ) (gRow : List (List RatCode)) (orow : OuterRow) : Bool :=
  decide (gRow.length = orow.1.length) &&
  ((gRow.zip orow.1).all fun p => cellObjOk m p.1 p.2)

private def weightedSumOk {α : Type} (d : α) (ps : List (ℕ × ℕ))
    (xs : List (α × RatCode × (RatCode × RatCode))) (T : RatCode) : Bool :=
  !xs.isEmpty &&
  (xs.all fun x => ratPosDen x.2.1 && ratPosDen x.2.2.1 && ratPosDen x.2.2.2) &&
  decide ((xs.headD (d, ((0, 0), 1), (((1, 0), 1), ((0, 0), 1)))).2.2.1.1.1 =
    (xs.headD (d, ((0, 0), 1), (((1, 0), 1), ((0, 0), 1)))).2.2.1.1.2) &&
  decide (ps.length = xs.length) &&
  ((ps.zip xs).all fun p => ratAddProbMulOk p.2.2.2.1 p.1 p.2.2.1 p.2.2.2.2) &&
  decide (xs.length = (xs.tail ++ [(d, T, (T, T))]).length) &&
  ((xs.zip (xs.tail ++ [(d, T, (T, T))])).all fun p => ratEq p.1.2.2.2 p.2.2.2.1)

private def ic1Ok (u₁ : List (List RatCode)) (rows : List OuterRow) : Bool :=
  decide (u₁.length = rows.length) &&
  ((u₁.zip rows).all fun p =>
    rows.all fun r' =>
      decide (p.2.1.length = r'.1.length) &&
      ((p.2.1.zip r'.1).all fun cc =>
        decide (cc.2.1 < p.1.length) && decide (cc.1.1 < p.1.length) &&
        ratLe (p.1.getD cc.2.1 ((0, 0), 1)) (p.1.getD cc.1.1 ((0, 0), 1))))

private def ic2Ok (u₂ : List (List RatCode)) (rows : List OuterRow) : Bool :=
  rows.all fun r =>
    decide (u₂.length = r.1.length) &&
    ((u₂.zip r.1).all fun p =>
      r.1.all fun c' =>
        decide (c'.1 < p.1.length) && decide (p.2.1 < p.1.length) &&
        ratLe (p.1.getD c'.1 ((0, 0), 1)) (p.1.getD p.2.1 ((0, 0), 1)))

private def check (i : DeterministicMechanismDesignDominantStrategiesInstance)
    (cert : Certificate) : Bool :=
  let (m, a₁, a₂, g, G) := i
  let (P₁, P₂, rows, E) := cert
  agentShapeOk m a₁ P₁ &&
  agentShapeOk m a₂ P₂ &&
  objTableOk m a₁.1 a₂.1 g &&
  ratPosDen G &&
  ratPosDen E &&
  decide (g.length = rows.length) &&
  ((g.zip rows).all fun p => outerRowObjOk m p.1 p.2) &&
  (rows.all fun r => weightedSumOk 0 a₂.1 r.1 r.2.1) &&
  weightedSumOk ([] : List Cell) a₁.1 rows E &&
  ratLe G E &&
  ic1Ok a₁.2 rows &&
  ic2Ok a₂.2 rows

/-! ### Soundness of the decoded check -/

private theorem probTrace_sum : ∀ (ps : List (ℕ × ℕ)) (tr : ProbTrace) (acc : ℚ),
    (∀ q ∈ ps, 0 < q.2) →
    (∀ uv ∈ tr, 0 < uv.1.2 ∧ 0 < uv.2.2) →
    ps.length = tr.length →
    (∀ p ∈ ps.zip tr, probAddOk p.2.1 p.1 p.2.2 = true) →
    (∀ uv tr', tr = uv :: tr' → probVal uv.1 = acc) →
    (∀ p ∈ tr.zip (tr.tail ++ [((1, 1), (1, 1))]), probEq p.1.2 p.2.1 = true) →
    tr ≠ [] →
    acc + (ps.map probVal).sum = 1
  | [], [], _, _, _, _, _, _, _, hne => absurd rfl hne
  | [], _ :: _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _, _ => by simp at hlen
  | q :: ps, (u, v) :: tr, acc, hps, htr, hlen, hadd, hhead, hchain, _ => by
    have hq : 0 < q.2 := hps q (by simp)
    have huv : 0 < u.2 ∧ 0 < v.2 := htr (u, v) (by simp)
    have hv : probVal v = probVal u + probVal q :=
      (probAddOk_iff huv.1 hq huv.2).mp (hadd (q, (u, v)) (by simp))
    rw [hhead (u, v) tr rfl] at hv
    cases tr with
    | nil =>
      have hpsnil : ps = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hpsnil
      have hlast : probEq v (1, 1) = true := hchain ((u, v), ((1, 1), (1, 1))) (by simp)
      have hv1 : probVal v = 1 := by
        simpa [probVal] using (probEq_iff huv.2 (by omega)).mp hlast
      simp [hv.symm, hv1]
    | cons uv' tr' =>
      have huv' : 0 < uv'.1.2 ∧ 0 < uv'.2.2 := htr uv' (by simp)
      have hlink : probVal v = probVal uv'.1 :=
        (probEq_iff huv.2 huv'.1).mp (hchain ((u, v), uv') (by simp))
      have ih := probTrace_sum ps (uv' :: tr') (acc + probVal q)
        (fun x hx => hps x (by simp [hx]))
        (fun x hx => htr x (by simp [hx]))
        (by simpa using hlen)
        (fun p hp => hadd p (by simp [hp]))
        (fun uv₁ _ heq => by cases heq; rw [← hlink, hv])
        (fun p hp => hchain p (List.mem_cons_of_mem _ hp))
        (List.cons_ne_nil _ _)
      simp only [List.map_cons, List.sum_cons]
      linarith

private theorem probTraceOk_sound {ps : List (ℕ × ℕ)} {tr : ProbTrace}
    (hps : ∀ q ∈ ps, 0 < q.2) (h : probTraceOk ps tr = true) :
    (ps.map probVal).sum = 1 := by
  simp only [probTraceOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq, probPosDen] at h
  obtain ⟨⟨⟨⟨⟨⟨hne, hden⟩, hhd⟩, hlen⟩, hadd⟩, -⟩, hchain⟩ := h
  have hhead : ∀ uv tr', tr = uv :: tr' → probVal uv.1 = 0 := by
    rintro uv tr' rfl
    simp only [List.headD_cons] at hhd
    simp [probVal, hhd]
  have hsum := probTrace_sum ps tr 0 hps hden hlen hadd hhead hchain hne
  linarith

private theorem ratWeightedTrace_sum {α : Type} (getR getU getV : α → RatCode)
    (endElem : α) (target : RatCode) (hend : getU endElem = target) (ht : 0 < target.2) :
    ∀ (ps : List (ℕ × ℕ)) (xs : List α) (acc : ℚ),
      (∀ q ∈ ps, 0 < q.2) →
      (∀ x ∈ xs, 0 < (getR x).2 ∧ 0 < (getU x).2 ∧ 0 < (getV x).2) →
      ps.length = xs.length →
      (∀ p ∈ ps.zip xs, ratAddProbMulOk (getU p.2) p.1 (getR p.2) (getV p.2) = true) →
      (∀ x xs', xs = x :: xs' → ratVal (getU x) = acc) →
      (∀ p ∈ xs.zip (xs.tail ++ [endElem]), ratEq (getV p.1) (getU p.2) = true) →
      xs ≠ [] →
      acc + ((ps.zip xs).map fun p => probVal p.1 * ratVal (getR p.2)).sum = ratVal target
  | [], [], _, _, _, _, _, _, _, hne => absurd rfl hne
  | [], _ :: _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _, _ => by simp at hlen
  | q :: ps, x :: xs, acc, hps, hxs, hlen, hadd, hhead, hchain, _ => by
    have hq : 0 < q.2 := hps q (by simp)
    have hx := hxs x (by simp)
    have hv : ratVal (getV x) = ratVal (getU x) + probVal q * ratVal (getR x) :=
      (ratAddProbMulOk_iff hx.2.1 hq hx.1 hx.2.2).mp (hadd (q, x) (by simp))
    rw [hhead x xs rfl] at hv
    cases xs with
    | nil =>
      have hpsnil : ps = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hpsnil
      have hlast : ratEq (getV x) (getU endElem) = true := hchain (x, endElem) (by simp)
      rw [hend] at hlast
      have hvt : ratVal (getV x) = ratVal target := (ratEq_iff hx.2.2 ht).mp hlast
      simp [hv.symm, hvt]
    | cons x' xs' =>
      have hx' := hxs x' (by simp)
      have hlink : ratVal (getV x) = ratVal (getU x') :=
        (ratEq_iff hx.2.2 hx'.2.1).mp (hchain (x, x') (by simp))
      have ih := ratWeightedTrace_sum getR getU getV endElem target hend ht ps (x' :: xs')
        (acc + probVal q * ratVal (getR x))
        (fun y hy => hps y (by simp [hy]))
        (fun y hy => hxs y (by simp [hy]))
        (by simpa using hlen)
        (fun p hp => hadd p (by simp [hp]))
        (fun x₁ _ heq => by cases heq; rw [← hlink, hv])
        (fun p hp => hchain p (List.mem_cons_of_mem _ hp))
        (List.cons_ne_nil _ _)
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      linarith

private theorem sum_zip_eq_fin_sum {α β : Type} (as : List α) (bs : List β) (f : α → β → ℚ)
    (h : as.length = bs.length) :
    ((as.zip bs).map fun p => f p.1 p.2).sum =
      ∑ j : Fin as.length, f as[j.1] (bs[j.1]'(by omega)) := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have h' : as.length = bs.length := by simpa using h
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons,
        Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ]
      rw [ih bs h']

private theorem weightedSumOk_sound {α : Type} {d : α} {ps : List (ℕ × ℕ)}
    {xs : List (α × RatCode × (RatCode × RatCode))} {T : RatCode}
    (hps : ∀ q ∈ ps, 0 < q.2) (hT : 0 < T.2) (h : weightedSumOk d ps xs T = true) :
    ∃ hlen : ps.length = xs.length,
      (∀ x ∈ xs, 0 < x.2.1.2) ∧
      ∑ j : Fin ps.length, probVal ps[j.1] * ratVal (xs[j.1]'(by omega)).2.1 = ratVal T := by
  simp only [weightedSumOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq, ratPosDen] at h
  obtain ⟨⟨⟨⟨⟨⟨hne, hden⟩, hhd⟩, hlen⟩, hadd⟩, -⟩, hchain⟩ := h
  have hhead : ∀ x xs', xs = x :: xs' → ratVal x.2.2.1 = 0 := by
    rintro x xs' rfl
    simp only [List.headD_cons] at hhd
    simp [ratVal, hhd]
  have hsum := ratWeightedTrace_sum (fun x : α × RatCode × (RatCode × RatCode) => x.2.1)
    (fun x => x.2.2.1) (fun x => x.2.2.2) (d, T, (T, T)) T rfl hT ps xs 0 hps
    (fun x hx => ⟨(hden x hx).1.1, (hden x hx).1.2, (hden x hx).2⟩)
    hlen hadd hhead hchain hne
  rw [zero_add,
    sum_zip_eq_fin_sum ps xs (fun q x => probVal q * ratVal x.2.1) hlen] at hsum
  exact ⟨hlen, fun x hx => (hden x hx).1.1, hsum⟩

private theorem agentShapeOk_sound {m : ℕ} {a : AgentData} {tr : ProbTrace}
    (h : agentShapeOk m a tr = true) : AgentWellFormed m a := by
  simp only [agentShapeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    probPosDen, ratPosDen] at h
  obtain ⟨⟨⟨hden, htr⟩, hlen⟩, hrows⟩ := h
  exact ⟨hden, probTraceOk_sound hden htr, hlen.symm, hrows⟩

private theorem check_sound {i : DeterministicMechanismDesignDominantStrategiesInstance}
    {cert : Certificate} (h : check i cert = true) :
    WellFormed i ∧ DeterministicMechanismDesignDominantStrategiesFeasible i := by
  obtain ⟨m, a₁, a₂, g, G⟩ := i
  obtain ⟨P₁, P₂, rows, E⟩ := cert
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ratPosDen] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha₁, ha₂⟩, hobj⟩, hG⟩, hE⟩, hgr⟩, hrowObj⟩, hrowSum⟩, houter⟩, hGE⟩, hic1⟩,
    hic2⟩ := h
  have hwf₁ : AgentWellFormed m a₁ := agentShapeOk_sound ha₁
  have hwf₂ : AgentWellFormed m a₂ := agentShapeOk_sound ha₂
  simp only [objTableOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ratPosDen] at hobj
  have hwf : WellFormed (m, a₁, a₂, g, G) := ⟨hwf₁, hwf₂, hobj.1.symm, fun row hr =>
    ⟨(hobj.2 row hr).1.symm, (hobj.2 row hr).2⟩, hG⟩
  have hg_len : g.length = a₁.1.length := hobj.1.symm
  have hrows_len : rows.length = a₁.1.length := hgr.symm.trans hg_len
  have hglen : ∀ θ₁ : Fin a₁.1.length,
      (g[θ₁.1]'(by have := θ₁.isLt; omega)).length = a₂.1.length := fun θ₁ =>
    (hobj.2 _ (List.getElem_mem (by have := θ₁.isLt; omega))).1.symm
  have hrow_len : ∀ θ₁ : Fin a₁.1.length,
      (rows[θ₁.1]'(by have := θ₁.isLt; omega)).1.length = a₂.1.length := by
    intro θ₁
    have hmem : (g[θ₁.1]'(by have := θ₁.isLt; omega),
        rows[θ₁.1]'(by have := θ₁.isLt; omega)) ∈ g.zip rows := by
      rw [List.mem_iff_getElem]
      exact ⟨θ₁.1, by simp only [List.length_zip]; have := θ₁.isLt; omega, by simp⟩
    have ho := hrowObj _ hmem
    simp only [outerRowObjOk, Bool.and_eq_true, decide_eq_true_eq] at ho
    exact ho.1.symm.trans (hglen θ₁)
  have hcell_ok : ∀ (θ₁ : Fin a₁.1.length) (θ₂ : Fin a₂.1.length),
      cellObjOk m ((g[θ₁.1]'(by have := θ₁.isLt; omega))[θ₂.1]'(by rw [hglen θ₁]; exact θ₂.2))
        (((rows[θ₁.1]'(by have := θ₁.isLt; omega)).1)[θ₂.1]'(by rw [hrow_len θ₁]; exact θ₂.2)) =
      true := by
    intro θ₁ θ₂
    have hmem : (g[θ₁.1]'(by have := θ₁.isLt; omega),
        rows[θ₁.1]'(by have := θ₁.isLt; omega)) ∈ g.zip rows := by
      rw [List.mem_iff_getElem]
      exact ⟨θ₁.1, by simp only [List.length_zip]; have := θ₁.isLt; omega, by simp⟩
    have ho := hrowObj _ hmem
    simp only [outerRowObjOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ho
    have hmem2 : (((g[θ₁.1]'(by have := θ₁.isLt; omega))[θ₂.1]'(by rw [hglen θ₁]; exact θ₂.2)),
        (((rows[θ₁.1]'(by have := θ₁.isLt; omega)).1)[θ₂.1]'(by rw [hrow_len θ₁]; exact θ₂.2))) ∈
        (g[θ₁.1]'(by have := θ₁.isLt; omega)).zip (rows[θ₁.1]'(by have := θ₁.isLt; omega)).1 := by
      rw [List.mem_iff_getElem]
      exact ⟨θ₂.1, by simp only [List.length_zip, hglen θ₁, hrow_len θ₁]; have := θ₂.isLt; omega,
        by simp⟩
    exact ho.2 _ hmem2
  let o : Mechanism (m, a₁, a₂, g, G) := fun θ₁ θ₂ =>
    ⟨((((rows[θ₁.1]'(by have : θ₁.1 < a₁.1.length := θ₁.isLt; omega)).1)[θ₂.1]'(by
      rw [hrow_len θ₁]; exact θ₂.2))).1, by
      have hc := hcell_ok θ₁ θ₂
      simp only [cellObjOk, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.1.1.1⟩
  refine ⟨hwf, o, ⟨?_, ?_⟩, ?_⟩
  · -- Agent 1 dominant-strategy incentive compatibility
    intro θ₁ θ₁' θ₂
    simp only [ic1Ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hic1
    have hu₁len : a₁.2.length = a₁.1.length := hwf₁.2.2.1
    have hθ₁ : θ₁.1 < a₁.1.length := θ₁.isLt
    have hθ₁' : θ₁'.1 < a₁.1.length := θ₁'.isLt
    have hθ₂ : θ₂.1 < a₂.1.length := θ₂.isLt
    have hθ₁u : θ₁.1 < a₁.2.length := by omega
    have hθ₁r : θ₁.1 < rows.length := by omega
    have hθ₁'r : θ₁'.1 < rows.length := by omega
    have hmem1 : (a₁.2[θ₁.1]'hθ₁u, rows[θ₁.1]'hθ₁r) ∈ a₁.2.zip rows := by
      rw [List.mem_iff_getElem]
      exact ⟨θ₁.1, by simp only [List.length_zip]; omega, by simp⟩
    have h1 := hic1.2 _ hmem1 (rows[θ₁'.1]'hθ₁'r) (List.getElem_mem _)
    have hmem2 : (((rows[θ₁.1]'hθ₁r).1)[θ₂.1]'(by rw [hrow_len θ₁]; exact hθ₂),
        ((rows[θ₁'.1]'hθ₁'r).1)[θ₂.1]'(by rw [hrow_len θ₁']; exact hθ₂)) ∈
        (rows[θ₁.1]'hθ₁r).1.zip (rows[θ₁'.1]'hθ₁'r).1 := by
      rw [List.mem_iff_getElem]
      exact ⟨θ₂.1, by simp only [List.length_zip, hrow_len θ₁, hrow_len θ₁']; omega, by simp⟩
    have h2 := h1.2 _ hmem2
    have hrow1 := hwf₁.2.2.2 _ (List.getElem_mem hθ₁u)
    have hd₁ : 0 < ((a₁.2[θ₁.1]'hθ₁u).getD (o θ₁' θ₂).1 ((0, 0), 1)).2 := by
      rw [List.getD_eq_getElem _ _ (by rw [hrow1.1]; exact (o θ₁' θ₂).2)]
      exact hrow1.2 _ (List.getElem_mem _)
    have hd₂ : 0 < ((a₁.2[θ₁.1]'hθ₁u).getD (o θ₁ θ₂).1 ((0, 0), 1)).2 := by
      rw [List.getD_eq_getElem _ _ (by rw [hrow1.1]; exact (o θ₁ θ₂).2)]
      exact hrow1.2 _ (List.getElem_mem _)
    have hle := (ratLe_iff hd₁ hd₂).mp h2.2
    simpa only [utility, List.getD_eq_getElem _ _ hθ₁u, o] using hle
  · -- Agent 2 dominant-strategy incentive compatibility
    intro θ₁ θ₂ θ₂'
    simp only [ic2Ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hic2
    have hu₂len : a₂.2.length = a₂.1.length := hwf₂.2.2.1
    have hθ₁ : θ₁.1 < a₁.1.length := θ₁.isLt
    have hθ₂ : θ₂.1 < a₂.1.length := θ₂.isLt
    have hθ₂' : θ₂'.1 < a₂.1.length := θ₂'.isLt
    have hθ₁r : θ₁.1 < rows.length := by omega
    have hθ₂u : θ₂.1 < a₂.2.length := by omega
    have h1 := hic2 (rows[θ₁.1]'hθ₁r) (List.getElem_mem _)
    have hmem2 : (a₂.2[θ₂.1]'hθ₂u,
        ((rows[θ₁.1]'hθ₁r).1)[θ₂.1]'(by rw [hrow_len θ₁]; exact hθ₂)) ∈
        a₂.2.zip (rows[θ₁.1]'hθ₁r).1 := by
      rw [List.mem_iff_getElem]
      exact ⟨θ₂.1, by simp only [List.length_zip, hrow_len θ₁]; omega, by simp⟩
    have h2 := h1.2 _ hmem2
      (((rows[θ₁.1]'hθ₁r).1)[θ₂'.1]'(by rw [hrow_len θ₁]; exact hθ₂'))
      (List.getElem_mem _)
    have hrow2 := hwf₂.2.2.2 _ (List.getElem_mem hθ₂u)
    have hd₁ : 0 < ((a₂.2[θ₂.1]'hθ₂u).getD (o θ₁ θ₂').1 ((0, 0), 1)).2 := by
      rw [List.getD_eq_getElem _ _ (by rw [hrow2.1]; exact (o θ₁ θ₂').2)]
      exact hrow2.2 _ (List.getElem_mem _)
    have hd₂ : 0 < ((a₂.2[θ₂.1]'hθ₂u).getD (o θ₁ θ₂).1 ((0, 0), 1)).2 := by
      rw [List.getD_eq_getElem _ _ (by rw [hrow2.1]; exact (o θ₁ θ₂).2)]
      exact hrow2.2 _ (List.getElem_mem _)
    have hle := (ratLe_iff hd₁ hd₂).mp h2.2
    simpa only [utility, List.getD_eq_getElem _ _ hθ₂u, o] using hle
  · -- Expected objective attains the goal
    obtain ⟨houter_len, hrows_den, hE_eq⟩ := weightedSumOk_sound hwf₁.1 hE houter
    have hrow_eq : ∀ θ₁ : Fin a₁.1.length,
        ratVal (rows[θ₁.1]'(by have := θ₁.isLt; omega)).2.1 =
          ∑ θ₂ : Fin a₂.1.length,
            prior a₂ θ₂ * objective (m, a₁, a₂, g, G) θ₁ θ₂ (o θ₁ θ₂) := by
      intro θ₁
      have hθ₁r : θ₁.1 < rows.length := by have := θ₁.isLt; omega
      have hθ₁g : θ₁.1 < g.length := by have := θ₁.isLt; omega
      set r := rows[θ₁.1]'hθ₁r
      have hr_mem : r ∈ rows := List.getElem_mem _
      obtain ⟨hr1_len, -, hsum⟩ :=
        weightedSumOk_sound hwf₂.1 (hrows_den r hr_mem) (hrowSum r hr_mem)
      rw [← hsum]
      refine Finset.sum_congr rfl fun θ₂ _ => ?_
      have hcok := hcell_ok θ₁ θ₂
      simp only [cellObjOk, Bool.and_eq_true, decide_eq_true_eq, ratPosDen] at hcok
      have hθ₂g : θ₂.1 < (g[θ₁.1]'hθ₁g).length := by rw [hglen θ₁]; exact θ₂.2
      have hcol_wf := (hobj.2 _ (List.getElem_mem hθ₁g)).2 _ (List.getElem_mem hθ₂g)
      have hd_col : 0 < (((g[θ₁.1]'hθ₁g)[θ₂.1]'hθ₂g).getD (o θ₁ θ₂).1 ((0, 0), 1)).2 := by
        rw [List.getD_eq_getElem _ _ (by rw [hcol_wf.1]; exact (o θ₁ θ₂).2)]
        exact hcol_wf.2 _ (List.getElem_mem _)
      have heq_obj : ratVal ((r.1[θ₂.1]'(by have := θ₂.isLt; omega)).2.1) =
          objective (m, a₁, a₂, g, G) θ₁ θ₂ (o θ₁ θ₂) := by
        have hre := (ratEq_iff hcok.1.2 hd_col).mp hcok.2
        simpa only [objective, List.getD_eq_getElem _ _ hθ₁g,
          List.getD_eq_getElem _ _ hθ₂g, r, o] using hre
      rw [heq_obj, prior, List.getD_eq_getElem _ _ θ₂.2]
    have hE_exp : ratVal E = expectedObjective (m, a₁, a₂, g, G) o := by
      rw [← hE_eq, expectedObjective]
      refine Finset.sum_congr rfl fun θ₁ _ => ?_
      rw [hrow_eq θ₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ₂ _ => ?_
      dsimp only
      simp only [prior, List.getD_eq_getElem _ _ θ₁.isLt, mul_assoc]
    rw [← hE_exp]
    exact (ratLe_iff hG hE).mp hGE

/-! ### Certificate construction and completeness -/

private def probAddPair (u q : ℕ × ℕ) : ℕ × ℕ :=
  (u.1 * q.2 + q.1 * u.2, u.2 * q.2)

private def probTraceAux : ℕ × ℕ → List (ℕ × ℕ) → ProbTrace
  | _, [] => []
  | u, q :: ps =>
    let v := probAddPair u q
    (u, v) :: probTraceAux v ps

private def probTraceOf (ps : List (ℕ × ℕ)) : ProbTrace := probTraceAux (0, 1) ps

private theorem probTraceAux_length (u : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    (probTraceAux u ps).length = ps.length := by
  induction ps generalizing u with
  | nil => rfl
  | cons q ps ih => simp [probTraceAux, ih]

private theorem prob_le_of_sum_eq_one {u : ℕ × ℕ} {ps : List (ℕ × ℕ)} (hu : 0 < u.2)
    (h : probVal u + (ps.map probVal).sum = 1) : u.1 ≤ u.2 := by
  have hnn : 0 ≤ (ps.map probVal).sum := List.sum_nonneg fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hle : probVal u ≤ 1 := by linarith
  have hu' : (0 : ℚ) < u.2 := Nat.cast_pos.mpr hu
  rw [probVal, div_le_one hu'] at hle
  exact (Nat.cast_le (α := ℚ)).mp hle

private theorem probTraceAux_props : ∀ (u : ℕ × ℕ) (ps : List (ℕ × ℕ)),
    0 < u.2 → (∀ q ∈ ps, 0 < q.2) → probVal u + (ps.map probVal).sum = 1 →
      (∀ uv ∈ probTraceAux u ps,
        0 < uv.1.2 ∧ 0 < uv.2.2 ∧ uv.1.1 ≤ uv.1.2 ∧ uv.2.1 ≤ uv.2.2 ∧
        uv.1.2 ≤ u.2 * (ps.map Prod.snd).prod ∧ uv.2.2 ≤ u.2 * (ps.map Prod.snd).prod) ∧
      (∀ p ∈ ps.zip (probTraceAux u ps), probAddOk p.2.1 p.1 p.2.2 = true) ∧
      (∀ p ∈ (probTraceAux u ps).zip ((probTraceAux u ps).tail ++ [((1, 1), (1, 1))]),
        probEq p.1.2 p.2.1 = true)
  | _, [], _, _, _ => by simp [probTraceAux]
  | u, q :: ps, hu, hps, hsum => by
    have hq : 0 < q.2 := hps q (by simp)
    have hv_pos : 0 < (probAddPair u q).2 := Nat.mul_pos hu hq
    have hadd_ok : probAddOk u q (probAddPair u q) = true := by
      unfold probAddOk probAddPair
      rw [decide_eq_true_eq]
      ring
    have hv_val : probVal (probAddPair u q) = probVal u + probVal q :=
      (probAddOk_iff hu hq hv_pos).mp hadd_ok
    have hsum' : probVal (probAddPair u q) + (ps.map probVal).sum = 1 := by
      simp only [List.map_cons, List.sum_cons] at hsum
      linarith
    have hu_le : u.1 ≤ u.2 := prob_le_of_sum_eq_one hu hsum
    have hv_le : (probAddPair u q).1 ≤ (probAddPair u q).2 := prob_le_of_sum_eq_one hv_pos hsum'
    have hprod_pos : 0 < (ps.map Prod.snd).prod :=
      List.prod_pos fun d hd => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
        exact hps x (List.mem_cons_of_mem _ hx)
    have ih := probTraceAux_props (probAddPair u q) ps hv_pos
      (fun x hx => hps x (by simp [hx])) hsum'
    refine ⟨?_, ?_, ?_⟩
    · intro uv huv
      simp only [probTraceAux, List.mem_cons] at huv
      rcases huv with rfl | huv
      · refine ⟨hu, hv_pos, hu_le, hv_le, ?_, ?_⟩
        · simp only [List.map_cons, List.prod_cons]
          have : 1 ≤ q.2 * (ps.map Prod.snd).prod := Nat.mul_pos hq hprod_pos
          nlinarith
        · simp only [probAddPair, List.map_cons, List.prod_cons, ← mul_assoc]
          exact Nat.le_mul_of_pos_right _ hprod_pos
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih.1 uv huv
        refine ⟨h1, h2, h3, h4, ?_, ?_⟩
        · simpa only [probAddPair, List.map_cons, List.prod_cons, mul_assoc] using h5
        · simpa only [probAddPair, List.map_cons, List.prod_cons, mul_assoc] using h6
    · intro p hp
      simp only [probTraceAux, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hadd_ok
      · exact ih.2.1 p hp
    · intro p hp
      cases ps with
      | nil =>
        simp only [probTraceAux, List.tail_cons, List.nil_append, List.zip_cons_cons,
          List.zip_nil_left, List.mem_singleton] at hp
        subst hp
        simp only [List.map_nil, List.sum_nil, add_zero] at hsum'
        exact (probEq_iff hv_pos Nat.zero_lt_one).mpr (by simpa [probVal] using hsum')
      | cons q' ps' =>
        simp only [probTraceAux, List.tail_cons, List.cons_append, List.zip_cons_cons,
          List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp [probEq]
        · exact ih.2.2 p hp

private theorem probTraceOf_ok {ps : List (ℕ × ℕ)} (hps : ∀ q ∈ ps, 0 < q.2)
    (hsum : (ps.map probVal).sum = 1) : probTraceOk ps (probTraceOf ps) = true := by
  have hne : ps ≠ [] := by
    rintro rfl
    simp at hsum
  have hprops := probTraceAux_props (0, 1) ps (by omega) hps (by simpa [probVal] using hsum)
  have hhd : ((probTraceAux (0, 1) ps).headD ((1, 1), (1, 1))).1.1 = 0 := by
    cases ps with
    | nil => exact absurd rfl hne
    | cons q ps => simp [probTraceAux]
  simp only [probTraceOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq, probPosDen, probTraceOf, probTraceAux_length]
  refine ⟨⟨⟨⟨⟨⟨fun he => hne (by
    have hl := probTraceAux_length (0, 1) ps
    rw [he] at hl
    exact List.eq_nil_of_length_eq_zero hl.symm),
    fun uv huv => ⟨(hprops.1 uv huv).1, (hprops.1 uv huv).2.1⟩⟩,
    decide_eq_true hhd⟩, trivial⟩,
    hprops.2.1⟩, ?_⟩, hprops.2.2⟩
  cases ps with
  | nil => exact absurd rfl hne
  | cons q ps => simp [probTraceAux, probTraceAux_length]

private def ratAddProbMul (u : RatCode) (q : ℕ × ℕ) (r : RatCode) : RatCode :=
  ((u.1.1 * (q.2 * r.2) + q.1 * r.1.1 * u.2,
    u.1.2 * (q.2 * r.2) + q.1 * r.1.2 * u.2),
    u.2 * (q.2 * r.2))

private def ratTracePairs :
    RatCode → List ((ℕ × ℕ) × RatCode) → List (RatCode × RatCode) × RatCode
  | u, [] => ([], u)
  | u, (q, r) :: rest =>
    let v := ratAddProbMul u q r
    let res := ratTracePairs v rest
    ((u, v) :: res.1, res.2)

private theorem ratTracePairs_length (u : RatCode) (qs : List ((ℕ × ℕ) × RatCode)) :
    (ratTracePairs u qs).1.length = qs.length := by
  induction qs generalizing u with
  | nil => rfl
  | cons qr qs ih => simp [ratTracePairs, ih]

private theorem ratTracePairs_props : ∀ (u : RatCode) (qs : List ((ℕ × ℕ) × RatCode)) (k M : ℕ),
    0 < u.2 → u.1.1 ≤ k * M * u.2 → u.1.2 ≤ k * M * u.2 →
    (∀ qr ∈ qs, 0 < qr.1.2 ∧ 0 < qr.2.2 ∧ qr.1.1 ≤ qr.1.2 ∧ qr.2.1.1 ≤ M ∧ qr.2.1.2 ≤ M) →
      let res := ratTracePairs u qs
      0 < res.2.2 ∧
      res.2.2 = u.2 * (qs.map fun qr => qr.1.2 * qr.2.2).prod ∧
      res.2.1.1 ≤ (k + qs.length) * M * res.2.2 ∧
      res.2.1.2 ≤ (k + qs.length) * M * res.2.2 ∧
      ratVal res.2 = ratVal u + (qs.map fun qr => probVal qr.1 * ratVal qr.2).sum ∧
      (∀ uv ∈ res.1, 0 < uv.1.2 ∧ 0 < uv.2.2 ∧
        uv.1.2 ≤ res.2.2 ∧ uv.2.2 ≤ res.2.2 ∧
        uv.1.1.1 ≤ (k + qs.length) * M * res.2.2 ∧ uv.1.1.2 ≤ (k + qs.length) * M * res.2.2 ∧
        uv.2.1.1 ≤ (k + qs.length) * M * res.2.2 ∧ uv.2.1.2 ≤ (k + qs.length) * M * res.2.2) ∧
      (∀ p ∈ qs.zip res.1, ratAddProbMulOk p.2.1 p.1.1 p.1.2 p.2.2 = true) ∧
      (∀ p ∈ res.1.zip (res.1.tail ++ [(res.2, res.2)]), ratEq p.1.2 p.2.1 = true)
  | u, [], k, M, hu, hu1, hu2, _ => by
    simp [ratTracePairs, hu, hu1, hu2]
  | u, (q, r) :: qs, k, M, hu, hu1, hu2, hqs => by
    obtain ⟨hq_pos, hr_pos, hq_le, hr1, hr2⟩ := hqs (q, r) (by simp)
    set v := ratAddProbMul u q r
    have hv_pos : 0 < v.2 := Nat.mul_pos hu (Nat.mul_pos hq_pos hr_pos)
    have hadd_ok : ratAddProbMulOk u q r v = true :=
      decide_eq_true (by dsimp only [v, ratAddProbMul]; ring)
    have hv_val : ratVal v = ratVal u + probVal q * ratVal r :=
      (ratAddProbMulOk_iff hu hq_pos hr_pos hv_pos).mp hadd_ok
    have hnum_step : ∀ {a b : ℕ}, a ≤ k * M * u.2 → b ≤ M →
        a * (q.2 * r.2) + q.1 * b * u.2 ≤ (k + 1) * M * v.2 := by
      intro a b ha hb
      have h1 : a * (q.2 * r.2) ≤ k * M * u.2 * (q.2 * r.2) := Nat.mul_le_mul_right _ ha
      have h2 : q.1 * b * u.2 ≤ q.2 * M * u.2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hq_le hb)
      have h3 : q.2 * M * u.2 ≤ q.2 * r.2 * M * u.2 :=
        Nat.mul_le_mul_right u.2 (Nat.mul_le_mul_right M (Nat.le_mul_of_pos_right _ hr_pos))
      change _ ≤ (k + 1) * M * (u.2 * (q.2 * r.2))
      nlinarith
    have hv1 : v.1.1 ≤ (k + 1) * M * v.2 := hnum_step hu1 hr1
    have hv2 : v.1.2 ≤ (k + 1) * M * v.2 := hnum_step hu2 hr2
    have ih := ratTracePairs_props v qs (k + 1) M hv_pos hv1 hv2
      (fun x hx => hqs x (by simp [hx]))
    dsimp only at ih
    obtain ⟨hres_pos, hres_den, hres1, hres2, hres_val, huvs, hstep, hchain⟩ := ih
    have hprod_pos : 0 < (qs.map fun qr => qr.1.2 * qr.2.2).prod :=
      List.prod_pos fun d hd => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
        have hx' := hqs x (List.mem_cons_of_mem _ hx)
        exact Nat.mul_pos hx'.1 hx'.2.1
    have hden_eq : (ratTracePairs v qs).2.2 =
        u.2 * (((q, r) :: qs).map fun qr => qr.1.2 * qr.2.2).prod := by
      rw [hres_den]
      simp only [v, ratAddProbMul, List.map_cons, List.prod_cons, mul_assoc]
    have hk_eq : k + 1 + qs.length = k + ((q, r) :: qs).length := by simp; omega
    dsimp only [ratTracePairs]
    refine ⟨hres_pos, hden_eq, hk_eq ▸ hres1, hk_eq ▸ hres2, ?_, ?_, ?_, ?_⟩
    · change ratVal (ratTracePairs v qs).2 = _
      rw [hres_val, hv_val]
      simp only [List.map_cons, List.sum_cons]
      ring
    · intro uv huv
      simp only [List.mem_cons] at huv
      rcases huv with rfl | huv
      · have hu_den_le : u.2 ≤ (ratTracePairs v qs).2.2 := by
          rw [hden_eq, List.map_cons, List.prod_cons]
          have : 1 ≤ q.2 * r.2 * (qs.map fun qr => qr.1.2 * qr.2.2).prod :=
            Nat.mul_pos (Nat.mul_pos hq_pos hr_pos) hprod_pos
          nlinarith
        have hv_den_le : v.2 ≤ (ratTracePairs v qs).2.2 := by
          rw [hres_den]
          exact Nat.le_mul_of_pos_right _ hprod_pos
        have hk_le : k ≤ k + ((q, r) :: qs).length := by simp only [List.length_cons]; omega
        have hk1_le : k + 1 ≤ k + ((q, r) :: qs).length := by simp only [List.length_cons]; omega
        refine ⟨hu, hv_pos, hu_den_le, hv_den_le, ?_, ?_, ?_, ?_⟩
        · exact hu1.trans (Nat.mul_le_mul (Nat.mul_le_mul_right M hk_le) hu_den_le)
        · exact hu2.trans (Nat.mul_le_mul (Nat.mul_le_mul_right M hk_le) hu_den_le)
        · exact hv1.trans (Nat.mul_le_mul (Nat.mul_le_mul_right M hk1_le) hv_den_le)
        · exact hv2.trans (Nat.mul_le_mul (Nat.mul_le_mul_right M hk1_le) hv_den_le)
      · simpa only [← hk_eq] using huvs uv huv
    · intro p hp
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hadd_ok
      · exact hstep p hp
    · intro p hp
      cases qs with
      | nil =>
        simp only [ratTracePairs, List.tail_cons, List.nil_append, List.zip_cons_cons,
          List.zip_nil_left, List.mem_singleton] at hp
        subst hp
        simp [ratEq]
      | cons qr' qs' =>
        simp only [ratTracePairs, List.tail_cons, List.cons_append, List.zip_cons_cons,
          List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp [ratEq]
        · exact hchain p hp

private def rowCertOf (i : DeterministicMechanismDesignDominantStrategiesInstance)
    (o : Mechanism i) (θ₁ : Fin i.2.1.1.length) : List Cell × RatCode :=
  let os := List.ofFn fun θ₂ : Fin i.2.2.1.1.length => (o θ₁ θ₂).1
  let vals := List.ofFn fun θ₂ : Fin i.2.2.1.1.length =>
    ((i.2.2.2.1.getD θ₁ []).getD θ₂ []).getD (o θ₁ θ₂).1 ((0, 0), 1)
  let res := ratTracePairs ((0, 0), 1) (i.2.2.1.1.zip vals)
  (os.zip (vals.zip res.1), res.2)

private def certOf (i : DeterministicMechanismDesignDominantStrategiesInstance)
    (o : Mechanism i) : Certificate :=
  let rowCells := List.ofFn fun θ₁ : Fin i.2.1.1.length => (rowCertOf i o θ₁).1
  let rowSums := List.ofFn fun θ₁ : Fin i.2.1.1.length => (rowCertOf i o θ₁).2
  let res := ratTracePairs ((0, 0), 1) (i.2.1.1.zip rowSums)
  (probTraceOf i.2.1.1, probTraceOf i.2.2.1.1, rowCells.zip (rowSums.zip res.1), res.2)

private theorem prob_le_of_wellFormed {m : ℕ} {a : AgentData} (hw : AgentWellFormed m a) :
    ∀ q ∈ a.1, q.1 ≤ q.2 := by
  intro q hq
  have hpos : 0 < q.2 := hw.1 q hq
  have hle : probVal q ≤ (a.1.map probVal).sum :=
    List.single_le_sum (fun x hx => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ (List.mem_map_of_mem hq)
  rw [hw.2.1] at hle
  have hpos' : (0 : ℚ) < q.2 := Nat.cast_pos.mpr hpos
  rw [probVal, div_le_one hpos'] at hle
  exact (Nat.cast_le (α := ℚ)).mp hle

private theorem weightedSumOk_complete {α : Type} (d : α) (ps : List (ℕ × ℕ)) (extras : List α)
    (vals : List RatCode) (hne : ps ≠ []) (he : extras.length = ps.length)
    (hv : vals.length = ps.length) (hps : ∀ q ∈ ps, 0 < q.2) (hp_le : ∀ q ∈ ps, q.1 ≤ q.2)
    (hvals : ∀ r ∈ vals, 0 < r.2) :
    let res := ratTracePairs ((0, 0), 1) (ps.zip vals)
    0 < res.2.2 ∧
    ratVal res.2 = ((ps.zip vals).map fun qr => probVal qr.1 * ratVal qr.2).sum ∧
    weightedSumOk d ps (extras.zip (vals.zip res.1)) res.2 = true := by
  let qs := ps.zip vals
  let M : ℕ := (vals.map fun r => r.1.1 + r.1.2).sum
  have hqs : ∀ qr ∈ qs, 0 < qr.1.2 ∧ 0 < qr.2.2 ∧ qr.1.1 ≤ qr.1.2 ∧
      qr.2.1.1 ≤ M ∧ qr.2.1.2 ≤ M := by
    intro qr hqr
    have h1 := (List.of_mem_zip hqr).1
    have h2 := (List.of_mem_zip hqr).2
    have hm : qr.2.1.1 + qr.2.1.2 ≤ M :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f := fun r : RatCode => r.1.1 + r.1.2) h2)
    exact ⟨hps _ h1, hvals _ h2, hp_le _ h1, by omega, by omega⟩
  have hrp := ratTracePairs_props ((0, 0), 1) qs 0 M (by omega) (by simp) (by simp) hqs
  dsimp only at hrp
  obtain ⟨hR_pos, -, -, -, hR_val, huvs, hstep, hchain⟩ := hrp
  set res := ratTracePairs ((0, 0), 1) qs
  have hres_len : res.1.length = ps.length := by
    rw [ratTracePairs_length]; simp [qs, hv]
  let xs := extras.zip (vals.zip res.1)
  have hxs_len : xs.length = ps.length := by simp [xs, he, hv, hres_len]
  have hxs_ne : xs ≠ [] := fun h => hne (List.eq_nil_of_length_eq_zero (by rw [← hxs_len, h]; rfl))
  have hres_ne : res.1 ≠ [] := fun h =>
    hne (List.eq_nil_of_length_eq_zero (by rw [← hres_len, h]; rfl))
  have hhd : (xs.headD (d, ((0, 0), 1), (((1, 0), 1), ((0, 0), 1)))).2.2.1 = ((0, 0), 1) := by
    cases hq : qs with
    | nil =>
      have hql := congrArg List.length hq
      simp only [qs, List.length_zip, hv, min_self, List.length_nil] at hql
      exact absurd (List.eq_nil_of_length_eq_zero hql) hne
    | cons qr qs' =>
      have hne_e : extras ≠ [] := fun h => hne (List.eq_nil_of_length_eq_zero (by
        rw [← he, h]; rfl))
      have hne_v : vals ≠ [] := fun h => hne (List.eq_nil_of_length_eq_zero (by
        rw [← hv, h]; rfl))
      rcases List.exists_cons_of_ne_nil hne_e with ⟨e0, es', he0⟩
      rcases List.exists_cons_of_ne_nil hne_v with ⟨v0, vs', hv0⟩
      simp [xs, res, hq, ratTracePairs, he0, hv0]
  refine ⟨hR_pos, by simpa [ratVal] using hR_val, ?_⟩
  change weightedSumOk d ps xs res.2 = true
  simp only [weightedSumOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq, ratPosDen]
  refine ⟨⟨⟨⟨⟨⟨hxs_ne, ?_⟩, by rw [hhd]⟩, hxs_len.symm⟩, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    have hval := (List.of_mem_zip (List.of_mem_zip hx).2).1
    have huv := (List.of_mem_zip (List.of_mem_zip hx).2).2
    exact ⟨⟨hvals _ hval, (huvs _ huv).1⟩, (huvs _ huv).2.1⟩
  · intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    have hj' : j < ps.length := by simp only [List.length_zip, hxs_len, min_self] at hj; exact hj
    have hmem : (qs[j]'(by simp [qs, hv, hj']), res.1[j]'(by rw [hres_len]; exact hj')) ∈
        qs.zip res.1 := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp [qs, hv, hres_len, hj'], by simp⟩
    simpa [qs, xs] using hstep _ hmem
  · cases hx : xs with
    | nil => exact absurd hx hxs_ne
    | cons _ _ => simp
  · intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    have hlen_t : (xs.tail ++ [(d, res.2, (res.2, res.2))]).length = ps.length := by
      cases hx : xs with
      | nil => exact absurd hx hxs_ne
      | cons _ ts =>
        have htl : ts.length + 1 = ps.length := by rw [← hxs_len, hx]; simp
        simp [htl]
    have hj' : j < ps.length := by
      simp only [List.length_zip, hxs_len, hlen_t, min_self] at hj; exact hj
    have hlen_rt : (res.1.tail ++ [(res.2, res.2)]).length = ps.length := by
      cases hr : res.1 with
      | nil => exact absurd hr hres_ne
      | cons _ ts =>
        have htl : ts.length + 1 = ps.length := by rw [← hres_len, hr]; simp
        simp [htl]
    have hmem : (res.1[j]'(by rw [hres_len]; exact hj'),
        (res.1.tail ++ [(res.2, res.2)])[j]'(by rw [hlen_rt]; exact hj')) ∈
        res.1.zip (res.1.tail ++ [(res.2, res.2)]) := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp [hres_len, hlen_rt, hj'], by simp⟩
    have hc := hchain _ hmem
    simp only [List.getElem_zip]
    have hget_left : (xs[j]'(by rw [hxs_len]; exact hj')).2.2.2 =
        (res.1[j]'(by rw [hres_len]; exact hj')).2 := by simp [xs]
    have hget_right : ((xs.tail ++ [(d, res.2, (res.2, res.2))])[j]'(
          by rw [hlen_t]; exact hj')).2.2.1 =
        ((res.1.tail ++ [(res.2, res.2)])[j]'(by rw [hlen_rt]; exact hj')).1 := by
      by_cases hlast : j + 1 < ps.length
      · rw [List.getElem_append_left (by rw [List.length_tail, hxs_len]; omega),
          List.getElem_append_left (by rw [List.length_tail, hres_len]; omega),
          List.getElem_tail, List.getElem_tail]
        simp [xs]
      · have hjeq : j = ps.length - 1 := by omega
        rw [List.getElem_append_right (by rw [List.length_tail, hxs_len]; omega),
          List.getElem_append_right (by rw [List.length_tail, hres_len]; omega)]
        simp [List.length_tail, hres_len, hjeq]
    rw [hget_left, hget_right]
    exact hc

private theorem check_complete {i : DeterministicMechanismDesignDominantStrategiesInstance}
    (hw : WellFormed i) {o : Mechanism i} (hic : IsDominantStrategyImplementation i o)
    (hgoal : ratVal i.2.2.2.2 ≤ expectedObjective i o) :
    check i (certOf i o) = true := by
  obtain ⟨m, a₁, a₂, g, G⟩ := i
  obtain ⟨hwf₁, hwf₂, hg_len, hg_rows, hG⟩ := hw
  dsimp only at o hic hgoal hwf₁ hwf₂ hg_len hg_rows hG ⊢
  have hn₁_ne : a₁.1 ≠ [] := by rintro h; have h1 := hwf₁.2.1; simp [h] at h1
  have hn₂_ne : a₂.1 ≠ [] := by rintro h; have h2 := hwf₂.2.1; simp [h] at h2
  have hp₁_le : ∀ q ∈ a₁.1, q.1 ≤ q.2 := prob_le_of_wellFormed hwf₁
  have hp₂_le : ∀ q ∈ a₂.1, q.1 ≤ q.2 := prob_le_of_wellFormed hwf₂
  -- Inner row properties
  have hrow_props : ∀ θ₁ : Fin a₁.1.length,
      let rc := rowCertOf (m, a₁, a₂, g, G) o θ₁
      rc.1.length = a₂.1.length ∧
      0 < rc.2.2 ∧
      ratVal rc.2 = ∑ θ₂ : Fin a₂.1.length,
        prior a₂ θ₂ * objective (m, a₁, a₂, g, G) θ₁ θ₂ (o θ₁ θ₂) ∧
      outerRowObjOk m (g[θ₁.1]'(by have := θ₁.isLt; omega))
        (rc.1, rc.2, (((0, 0), 1), ((0, 0), 1))) = true ∧
      weightedSumOk 0 a₂.1 rc.1 rc.2 = true ∧
      ∀ θ₂ : Fin a₂.1.length, (rc.1[θ₂.1]'(by
        simp [rc, rowCertOf, ratTracePairs_length])).1 = (o θ₁ θ₂).1 := by
    intro θ₁
    have hθ₁ : θ₁.1 < a₁.1.length := θ₁.isLt
    have hθ₁g : θ₁.1 < g.length := by omega
    have hglen : (g[θ₁.1]'hθ₁g).length = a₂.1.length := (hg_rows _ (List.getElem_mem hθ₁g)).1
    let os := List.ofFn fun θ₂ : Fin a₂.1.length => (o θ₁ θ₂).1
    let vals := List.ofFn fun θ₂ : Fin a₂.1.length =>
      ((g.getD θ₁ []).getD θ₂ []).getD (o θ₁ θ₂).1 ((0, 0), 1)
    have hvals_den : ∀ r ∈ vals, 0 < r.2 := by
      intro r hr
      simp only [vals, List.mem_ofFn] at hr
      obtain ⟨θ₂, rfl⟩ := hr
      have hθ₂g : θ₂.1 < (g[θ₁.1]'hθ₁g).length := by rw [hglen]; exact θ₂.2
      have hcol := (hg_rows _ (List.getElem_mem hθ₁g)).2 _ (List.getElem_mem hθ₂g)
      rw [List.getD_eq_getElem _ _ hθ₁g, List.getD_eq_getElem _ _ hθ₂g,
        List.getD_eq_getElem _ _ (by rw [hcol.1]; exact (o θ₁ θ₂).2)]
      exact hcol.2 _ (List.getElem_mem _)
    obtain ⟨hR_pos, hR_val, hrow_ok⟩ :=
      weightedSumOk_complete 0 a₂.1 os vals hn₂_ne (by simp [os]) (by simp [vals])
        hwf₂.1 hp₂_le hvals_den
    set res := ratTracePairs ((0, 0), 1) (a₂.1.zip vals)
    have hres_len : res.1.length = a₂.1.length := by
      rw [ratTracePairs_length]; simp [vals]
    have hcells_len : (os.zip (vals.zip res.1)).length = a₂.1.length := by
      simp [os, vals, hres_len]
    have hR_sum : ratVal res.2 = ∑ θ₂ : Fin a₂.1.length,
        prior a₂ θ₂ * objective (m, a₁, a₂, g, G) θ₁ θ₂ (o θ₁ θ₂) := by
      rw [hR_val,
        sum_zip_eq_fin_sum a₂.1 vals (fun q r => probVal q * ratVal r) (by simp [vals])]
      refine Finset.sum_congr rfl fun θ₂ _ => ?_
      simp [prior, objective, vals]
    change (os.zip (vals.zip res.1)).length = a₂.1.length ∧
      0 < res.2.2 ∧
      ratVal res.2 = ∑ θ₂ : Fin a₂.1.length,
        prior a₂ θ₂ * objective (m, a₁, a₂, g, G) θ₁ θ₂ (o θ₁ θ₂) ∧
      outerRowObjOk m (g[θ₁.1]'(by have := θ₁.isLt; omega))
        (os.zip (vals.zip res.1), res.2, (((0, 0), 1), ((0, 0), 1))) = true ∧
      weightedSumOk 0 a₂.1 (os.zip (vals.zip res.1)) res.2 = true ∧
      ∀ θ₂ : Fin a₂.1.length, ((os.zip (vals.zip res.1))[θ₂.1]'(by
        rw [hcells_len]; exact θ₂.2)).1 = (o θ₁ θ₂).1
    refine ⟨hcells_len, hR_pos, hR_sum, ?_, hrow_ok, fun θ₂ => by simp [os]⟩
    simp only [outerRowObjOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨by rw [hglen, hcells_len], fun p hp => ?_⟩
    rw [List.mem_iff_getElem] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    have hj₂ : j < a₂.1.length := by simp [hglen] at hj; omega
    let θ₂ : Fin a₂.1.length := ⟨j, hj₂⟩
    have hθ₂g : j < (g[θ₁.1]'hθ₁g).length := by rw [hglen]; exact hj₂
    have hcol := (hg_rows _ (List.getElem_mem hθ₁g)).2 _ (List.getElem_mem hθ₂g)
    simp only [List.getElem_zip, os, List.getElem_ofFn, cellObjOk, Bool.and_eq_true,
      decide_eq_true_eq, ratPosDen]
    have hval_eq : vals[j]'(by simp only [vals, List.length_ofFn]; exact hj₂) =
        (g[θ₁.1]'hθ₁g)[j].getD (o θ₁ θ₂).1 ((0, 0), 1) := by
      simp only [vals, θ₂, List.getElem_ofFn, List.getD_eq_getElem _ _ hθ₁g,
        List.getD_eq_getElem _ _ hθ₂g]
    refine ⟨⟨⟨(o θ₁ θ₂).2, by rw [hcol.1]; exact (o θ₁ θ₂).2⟩,
      hvals_den _ (List.getElem_mem _)⟩, ?_⟩
    change ratEq (vals[j]'(by simp only [vals, List.length_ofFn]; exact hj₂))
      ((g[θ₁.1]'hθ₁g)[j].getD (o θ₁ θ₂).1 ((0, 0), 1)) = true
    rw [hval_eq]
    simp [ratEq]
  -- Outer trace properties
  let rowCells := List.ofFn fun θ₁ : Fin a₁.1.length => (rowCertOf (m, a₁, a₂, g, G) o θ₁).1
  let rowSums := List.ofFn fun θ₁ : Fin a₁.1.length => (rowCertOf (m, a₁, a₂, g, G) o θ₁).2
  have hrowSums_den : ∀ r ∈ rowSums, 0 < r.2 := by
    intro r hr
    simp only [rowSums, List.mem_ofFn] at hr
    obtain ⟨θ₁, rfl⟩ := hr
    exact (hrow_props θ₁).2.1
  obtain ⟨hE_pos, hE_val, houter_ok⟩ :=
    weightedSumOk_complete ([] : List Cell) a₁.1 rowCells rowSums hn₁_ne
      (by simp [rowCells]) (by simp [rowSums]) hwf₁.1 hp₁_le hrowSums_den
  set ores := ratTracePairs ((0, 0), 1) (a₁.1.zip rowSums)
  have hores_len : ores.1.length = a₁.1.length := by
    rw [ratTracePairs_length]; simp [rowSums]
  let rows := rowCells.zip (rowSums.zip ores.1)
  have hrows_len : rows.length = a₁.1.length := by
    simp [rows, rowCells, rowSums, hores_len]
  have hget_row : ∀ θ₁ : Fin a₁.1.length,
      rows[θ₁.1]'(by rw [hrows_len]; exact θ₁.2) =
        ((rowCertOf (m, a₁, a₂, g, G) o θ₁).1, (rowCertOf (m, a₁, a₂, g, G) o θ₁).2,
          ores.1[θ₁.1]'(by rw [hores_len]; exact θ₁.2)) := by
    intro θ₁
    simp [rows, rowCells, rowSums]
  have hE_eq : ratVal ores.2 = expectedObjective (m, a₁, a₂, g, G) o := by
    rw [hE_val,
      sum_zip_eq_fin_sum a₁.1 rowSums (fun q r => probVal q * ratVal r) (by simp [rowSums]),
      expectedObjective]
    refine Finset.sum_congr rfl fun θ₁ _ => ?_
    simp only [rowSums, List.getElem_ofFn, (hrow_props θ₁).2.2.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ₂ _ => ?_
    simp only [prior, List.getD_eq_getElem _ _ θ₁.isLt, mul_assoc]
  have hratLe_util : ∀ {a : AgentData} (hwf : AgentWellFormed m a) (θ : Fin a.1.length)
      (k₁ k₂ : Fin m), utility a θ k₁ ≤ utility a θ k₂ →
        k₁.1 < (a.2[θ.1]'(by rw [hwf.2.2.1]; exact θ.2)).length ∧
        k₂.1 < (a.2[θ.1]'(by rw [hwf.2.2.1]; exact θ.2)).length ∧
        ratLe ((a.2[θ.1]'(by rw [hwf.2.2.1]; exact θ.2)).getD k₁.1 ((0, 0), 1))
          ((a.2[θ.1]'(by rw [hwf.2.2.1]; exact θ.2)).getD k₂.1 ((0, 0), 1)) = true := by
    intro a hwf θ k₁ k₂ hle
    have hθu : θ.1 < a.2.length := by rw [hwf.2.2.1]; exact θ.2
    have hrow := hwf.2.2.2 _ (List.getElem_mem hθu)
    have hpos : ∀ k : Fin m, 0 < ((a.2[θ.1]'hθu).getD k.1 ((0, 0), 1)).2 := fun k => by
      rw [List.getD_eq_getElem _ _ (by rw [hrow.1]; exact k.2)]
      exact hrow.2 _ (List.getElem_mem _)
    refine ⟨by rw [hrow.1]; exact k₁.2, by rw [hrow.1]; exact k₂.2,
      (ratLe_iff (hpos k₁) (hpos k₂)).mpr ?_⟩
    simpa only [utility, List.getD_eq_getElem _ _ hθu] using hle
  change check (m, a₁, a₂, g, G) (probTraceOf a₁.1, probTraceOf a₂.1, rows, ores.2) = true
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ratPosDen]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, hG⟩, hE_pos⟩, ?_⟩, ?_⟩, ?_⟩, houter_ok⟩, ?_⟩, ?_⟩, ?_⟩
  · -- `agentShapeOk m a₁`
    simp only [agentShapeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, probPosDen,
      ratPosDen]
    exact ⟨⟨⟨hwf₁.1, probTraceOf_ok hwf₁.1 hwf₁.2.1⟩, hwf₁.2.2.1.symm⟩, hwf₁.2.2.2⟩
  · -- `agentShapeOk m a₂`
    simp only [agentShapeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, probPosDen,
      ratPosDen]
    exact ⟨⟨⟨hwf₂.1, probTraceOf_ok hwf₂.1 hwf₂.2.1⟩, hwf₂.2.2.1.symm⟩, hwf₂.2.2.2⟩
  · -- `objTableOk`
    simp only [objTableOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ratPosDen]
    exact ⟨hg_len.symm, fun row hr => ⟨(hg_rows row hr).1.symm, (hg_rows row hr).2⟩⟩
  · -- `g.length = rows.length`
    exact hg_len.trans hrows_len.symm
  · -- `outerRowObjOk` for each `(g[θ₁], rows[θ₁])`
    intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    have hj₁ : j < a₁.1.length := by simp [hg_len] at hj; omega
    let θ₁ : Fin a₁.1.length := ⟨j, hj₁⟩
    simp only [List.getElem_zip]
    rw [hget_row θ₁]
    exact (hrow_props θ₁).2.2.2.1
  · -- `weightedSumOk` for each `r ∈ rows`
    intro r hr
    rw [List.mem_iff_getElem] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    have hj₁ : j < a₁.1.length := by rw [← hrows_len]; exact hj
    let θ₁ : Fin a₁.1.length := ⟨j, hj₁⟩
    rw [hget_row θ₁]
    exact (hrow_props θ₁).2.2.2.2.1
  · -- `ratLe G ores.2`
    exact (ratLe_iff hG hE_pos).mpr (by rw [hE_eq]; exact hgoal)
  · -- `ic1Ok`
    simp only [ic1Ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hwf₁.2.2.1.trans hrows_len.symm, fun p hp r' hr' => ?_⟩
    rw [List.mem_iff_getElem] at hp hr'
    obtain ⟨j₁, hj₁, rfl⟩ := hp; obtain ⟨j₁', hj₁', rfl⟩ := hr'
    have hj₁_lt : j₁ < a₁.1.length := by simp [hwf₁.2.2.1] at hj₁; omega
    have hj₁'_lt : j₁' < a₁.1.length := by rw [← hrows_len]; exact hj₁'
    let θ₁ : Fin a₁.1.length := ⟨j₁, hj₁_lt⟩
    let θ₁' : Fin a₁.1.length := ⟨j₁', hj₁'_lt⟩
    simp only [List.getElem_zip]
    rw [hget_row θ₁, hget_row θ₁']
    refine ⟨(hrow_props θ₁).1.trans (hrow_props θ₁').1.symm, fun cc hcc => ?_⟩
    rw [List.mem_iff_getElem] at hcc
    obtain ⟨j₂, hj₂, rfl⟩ := hcc
    have hj₂_lt : j₂ < a₂.1.length := by
      simp [(hrow_props θ₁).1, (hrow_props θ₁').1] at hj₂; omega
    let θ₂ : Fin a₂.1.length := ⟨j₂, hj₂_lt⟩
    simp only [List.getElem_zip]
    rw [(hrow_props θ₁).2.2.2.2.2 θ₂, (hrow_props θ₁').2.2.2.2.2 θ₂]
    obtain ⟨h1, h2, h3⟩ := hratLe_util hwf₁ θ₁ (o θ₁' θ₂) (o θ₁ θ₂) (hic.1 θ₁ θ₁' θ₂)
    exact ⟨⟨h1, h2⟩, h3⟩
  · -- `ic2Ok`
    simp only [ic2Ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    intro r hr
    rw [List.mem_iff_getElem] at hr
    obtain ⟨j₁, hj₁, rfl⟩ := hr
    have hj₁_lt : j₁ < a₁.1.length := by rw [← hrows_len]; exact hj₁
    let θ₁ : Fin a₁.1.length := ⟨j₁, hj₁_lt⟩
    rw [hget_row θ₁]
    refine ⟨hwf₂.2.2.1.trans (hrow_props θ₁).1.symm, fun p hp c' hc' => ?_⟩
    rw [List.mem_iff_getElem] at hp hc'
    obtain ⟨j₂, hj₂, rfl⟩ := hp; obtain ⟨j₂', hj₂', rfl⟩ := hc'
    have hj₂_lt : j₂ < a₂.1.length := by simp [hwf₂.2.2.1, (hrow_props θ₁).1] at hj₂; omega
    have hj₂'_lt : j₂' < a₂.1.length := by rw [← (hrow_props θ₁).1]; exact hj₂'
    let θ₂ : Fin a₂.1.length := ⟨j₂, hj₂_lt⟩
    let θ₂' : Fin a₂.1.length := ⟨j₂', hj₂'_lt⟩
    simp only [List.getElem_zip]
    rw [(hrow_props θ₁).2.2.2.2.2 θ₂, (hrow_props θ₁).2.2.2.2.2 θ₂']
    obtain ⟨h1, h2, h3⟩ := hratLe_util hwf₂ θ₂ (o θ₁ θ₂') (o θ₁ θ₂) (hic.2 θ₁ θ₂ θ₂')
    exact ⟨⟨h1, h2⟩, h3⟩

/-! ### The certificate is short -/

private theorem length_bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (as : List α) (L : ℕ)
    (h : ∀ a ∈ as, (bitEncode a).length ≤ L) :
    (bitEncode as).length ≤ as.length * (2 * L + 1) := by
  induction as with
  | nil =>
    change (0 : ℕ) ≤ _
    exact Nat.zero_le _
  | cons a as ih =>
    have ha := h a (by simp)
    have has := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_bitEncode_ratCode_le (r : RatCode) (B : ℕ)
    (h1 : r.1.1.size ≤ B) (h2 : r.1.2.size ≤ B) (h3 : r.2.size ≤ B) :
    (bitEncode r).length ≤ 7 * B + 3 := by
  rw [length_bitEncode_pair, BinaryNatEncoding.bitEncode_pair_nat_length,
    BinaryNatEncoding.length_bitEncode]
  omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem prod_le_two_pow_sum_size : ∀ (ds : List ℕ),
    ds.prod ≤ 2 ^ (ds.map Nat.size).sum
  | [] => by simp
  | d :: ds => by
    have h1 : d ≤ 2 ^ d.size := (Nat.size_le.mp le_rfl).le
    have h2 := prod_le_two_pow_sum_size ds
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul h1 h2

private theorem prob_den_size_le_decode {b : List Bool} {q : ℕ × ℕ} (h : bitDecode b = some q) :
    q.2.size ≤ b.length := by
  obtain ⟨p, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  have hs := size_decodeNat_le r
  rw [decode_nat_eq hr] at hs
  simp only [List.length_append, length_delimit]
  omega

private theorem rat_sizes_le_decode {b : List Bool} {r : RatCode} (h : bitDecode b = some r) :
    r.1.1.size ≤ b.length ∧ r.1.2.size ≤ b.length ∧ r.2.size ≤ b.length := by
  obtain ⟨⟨a, c⟩, d⟩ := r
  obtain ⟨p, dR, rfl, hp, hd⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨aR, bR, rfl, ha, hb⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hp
  have hsa := size_decodeNat_le aR; rw [decode_nat_eq ha] at hsa
  have hsb := size_decodeNat_le bR; rw [decode_nat_eq hb] at hsb
  have hsd := size_decodeNat_le dR; rw [decode_nat_eq hd] at hsd
  simp only [List.length_append, length_delimit]
  exact ⟨by omega, by omega, by omega⟩

private theorem rowCertOf_bounds {m : ℕ} {a₁ a₂ : AgentData}
    {g : List (List (List RatCode))} {G : RatCode} {X : ℕ}
    (hwf₂ : AgentWellFormed m a₂) (hg_len : g.length = a₁.1.length)
    (hg_rows : ∀ row ∈ g, row.length = a₂.1.length ∧
      ∀ col ∈ row, col.length = m ∧ ∀ r ∈ col, 0 < r.2)
    (hn₂_le : a₂.1.length ≤ X) (hm_size : m.size ≤ X + 1)
    (hp₂_prod : (a₂.1.map Prod.snd).prod ≤ 2 ^ X)
    (hg_col_sum : ∀ row ∈ g, (row.map fun col => (col.map fun r => r.2.size).sum).sum ≤ X)
    (hg_num_size : ∀ row ∈ g, ∀ col ∈ row, ∀ r ∈ col, r.1.1.size ≤ X ∧ r.1.2.size ≤ X)
    (o : Mechanism (m, a₁, a₂, g, G)) (θ₁ : Fin a₁.1.length) :
    let B := 8 * (X + 1) ^ 2
    let rc := rowCertOf (m, a₁, a₂, g, G) o θ₁
    rc.1.length ≤ X ∧
    0 < rc.2.2 ∧
    rc.2.2 ≤ 2 ^ (2 * X) ∧
    rc.2.1.1 < 2 ^ (4 * X) ∧
    rc.2.1.2 < 2 ^ (4 * X) ∧
    ∀ c ∈ rc.1, c.1.size ≤ X + 1 ∧
      c.2.1.1.1.size ≤ B ∧ c.2.1.1.2.size ≤ B ∧ c.2.1.2.size ≤ B ∧
      c.2.2.1.1.1.size ≤ B ∧ c.2.2.1.1.2.size ≤ B ∧ c.2.2.1.2.size ≤ B ∧
      c.2.2.2.1.1.size ≤ B ∧ c.2.2.2.1.2.size ≤ B ∧ c.2.2.2.2.size ≤ B := by
  intro B
  have hp₂_le : ∀ q ∈ a₂.1, q.1 ≤ q.2 := prob_le_of_wellFormed hwf₂
  have hθ₁ : θ₁.1 < a₁.1.length := θ₁.isLt
  have hθ₁g : θ₁.1 < g.length := by omega
  have hglen : (g[θ₁.1]'hθ₁g).length = a₂.1.length := (hg_rows _ (List.getElem_mem hθ₁g)).1
  let os := List.ofFn fun θ₂ : Fin a₂.1.length => (o θ₁ θ₂).1
  let vals := List.ofFn fun θ₂ : Fin a₂.1.length =>
    ((g.getD θ₁ []).getD θ₂ []).getD (o θ₁ θ₂).1 ((0, 0), 1)
  let qs := a₂.1.zip vals
  have hvals_mem : ∀ θ₂ : Fin a₂.1.length,
      vals[θ₂.1]'(by simp [vals]) ∈
        (g[θ₁.1]'hθ₁g)[θ₂.1]'(by rw [hglen]; exact θ₂.2) := by
    intro θ₂
    have hθ₂g : θ₂.1 < (g[θ₁.1]'hθ₁g).length := by rw [hglen]; exact θ₂.2
    have hcol := (hg_rows _ (List.getElem_mem hθ₁g)).2 _ (List.getElem_mem hθ₂g)
    simp only [vals, List.getElem_ofFn, List.getD_eq_getElem _ _ hθ₁g,
      List.getD_eq_getElem _ _ hθ₂g,
      List.getD_eq_getElem _ _ (show (o θ₁ θ₂).1 < ((g[θ₁.1]'hθ₁g)[θ₂.1]'hθ₂g).length by
        rw [hcol.1]; exact (o θ₁ θ₂).2)]
    exact List.getElem_mem _
  have hvals_props : ∀ r ∈ vals, 0 < r.2 ∧ r.1.1 ≤ 2 ^ X ∧ r.1.2 ≤ 2 ^ X ∧
      r.1.1.size ≤ X ∧ r.1.2.size ≤ X ∧ r.2.size ≤ X := by
    intro r hr
    rw [List.mem_iff_getElem] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    have hj₂ : j < a₂.1.length := by simp only [vals, List.length_ofFn] at hj; exact hj
    let θ₂ : Fin a₂.1.length := ⟨j, hj₂⟩
    have hθ₂g : j < (g[θ₁.1]'hθ₁g).length := by rw [hglen]; exact hj₂
    have hmem := hvals_mem θ₂
    have hcol := (hg_rows _ (List.getElem_mem hθ₁g)).2 _ (List.getElem_mem hθ₂g)
    have hns := hg_num_size _ (List.getElem_mem hθ₁g) _ (List.getElem_mem hθ₂g) _ hmem
    have hds : (vals[j]'(by simp only [vals, List.length_ofFn]; exact hj₂)).2.size ≤ X :=
      (List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f := fun r : RatCode => r.2.size) hmem)).trans
        ((List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem
          (f := fun col : List RatCode => (col.map fun r => r.2.size).sum)
          (List.getElem_mem hθ₂g))).trans (hg_col_sum _ (List.getElem_mem hθ₁g)))
    exact ⟨hcol.2 _ hmem, (Nat.size_le.mp hns.1).le, (Nat.size_le.mp hns.2).le,
      hns.1, hns.2, hds⟩
  have hvals_sum_size : (vals.map fun r => r.2.size).sum ≤ X := by
    have hle : ∀ (l₁ : List RatCode) (l₂ : List (List RatCode)) (_ : l₁.length = l₂.length),
        (∀ j (hj : j < l₁.length), l₁[j] ∈ l₂[j]'(by omega)) →
        (l₁.map fun r => r.2.size).sum ≤
          (l₂.map fun col => (col.map fun r => r.2.size).sum).sum := by
      intro l₁
      induction l₁ with
      | nil => intro _ _ _; simp
      | cons r l₁ ih =>
        intro l₂ hlen hmem
        cases l₂ with
        | nil => simp at hlen
        | cons col l₂ =>
          have h1 : r.2.size ≤ (col.map fun r => r.2.size).sum :=
            List.single_le_sum (fun _ _ => Nat.zero_le _) _
              (List.mem_map_of_mem (f := fun r : RatCode => r.2.size) (hmem 0 (by simp)))
          have hlen' : l₁.length = l₂.length := by simpa using hlen
          have h2 := ih l₂ hlen' fun j hj => by
            have h := hmem (j + 1) (by simp only [List.length_cons]; omega)
            simpa only [List.getElem_cons_succ] using h
          simp only [List.map_cons, List.sum_cons]
          omega
    exact (hle vals (g[θ₁.1]'hθ₁g) (by simp [vals, hglen]) fun j hj => by
      have hj₂ : j < a₂.1.length := by simp only [vals, List.length_ofFn] at hj; exact hj
      exact hvals_mem ⟨j, hj₂⟩).trans (hg_col_sum _ (List.getElem_mem hθ₁g))
  have hvals_prod : (vals.map Prod.snd).prod ≤ 2 ^ X := by
    calc (vals.map Prod.snd).prod
        ≤ 2 ^ ((vals.map Prod.snd).map Nat.size).sum := prod_le_two_pow_sum_size _
      _ = 2 ^ (vals.map fun r => r.2.size).sum := by simp [List.map_map, Function.comp_def]
      _ ≤ 2 ^ X := Nat.pow_le_pow_right (by decide) hvals_sum_size
  have hqs : ∀ qr ∈ qs, 0 < qr.1.2 ∧ 0 < qr.2.2 ∧ qr.1.1 ≤ qr.1.2 ∧
      qr.2.1.1 ≤ 2 ^ X ∧ qr.2.1.2 ≤ 2 ^ X := by
    intro qr hqr
    have h1 := (List.of_mem_zip hqr).1
    have h2 := (List.of_mem_zip hqr).2
    have hv := hvals_props _ h2
    exact ⟨hwf₂.1 _ h1, hv.1, hp₂_le _ h1, hv.2.1, hv.2.2.1⟩
  have hrp := ratTracePairs_props ((0, 0), 1) qs 0 (2 ^ X) (by omega) (by simp) (by simp) hqs
  dsimp only at hrp
  obtain ⟨hR_pos, hR_den, hR1, hR2, -, huvs, -, -⟩ := hrp
  set res := ratTracePairs ((0, 0), 1) qs
  have hR_den_le : res.2.2 ≤ 2 ^ (2 * X) := by
    rw [hR_den, one_mul, List.prod_map_mul]
    have hmap1 : qs.map (fun qr => qr.1.2) = a₂.1.map Prod.snd := by
      rw [← List.map_fst_zip (l₁ := a₂.1) (l₂ := vals) (by simp [vals]), List.map_map]
      rfl
    have hmap2 : qs.map (fun qr => qr.2.2) = vals.map Prod.snd := by
      rw [← List.map_snd_zip (l₁ := a₂.1) (l₂ := vals) (by simp [vals]), List.map_map]
      rfl
    rw [hmap1, hmap2, two_mul, pow_add]
    exact Nat.mul_le_mul hp₂_prod hvals_prod
  have hR_den_lt : res.2.2 < 2 ^ (2 * X + 1) :=
    lt_of_le_of_lt hR_den_le (Nat.pow_lt_pow_right (by decide) (by omega))
  have hqs_len : qs.length ≤ X := by simp [qs, vals, hn₂_le]
  have hmul_lt : (0 + qs.length) * 2 ^ X * res.2.2 < 2 ^ (4 * X) := by
    have hlen_lt : qs.length < 2 ^ X := lt_of_le_of_lt hqs_len (Nat.lt_two_pow_self)
    calc (0 + qs.length) * 2 ^ X * res.2.2
        = qs.length * 2 ^ X * res.2.2 := by simp
      _ ≤ qs.length * 2 ^ X * 2 ^ (2 * X) := Nat.mul_le_mul_left _ hR_den_le
      _ < 2 ^ X * 2 ^ X * 2 ^ (2 * X) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hlen_lt (by positivity))
            (by positivity)
      _ = 2 ^ (4 * X) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have h4X_le_B : 4 * X ≤ B := by simp only [B]; nlinarith
  have h2X1_le_B : 2 * X + 1 ≤ B := by simp only [B]; nlinarith
  change (os.zip (vals.zip res.1)).length ≤ X ∧ 0 < res.2.2 ∧ res.2.2 ≤ 2 ^ (2 * X) ∧
    res.2.1.1 < 2 ^ (4 * X) ∧ res.2.1.2 < 2 ^ (4 * X) ∧ _
  refine ⟨by simp [os, hn₂_le], hR_pos, hR_den_le, lt_of_le_of_lt hR1 hmul_lt,
    lt_of_le_of_lt hR2 hmul_lt, fun c hc => ?_⟩
  have hc1 := (List.of_mem_zip hc).1
  have hc2 := (List.of_mem_zip (List.of_mem_zip hc).2).1
  have hc3 := (List.of_mem_zip (List.of_mem_zip hc).2).2
  have ho_size : c.1.size ≤ X + 1 := by
    simp only [List.mem_ofFn] at hc1
    obtain ⟨θ₂, hθ₂⟩ := hc1
    rw [← hθ₂]
    exact (Nat.size_le_size (o θ₁ θ₂).2.le).trans hm_size
  have hv := hvals_props _ hc2
  have hu := huvs _ hc3
  refine ⟨ho_size, hv.2.2.2.1.trans (by omega), hv.2.2.2.2.1.trans (by omega),
    hv.2.2.2.2.2.trans (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.size_le.mpr (lt_of_le_of_lt hu.2.2.2.2.1 hmul_lt)).trans h4X_le_B
  · exact (Nat.size_le.mpr (lt_of_le_of_lt hu.2.2.2.2.2.1 hmul_lt)).trans h4X_le_B
  · exact (Nat.size_le.mpr (lt_of_le_of_lt hu.2.2.1 hR_den_lt)).trans h2X1_le_B
  · exact (Nat.size_le.mpr (lt_of_le_of_lt hu.2.2.2.2.2.2.1 hmul_lt)).trans h4X_le_B
  · exact (Nat.size_le.mpr (lt_of_le_of_lt hu.2.2.2.2.2.2.2 hmul_lt)).trans h4X_le_B
  · exact (Nat.size_le.mpr (lt_of_le_of_lt hu.2.2.2.1 hR_den_lt)).trans h2X1_le_B

private theorem length_certOf_le_of_decode {x : List Bool}
    {i : DeterministicMechanismDesignDominantStrategiesInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (o : Mechanism i) :
    (bitEncode (certOf i o)).length ≤ 50000 * (x.length + 1) ^ 4 := by
  obtain ⟨m, a₁, a₂, g, G⟩ := i
  obtain ⟨hwf₁, hwf₂, hg_len, hg_rows, -⟩ := hw
  dsimp only at o hwf₁ hwf₂ hg_len hg_rows ⊢
  obtain ⟨mR, x₁, rfl, hmR, hx₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨a₁R, x₂, rfl, ha₁R, hx₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx₁
  obtain ⟨a₂R, x₃, rfl, ha₂R, hx₃⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx₂
  obtain ⟨gR, GR, rfl, hgR, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx₃
  obtain ⟨p₁R, u₁R, rfl, hp₁R, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts ha₁R
  obtain ⟨p₂R, u₂R, rfl, hp₂R, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts ha₂R
  set X := (delimit mR ++ (delimit (delimit p₁R ++ u₁R) ++
    (delimit (delimit p₂R ++ u₂R) ++ (delimit gR ++ GR)))).length
  have hmR_le : mR.length ≤ X := by
    simp only [X, List.length_append, length_delimit]; omega
  have hp₁R_le : p₁R.length ≤ X := by
    simp only [X, List.length_append, length_delimit]; omega
  have hp₂R_le : p₂R.length ≤ X := by
    simp only [X, List.length_append, length_delimit]; omega
  have hgR_le : gR.length ≤ X := by
    simp only [X, List.length_append, length_delimit]; omega
  have hn₁_le : a₁.1.length ≤ X :=
    (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hp₁R).trans hp₁R_le
  have hn₂_le : a₂.1.length ≤ X :=
    (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hp₂R).trans hp₂R_le
  have hm_size : m.size ≤ X + 1 := by
    have := size_decodeNat_le mR
    rw [decode_nat_eq hmR] at this
    omega
  have hp₁_sum_size : (a₁.1.map fun q => q.2.size).sum ≤ X :=
    (sum_le_of_decode (fun q : ℕ × ℕ => q.2.size) (fun _ _ h => prob_den_size_le_decode h)
      hp₁R).trans hp₁R_le
  have hp₂_sum_size : (a₂.1.map fun q => q.2.size).sum ≤ X :=
    (sum_le_of_decode (fun q : ℕ × ℕ => q.2.size) (fun _ _ h => prob_den_size_le_decode h)
      hp₂R).trans hp₂R_le
  have hp₁_prod : (a₁.1.map Prod.snd).prod ≤ 2 ^ X := by
    calc (a₁.1.map Prod.snd).prod
        ≤ 2 ^ ((a₁.1.map Prod.snd).map Nat.size).sum := prod_le_two_pow_sum_size _
      _ = 2 ^ (a₁.1.map fun q => q.2.size).sum := by simp [List.map_map, Function.comp_def]
      _ ≤ 2 ^ X := Nat.pow_le_pow_right (by decide) hp₁_sum_size
  have hp₂_prod : (a₂.1.map Prod.snd).prod ≤ 2 ^ X := by
    calc (a₂.1.map Prod.snd).prod
        ≤ 2 ^ ((a₂.1.map Prod.snd).map Nat.size).sum := prod_le_two_pow_sum_size _
      _ = 2 ^ (a₂.1.map fun q => q.2.size).sum := by simp [List.map_map, Function.comp_def]
      _ ≤ 2 ^ X := Nat.pow_le_pow_right (by decide) hp₂_sum_size
  have hg_sum3 : ∀ (f : RatCode → ℕ), (∀ rR r, bitDecode rR = some r → f r ≤ rR.length) →
      (g.map fun row => (row.map fun col => (col.map f).sum).sum).sum ≤ X := fun f hf =>
    (sum_le_of_decode _ (fun _ _ hrow =>
      sum_le_of_decode _ (fun _ _ hcol => sum_le_of_decode _ hf hcol) hrow) hgR).trans hgR_le
  have hg_col_sum : ∀ row ∈ g, (row.map fun col => (col.map fun r => r.2.size).sum).sum ≤ X := by
    have hall := hg_sum3 (fun r => r.2.size) (fun _ _ h => (rat_sizes_le_decode h).2.2)
    intro row hrow
    exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem
      (f := fun row : List (List RatCode) =>
        (row.map fun col => (col.map fun r => r.2.size).sum).sum) hrow)).trans hall
  have hg_num_size : ∀ row ∈ g, ∀ col ∈ row, ∀ r ∈ col, r.1.1.size ≤ X ∧ r.1.2.size ≤ X := by
    have hle3 : ∀ (f : RatCode → ℕ),
        (g.map fun row => (row.map fun col => (col.map f).sum).sum).sum ≤ X →
        ∀ row ∈ g, ∀ col ∈ row, ∀ r ∈ col, f r ≤ X := fun f hf row hrow col hcol r hr =>
      (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := f) hr)).trans
        ((List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem
          (f := fun col : List RatCode => (col.map f).sum) hcol)).trans
          ((List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem
            (f := fun row : List (List RatCode) =>
              (row.map fun col => (col.map f).sum).sum) hrow)).trans hf))
    exact fun row hrow col hcol r hr =>
      ⟨hle3 (fun r => r.1.1.size) (hg_sum3 _ fun _ _ h => (rat_sizes_le_decode h).1)
        row hrow col hcol r hr,
       hle3 (fun r => r.1.2.size) (hg_sum3 _ fun _ _ h => (rat_sizes_le_decode h).2.1)
        row hrow col hcol r hr⟩
  set B : ℕ := 8 * (X + 1) ^ 2
  have hB_def : B = 8 * (X + 1) ^ 2 := rfl
  have hX1_sq : X + 1 ≤ (X + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos X)
  have h1_sq : 1 ≤ (X + 1) ^ 2 := Nat.one_le_pow 2 (X + 1) (Nat.succ_pos X)
  have hB_ge : 8 ≤ B := by omega
  have hX1_B : X + 1 ≤ B := by omega
  have h4X_B : 4 * X ≤ B := by omega
  have h2X1_B : 2 * X + 1 ≤ B := by omega
  have hsq : X * X ≤ (X + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (Nat.le_succ X) (Nat.le_succ X)
  have h2sq : 2 * X * X = 2 * (X * X) := by ring
  have hB_exp : X + 4 * X + (2 * X * X + X) ≤ B := by omega
  have hE_exp : 2 * X * X + X < B := by omega
  have hP_len : ∀ (ps : List (ℕ × ℕ)), (∀ q ∈ ps, 0 < q.2) → (ps.map probVal).sum = 1 →
      ps.length ≤ X → (ps.map Prod.snd).prod ≤ 2 ^ X →
      (bitEncode (probTraceOf ps)).length ≤ X * (18 * (X + 1) + 9) := by
    intro ps hden hsum hlen hprod
    have hprod_lt : (ps.map Prod.snd).prod < 2 ^ (X + 1) :=
      lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by decide) (by omega))
    have hp := (probTraceAux_props (0, 1) ps (by omega) hden
      (by simpa [probVal] using hsum)).1
    have hl := length_bitEncode_list_le (probTraceOf ps) (9 * (X + 1) + 4) fun uv huv => by
      obtain ⟨-, -, h1, h2, h3, h4⟩ := hp uv huv
      simp only [one_mul] at h3 h4
      have hs1 : uv.1.1.size ≤ X + 1 := Nat.size_le.mpr (lt_of_le_of_lt (h1.trans h3) hprod_lt)
      have hs2 : uv.1.2.size ≤ X + 1 := Nat.size_le.mpr (lt_of_le_of_lt h3 hprod_lt)
      have hs3 : uv.2.1.size ≤ X + 1 := Nat.size_le.mpr (lt_of_le_of_lt (h2.trans h4) hprod_lt)
      have hs4 : uv.2.2.size ≤ X + 1 := Nat.size_le.mpr (lt_of_le_of_lt h4 hprod_lt)
      rw [length_bitEncode_pair, BinaryNatEncoding.bitEncode_pair_nat_length,
        BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    rw [probTraceOf, probTraceAux_length] at hl
    have heq : 2 * (9 * (X + 1) + 4) + 1 = 18 * (X + 1) + 9 := by omega
    rw [heq] at hl
    exact hl.trans (Nat.mul_le_mul_right _ hlen)
  have hP₁_len : (bitEncode (probTraceOf a₁.1)).length ≤ X * (18 * (X + 1) + 9) :=
    hP_len a₁.1 hwf₁.1 hwf₁.2.1 hn₁_le hp₁_prod
  have hP₂_len : (bitEncode (probTraceOf a₂.1)).length ≤ X * (18 * (X + 1) + 9) :=
    hP_len a₂.1 hwf₂.1 hwf₂.2.1 hn₂_le hp₂_prod
  have hp₁_le : ∀ q ∈ a₁.1, q.1 ≤ q.2 := prob_le_of_wellFormed hwf₁
  have hrow_size := fun θ₁ => rowCertOf_bounds hwf₂ hg_len hg_rows hn₂_le hm_size hp₂_prod
    hg_col_sum hg_num_size o θ₁
  let rowCells := List.ofFn fun θ₁ : Fin a₁.1.length => (rowCertOf (m, a₁, a₂, g, G) o θ₁).1
  let rowSums := List.ofFn fun θ₁ : Fin a₁.1.length => (rowCertOf (m, a₁, a₂, g, G) o θ₁).2
  let oqs := a₁.1.zip rowSums
  have hoqs : ∀ qr ∈ oqs, 0 < qr.1.2 ∧ 0 < qr.2.2 ∧ qr.1.1 ≤ qr.1.2 ∧
      qr.2.1.1 ≤ 2 ^ (4 * X) ∧ qr.2.1.2 ≤ 2 ^ (4 * X) := by
    intro qr hqr
    have h1 := (List.of_mem_zip hqr).1
    have h2 := (List.of_mem_zip hqr).2
    simp only [rowSums, List.mem_ofFn] at h2
    obtain ⟨θ₁, hθ₁⟩ := h2
    rw [← hθ₁]
    have hr := hrow_size θ₁
    exact ⟨hwf₁.1 _ h1, hr.2.1, hp₁_le _ h1, hr.2.2.2.1.le, hr.2.2.2.2.1.le⟩
  have horp := ratTracePairs_props ((0, 0), 1) oqs 0 (2 ^ (4 * X)) (by omega) (by simp)
    (by simp) hoqs
  dsimp only at horp
  obtain ⟨-, hE_den, hE1, hE2, -, houvs, -, -⟩ := horp
  set ores := ratTracePairs ((0, 0), 1) oqs
  have hrowSums_prod : (rowSums.map Prod.snd).prod ≤ 2 ^ (2 * X * X) := by
    have hle := List.prod_le_pow_length (rowSums.map Prod.snd) (2 ^ (2 * X)) fun d hd => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
      simp only [rowSums, List.mem_ofFn] at hr
      obtain ⟨θ₁, rfl⟩ := hr
      exact (hrow_size θ₁).2.2.1
    rw [List.length_map, List.length_ofFn, ← pow_mul] at hle
    exact hle.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hn₁_le))
  have hE_den_le : ores.2.2 ≤ 2 ^ (2 * X * X + X) := by
    rw [hE_den, one_mul, List.prod_map_mul]
    have hmap1 : oqs.map (fun qr => qr.1.2) = a₁.1.map Prod.snd := by
      rw [← List.map_fst_zip (l₁ := a₁.1) (l₂ := rowSums) (by simp [rowSums]), List.map_map]
      rfl
    have hmap2 : oqs.map (fun qr => qr.2.2) = rowSums.map Prod.snd := by
      rw [← List.map_snd_zip (l₁ := a₁.1) (l₂ := rowSums) (by simp [rowSums]), List.map_map]
      rfl
    rw [hmap1, hmap2, add_comm, pow_add]
    exact Nat.mul_le_mul hp₁_prod hrowSums_prod
  have hoqs_len : oqs.length ≤ X := by simp [oqs, rowSums, hn₁_le]
  have homul_lt : (0 + oqs.length) * 2 ^ (4 * X) * ores.2.2 < 2 ^ B := by
    have hlen_lt : oqs.length < 2 ^ X := lt_of_le_of_lt hoqs_len (Nat.lt_two_pow_self)
    calc (0 + oqs.length) * 2 ^ (4 * X) * ores.2.2
        = oqs.length * 2 ^ (4 * X) * ores.2.2 := by simp
      _ ≤ oqs.length * 2 ^ (4 * X) * 2 ^ (2 * X * X + X) := Nat.mul_le_mul_left _ hE_den_le
      _ < 2 ^ X * 2 ^ (4 * X) * 2 ^ (2 * X * X + X) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hlen_lt (by positivity))
            (by positivity)
      _ = 2 ^ (X + 4 * X + (2 * X * X + X)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB_exp
  have hE_den_B : ores.2.2 < 2 ^ B :=
    lt_of_le_of_lt hE_den_le (Nat.pow_lt_pow_right (by decide) hE_exp)
  have hE_len : (bitEncode ores.2).length ≤ 7 * B + 3 :=
    length_bitEncode_ratCode_le ores.2 B
      (Nat.size_le.mpr (lt_of_le_of_lt hE1 homul_lt))
      (Nat.size_le.mpr (lt_of_le_of_lt hE2 homul_lt))
      (Nat.size_le.mpr hE_den_B)
  let rows := rowCells.zip (rowSums.zip ores.1)
  have hrows_len_le : rows.length ≤ X := by simp [rows, rowCells, hn₁_le]
  have hcell_len : ∀ θ₁ : Fin a₁.1.length, ∀ c ∈ (rowCertOf (m, a₁, a₂, g, G) o θ₁).1,
      (bitEncode c).length ≤ 55 * B := by
    intro θ₁ c hc
    obtain ⟨co, cv, cu1, cu2⟩ := c
    obtain ⟨ho, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := (hrow_size θ₁).2.2.2.2.2 _ hc
    dsimp only at ho
    have hrc1 := length_bitEncode_ratCode_le cv B h1 h2 h3
    have hrc2 := length_bitEncode_ratCode_le cu1 B h4 h5 h6
    have hrc3 := length_bitEncode_ratCode_le cu2 B h7 h8 h9
    rw [length_bitEncode_pair co, length_bitEncode_pair cv, length_bitEncode_pair cu1,
      BinaryNatEncoding.length_bitEncode]
    omega
  have horow_len : ∀ orow ∈ rows, (bitEncode orow).length ≤ 280 * (X + 1) * B := by
    intro orow horow
    have h1 := (List.of_mem_zip horow).1
    have h2 := (List.of_mem_zip (List.of_mem_zip horow).2).1
    have h3 := (List.of_mem_zip (List.of_mem_zip horow).2).2
    simp only [rowCells, List.mem_ofFn] at h1
    obtain ⟨θ₁, hθ₁_eq⟩ := h1
    simp only [rowSums, List.mem_ofFn] at h2
    obtain ⟨θ₁', hθ₁'_eq⟩ := h2
    obtain ⟨oc, os, ou1, ou2⟩ := orow
    dsimp only at hθ₁_eq hθ₁'_eq h3
    have hcl : (bitEncode oc).length ≤ X * (110 * B + 1) := by
      rw [← hθ₁_eq]
      calc (bitEncode (rowCertOf (m, a₁, a₂, g, G) o θ₁).1).length
          ≤ (rowCertOf (m, a₁, a₂, g, G) o θ₁).1.length * (2 * (55 * B) + 1) :=
            length_bitEncode_list_le _ (55 * B) (hcell_len θ₁)
        _ = (rowCertOf (m, a₁, a₂, g, G) o θ₁).1.length * (110 * B + 1) := by ring
        _ ≤ X * (110 * B + 1) := Nat.mul_le_mul_right _ (hrow_size θ₁).1
    have hcl' : (bitEncode oc).length ≤ 111 * (X + 1) * B := by
      calc (bitEncode oc).length
          ≤ X * (110 * B + 1) := hcl
        _ ≤ (X + 1) * (111 * B) := Nat.mul_le_mul (Nat.le_succ X) (by omega)
        _ = 111 * (X + 1) * B := by ring
    have hr_len : (bitEncode os).length ≤ 7 * B + 3 := by
      rw [← hθ₁'_eq]
      have hr := hrow_size θ₁'
      exact length_bitEncode_ratCode_le _ B
        ((Nat.size_le.mpr hr.2.2.2.1).trans h4X_B)
        ((Nat.size_le.mpr hr.2.2.2.2.1).trans h4X_B)
        ((Nat.size_le.mpr (lt_of_le_of_lt hr.2.2.1
          (Nat.pow_lt_pow_right (by decide) (by omega)))).trans h2X1_B)
    have hu := houvs _ h3
    have hu1_len : (bitEncode ou1).length ≤ 7 * B + 3 :=
      length_bitEncode_ratCode_le _ B
        (Nat.size_le.mpr (lt_of_le_of_lt hu.2.2.2.2.1 homul_lt))
        (Nat.size_le.mpr (lt_of_le_of_lt hu.2.2.2.2.2.1 homul_lt))
        (Nat.size_le.mpr (lt_of_le_of_lt hu.2.2.1 hE_den_B))
    have hu2_len : (bitEncode ou2).length ≤ 7 * B + 3 :=
      length_bitEncode_ratCode_le _ B
        (Nat.size_le.mpr (lt_of_le_of_lt hu.2.2.2.2.2.2.1 homul_lt))
        (Nat.size_le.mpr (lt_of_le_of_lt hu.2.2.2.2.2.2.2 homul_lt))
        (Nat.size_le.mpr (lt_of_le_of_lt hu.2.2.2.1 hE_den_B))
    have hB_le : B ≤ (X + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos X)
    have h111 : 111 * (X + 1) * B = 111 * ((X + 1) * B) := by ring
    have h280 : 280 * (X + 1) * B = 280 * ((X + 1) * B) := by ring
    rw [length_bitEncode_pair oc, length_bitEncode_pair os, length_bitEncode_pair ou1]
    omega
  have hrows_enc : (bitEncode rows).length ≤ X * (560 * (X + 1) * B + 1) := by
    calc (bitEncode rows).length
        ≤ rows.length * (2 * (280 * (X + 1) * B) + 1) :=
          length_bitEncode_list_le rows (280 * (X + 1) * B) horow_len
      _ = rows.length * (560 * (X + 1) * B + 1) := by ring
      _ ≤ X * (560 * (X + 1) * B + 1) := Nat.mul_le_mul_right _ hrows_len_le
  -- Final assembly with explicit arithmetic (avoids degree-4 nonlinear solver overhead)
  change (bitEncode (probTraceOf a₁.1, probTraceOf a₂.1, rows, ores.2)).length ≤
    50000 * (X + 1) ^ 4
  rw [length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair]
  set Y := X + 1
  have hB_eq : B = 8 * Y ^ 2 := rfl
  have hY_ge : 1 ≤ Y := Nat.succ_le_succ (Nat.zero_le X)
  have hY2_ge : 1 ≤ Y ^ 2 := Nat.one_le_pow 2 Y hY_ge
  have hY3_ge : 1 ≤ Y ^ 3 := Nat.one_le_pow 3 Y hY_ge
  have hY2_le_Y4 : Y ^ 2 ≤ Y ^ 4 := Nat.pow_le_pow_right hY_ge (by decide)
  have hY3_le_Y4 : Y ^ 3 ≤ Y ^ 4 := Nat.pow_le_pow_right hY_ge (by decide)
  have hP_Y : ∀ {n : ℕ}, n ≤ X * (18 * Y + 9) → n ≤ 27 * Y ^ 2 := fun h => by
    have : X * (18 * Y + 9) ≤ Y * (18 * Y + 9 * Y) := Nat.mul_le_mul (by omega) (by omega)
    have : Y * (18 * Y + 9 * Y) = 27 * Y ^ 2 := by ring
    omega
  have hP₁_Y := hP_Y hP₁_len
  have hP₂_Y := hP_Y hP₂_len
  have hrows_Y : (bitEncode rows).length ≤ 4481 * Y ^ 4 := by
    have h1 : X * (560 * Y * B + 1) ≤ Y * (560 * Y * (8 * Y ^ 2) + Y ^ 3) := by
      rw [hB_eq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : Y * (560 * Y * (8 * Y ^ 2) + Y ^ 3) = 4481 * Y ^ 4 := by ring
    omega
  have hE_Y : (bitEncode ores.2).length ≤ 59 * Y ^ 2 := by rw [hB_eq] at hE_len; omega
  omega

/-! ### The check on raw bit strings -/

private theorem decode_list_isEmpty {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) : x.isEmpty = as.isEmpty := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hx := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hlen := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some bitDecode hm
  cases bs with
  | nil =>
    have has : as = [] := List.eq_nil_of_length_eq_zero hlen
    subst has hx
    rfl
  | cons b bs =>
    have has : as ≠ [] := fun he => by rw [he] at hlen; simp at hlen
    subst hx
    cases b <;> cases as <;> simp_all [delimit]

private theorem decode_list_cons_fields {α : Type} [BitstringEncoding α] {x : List Bool}
    {a : α} {as : List α} (h : bitDecode (α := List α) x = some (a :: as)) :
    bitDecode (α := α) (firstFrame x) = some a ∧
      bitDecode (α := List α) (afterFrame x) = some as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some (a :: as) at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  cases bs with
  | nil => simp at hm
  | cons b bs =>
    have hx := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
    rw [List.map_cons, List.flatten_cons] at hx
    subst hx
    simp only [firstFrame_delimit, afterFrame_delimit]
    change bitDecode (α := List α) (delimit b ++ (bs.map delimit).flatten) = some (a :: as) at h
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit] at h
    obtain ⟨a', ha', h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as', has', heq⟩ := Option.map_eq_some_iff.mp h'
    cases heq
    exact ⟨ha', has'⟩

private theorem decode_list_append_frame {α : Type} [BitstringEncoding α] {x p : List Bool}
    {as : List α} {a : α} (hx : bitDecode (α := List α) x = some as)
    (hp : bitDecode (α := α) p = some a) :
    bitDecode (α := List α) (x ++ delimit p) = some (as ++ [a]) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hxs := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  subst hxs
  clear hb hx
  induction bs generalizing as with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    simp only [List.map_nil, List.flatten_nil, List.nil_append]
    rw [← List.append_nil (delimit p), Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hp]
    rfl
  | cons b bs ih =>
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases hb' : bitDecode (α := α) b with
    | none => simp [hb'] at hm
    | some y =>
      cases hbs : bs.mapM (bitDecode (α := α)) with
      | none => simp [hb', hbs] at hm
      | some ys =>
        simp only [hb', hbs, Option.pure_def, Option.some.injEq] at hm
        subst hm
        simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append]
        rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hb']
        simp only [Option.bind_some, ih hbs, Option.map_some]

private def probPosDenRaw (q : List Bool) : Bool := !(afterFrame q).isEmpty
private def ratPosDenRaw (r : List Bool) : Bool := !(rD r).isEmpty

private def probEndFrame : List Bool :=
  delimit (bitEncode (((1, 1), (1, 1)) : (ℕ × ℕ) × (ℕ × ℕ)))

private def cellEndFrame (RR : List Bool) : List Bool :=
  delimit (delimit [] ++ (delimit RR ++ (delimit RR ++ RR)))

private def probTraceOkRaw (psR trR : List Bool) : Bool :=
  !trR.isEmpty &&
  allF (fun _ uv => probPosDenRaw (firstFrame uv) && probPosDenRaw (afterFrame uv)) [] trR &&
  (firstFrame (firstFrame (firstFrame trR))).isEmpty &&
  all2 (fun _ q uv => probAddOkRaw (firstFrame uv) q (afterFrame uv)) [] psR trR &&
  all2 (fun _ uv₁ uv₂ => probEqRaw (afterFrame uv₁) (firstFrame uv₂)) []
    trR (afterFrame trR ++ probEndFrame)

private def agentShapeOkRaw (mR aR trR : List Bool) : Bool :=
  allF (fun _ q => probPosDenRaw q) [] (firstFrame aR) &&
  probTraceOkRaw (firstFrame aR) trR &&
  all2 (fun _ _ _ => true) [] (firstFrame aR) (afterFrame aR) &&
  allF (fun mF row => frameCountEq mF row && allF (fun _ r => ratPosDenRaw r) [] row)
    mR (afterFrame aR)

private def objTableOkRaw (mR p₁R p₂R gR : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] p₁R gR &&
  allF (fun c row =>
    all2 (fun _ _ _ => true) [] (firstFrame c) row &&
    allF (fun mF col => frameCountEq mF col && allF (fun _ r => ratPosDenRaw r) [] col)
      (afterFrame c) row) (delimit p₂R ++ mR) gR

private def cellObjOkRaw (mR colR cR : List Bool) : Bool :=
  decide (decodeNat (firstFrame cR) < decodeNat mR) &&
  frameLt (firstFrame cR) colR &&
  ratPosDenRaw (firstFrame (afterFrame cR)) &&
  ratEqRaw (firstFrame (afterFrame cR)) (frameAt (firstFrame cR) colR)

private def outerRowObjOkRaw (mR gRowR orowR : List Bool) : Bool :=
  all2 cellObjOkRaw mR gRowR (firstFrame orowR)

private def weightedSumOkRaw (psR xsR TR : List Bool) : Bool :=
  !xsR.isEmpty &&
  allF (fun _ r =>
    ratPosDenRaw (firstFrame (afterFrame r)) &&
    ratPosDenRaw (firstFrame (afterFrame (afterFrame r))) &&
    ratPosDenRaw (afterFrame (afterFrame (afterFrame r)))) [] xsR &&
  decide (decodeNat (rP (firstFrame (afterFrame (afterFrame (firstFrame xsR))))) =
    decodeNat (rN (firstFrame (afterFrame (afterFrame (firstFrame xsR)))))) &&
  all2 (fun _ q r =>
    ratAddProbMulOkRaw (firstFrame (afterFrame (afterFrame r))) q
      (firstFrame (afterFrame r)) (afterFrame (afterFrame (afterFrame r)))) [] psR xsR &&
  all2 (fun _ r₁ r₂ =>
    ratEqRaw (afterFrame (afterFrame (afterFrame r₁)))
      (firstFrame (afterFrame (afterFrame r₂)))) [] xsR (afterFrame xsR ++ cellEndFrame TR)

private def ic1PairRaw (uRowR c₁ c₂ : List Bool) : Bool :=
  frameLt (firstFrame c₂) uRowR && frameLt (firstFrame c₁) uRowR &&
  ratLeRaw (frameAt (firstFrame c₂) uRowR) (frameAt (firstFrame c₁) uRowR)

private def ic1OkRaw (u₁R rowsR : List Bool) : Bool :=
  all2 (fun allRows uRowR orowR =>
    allF (fun c orowR' => all2 ic1PairRaw (firstFrame c) (afterFrame c) (firstFrame orowR'))
      (delimit uRowR ++ firstFrame orowR) allRows) rowsR u₁R rowsR

private def ic2CellRaw (c c' : List Bool) : Bool :=
  let uRowR := firstFrame c
  let oR := afterFrame c
  frameLt (firstFrame c') uRowR && frameLt oR uRowR &&
  ratLeRaw (frameAt (firstFrame c') uRowR) (frameAt oR uRowR)

private def ic2OkRaw (u₂R rowsR : List Bool) : Bool :=
  allF (fun u₂F orowR =>
    all2 (fun cellsR uRowR c =>
      allF ic2CellRaw (delimit uRowR ++ firstFrame c) cellsR)
      (firstFrame orowR) u₂F (firstFrame orowR)) u₂R rowsR

private def checkRaw (x w : List Bool) : Bool :=
  let mR := firstFrame x
  let r₁ := afterFrame x
  let a₁R := firstFrame r₁
  let r₂ := afterFrame r₁
  let a₂R := firstFrame r₂
  let r₃ := afterFrame r₂
  let gR := firstFrame r₃
  let GR := afterFrame r₃
  let P₁R := firstFrame w
  let w₁ := afterFrame w
  let P₂R := firstFrame w₁
  let w₂ := afterFrame w₁
  let rowsR := firstFrame w₂
  let ER := afterFrame w₂
  agentShapeOkRaw mR a₁R P₁R &&
  agentShapeOkRaw mR a₂R P₂R &&
  objTableOkRaw mR (firstFrame a₁R) (firstFrame a₂R) gR &&
  ratPosDenRaw GR &&
  ratPosDenRaw ER &&
  all2 outerRowObjOkRaw mR gR rowsR &&
  allF (fun p₂F orowR => weightedSumOkRaw p₂F (firstFrame orowR) (firstFrame (afterFrame orowR)))
    (firstFrame a₂R) rowsR &&
  weightedSumOkRaw (firstFrame a₁R) rowsR ER &&
  ratLeRaw GR ER &&
  ic1OkRaw (afterFrame a₁R) rowsR &&
  ic2OkRaw (afterFrame a₂R) rowsR

/-- **The verifier.** The instance and the certificate decode, and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := DeterministicMechanismDesignDominantStrategiesInstance) q.1).isSome &&
  (bitDecode (α := Certificate) q.2).isSome &&
  checkRaw q.1 q.2

/-! ### The raw check agrees with the decoded check -/

private theorem decode_pair_delimit {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (ha : bitDecode p = some a) (hb : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p', r') => match bitDecode (α := α) p', bitDecode (α := β) r' with
      | some a', some b' => some (a', b')
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp [ha, hb]

private theorem probPosDenRaw_eq {p : List Bool} {q : ℕ × ℕ} (h : bitDecode p = some q) :
    probPosDenRaw p = probPosDen q := by
  obtain ⟨-, hd⟩ := decode_pair_fields h
  exact isEmpty_eq_zero_nat hd

private theorem ratPosDenRaw_eq {p : List Bool} {r : RatCode} (h : bitDecode p = some r) :
    ratPosDenRaw p = ratPosDen r := by
  obtain ⟨-, hd⟩ := decode_pair_fields h
  exact isEmpty_eq_zero_nat hd

private theorem probTraceOkRaw_eq {psR trR : List Bool} {ps : List (ℕ × ℕ)} {tr : ProbTrace}
    (hps : bitDecode psR = some ps) (htr : bitDecode trR = some tr) :
    probTraceOkRaw psR trR = probTraceOk ps tr := by
  unfold probTraceOkRaw probTraceOk
  rw [decode_list_isEmpty htr]
  cases tr with
  | nil => simp
  | cons uv₀ tr' =>
    obtain ⟨huv₀, htr'⟩ := decode_list_cons_fields htr
    obtain ⟨hu₀, -⟩ := decode_pair_fields huv₀
    obtain ⟨ha₀, -⟩ := decode_pair_fields hu₀
    have hhd : (firstFrame (firstFrame (firstFrame trR))).isEmpty = decide (uv₀.1.1 = 0) := by
      rw [← decode_nat_eq ha₀]
      have hz := decodeNat_eq_zero_iff (firstFrame (firstFrame (firstFrame trR)))
      cases h : firstFrame (firstFrame (firstFrame trR)) with
      | nil => simp [decodeNat, decodeNum]
      | cons b l =>
        have hne : decodeNat (b :: l) ≠ 0 := by
          intro hc; rw [h] at hz; exact List.cons_ne_nil b l (hz.mp hc)
        simp [hne]
    have htail : bitDecode (α := ProbTrace) (afterFrame trR ++ probEndFrame) =
        some (tr' ++ [((1, 1), (1, 1))]) :=
      decode_list_append_frame htr' (bitDecode_bitEncode _)
    rw [allF_decode htr (Q := fun uv => probPosDen uv.1 && probPosDen uv.2) fun _ uv huv => by
      obtain ⟨hu, hv⟩ := decode_pair_fields huv
      rw [probPosDenRaw_eq hu, probPosDenRaw_eq hv]]
    rw [all2_decode hps htr (Q := fun q uv => probAddOk uv.1 q uv.2) fun _ _ q uv hq huv => by
      obtain ⟨hu, hv⟩ := decode_pair_fields huv
      exact probAddOkRaw_eq hu hq hv]
    rw [all2_decode htr htail (Q := fun uv₁ uv₂ => probEq uv₁.2 uv₂.1)
      fun _ _ uv₁ uv₂ h₁ h₂ => by
        obtain ⟨-, hv₁⟩ := decode_pair_fields h₁
        obtain ⟨hu₂, -⟩ := decode_pair_fields h₂
        exact probEqRaw_eq hv₁ hu₂]
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.headD_cons, hhd,
      List.tail_cons, Bool.and_assoc]
    rfl

private theorem agentShapeOkRaw_eq {mR aR trR : List Bool} {m : ℕ} {a : AgentData} {tr : ProbTrace}
    (hm : bitDecode mR = some m) (ha : bitDecode aR = some a) (htr : bitDecode trR = some tr) :
    agentShapeOkRaw mR aR trR = agentShapeOk m a tr := by
  obtain ⟨p, u⟩ := a
  obtain ⟨hp, hu⟩ := decode_pair_fields ha
  simp only [agentShapeOkRaw, agentShapeOk]
  rw [allF_decode hp (Q := probPosDen) (fun _ _ h => probPosDenRaw_eq h),
    probTraceOkRaw_eq hp htr,
    all2_decode hp hu (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl),
    show ((p.zip u).all fun _ => true) = true by simp, Bool.and_true,
    allF_decode hu (Q := fun row => decide (row.length = m) && row.all ratPosDen)
      fun _ row hrow => by
        rw [frameCountEq_decode hrow, decode_nat_eq hm,
          allF_decode hrow (Q := ratPosDen) (fun _ _ h => ratPosDenRaw_eq h)]]

private theorem objTableOkRaw_eq {mR p₁R p₂R gR : List Bool} {m : ℕ} {p₁ p₂ : List (ℕ × ℕ)}
    {g : List (List (List RatCode))} (hm : bitDecode mR = some m) (hp₁ : bitDecode p₁R = some p₁)
    (hp₂ : bitDecode p₂R = some p₂) (hg : bitDecode gR = some g) :
    objTableOkRaw mR p₁R p₂R gR = objTableOk m p₁ p₂ g := by
  simp only [objTableOkRaw, objTableOk]
  rw [all2_decode hp₁ hg (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl),
    show ((p₁.zip g).all fun _ => true) = true by simp, Bool.and_true,
    allF_decode hg (Q := fun row => decide (p₂.length = row.length) &&
        row.all fun col => decide (col.length = m) && col.all ratPosDen)
      fun _ row hrow => by
        simp only [firstFrame_delimit, afterFrame_delimit]
        rw [all2_decode hp₂ hrow (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl),
          show ((p₂.zip row).all fun _ => true) = true by simp, Bool.and_true,
          allF_decode hrow (Q := fun col => decide (col.length = m) && col.all ratPosDen)
            fun _ col hcol => by
              rw [frameCountEq_decode hcol, decode_nat_eq hm,
                allF_decode hcol (Q := ratPosDen) (fun _ _ h => ratPosDenRaw_eq h)]]]

private theorem cellObjOkRaw_eq {mR colR cR : List Bool} {m : ℕ} {col : List RatCode} {c : Cell}
    (hm : bitDecode mR = some m) (hcol : bitDecode colR = some col) (hc : bitDecode cR = some c) :
    cellObjOkRaw mR colR cR = cellObjOk m col c := by
  obtain ⟨co, cv, cu⟩ := c
  obtain ⟨ho, hr⟩ := decode_pair_fields hc
  obtain ⟨hv, -⟩ := decode_pair_fields hr
  have eco := decode_nat_eq ho
  subst eco
  simp only [cellObjOkRaw, cellObjOk, decode_nat_eq hm, frameLt_decode hcol, ratPosDenRaw_eq hv]
  by_cases hlt : decodeNat (firstFrame cR) < col.length
  · have hf := frameAt_decode hcol hlt
    rw [List.getD_eq_getElem _ _ hlt, ratEqRaw_eq hv hf]
  · simp [hlt]

private theorem outerRowObjOkRaw_eq {mR gRowR orowR : List Bool} {m : ℕ}
    {gRow : List (List RatCode)} {orow : OuterRow} (hm : bitDecode mR = some m)
    (hg : bitDecode gRowR = some gRow) (ho : bitDecode orowR = some orow) :
    outerRowObjOkRaw mR gRowR orowR = outerRowObjOk m gRow orow := by
  obtain ⟨oc, -⟩ := decode_pair_fields ho
  simp only [outerRowObjOkRaw, outerRowObjOk]
  exact all2_decode hg oc (Q := cellObjOk m) fun _ _ _ _ h1 h2 => cellObjOkRaw_eq hm h1 h2

private theorem weightedSumOkRaw_eq {α : Type} [BitstringEncoding α] {d : α}
    (hd : bitDecode (α := α) [] = some d) {psR xsR TR : List Bool} {ps : List (ℕ × ℕ)}
    {xs : List (α × RatCode × (RatCode × RatCode))} {T : RatCode}
    (hps : bitDecode psR = some ps) (hxs : bitDecode xsR = some xs) (hT : bitDecode TR = some T) :
    weightedSumOkRaw psR xsR TR = weightedSumOk d ps xs T := by
  unfold weightedSumOkRaw weightedSumOk
  rw [decode_list_isEmpty hxs]
  cases xs with
  | nil => simp
  | cons x₀ xs' =>
    obtain ⟨hx₀, hxs'⟩ := decode_list_cons_fields hxs
    obtain ⟨-, hs₀⟩ := decode_pair_fields hx₀
    obtain ⟨-, huv₀⟩ := decode_pair_fields hs₀
    obtain ⟨hu₀, -⟩ := decode_pair_fields huv₀
    obtain ⟨hp₀, hn₀, -⟩ := decode_rat_fields hu₀
    have hend : bitDecode (α := α × RatCode × (RatCode × RatCode))
        (delimit [] ++ (delimit TR ++ (delimit TR ++ TR))) = some (d, T, (T, T)) :=
      decode_pair_delimit hd (decode_pair_delimit hT (decode_pair_delimit hT hT))
    have htail : bitDecode (α := List (α × RatCode × (RatCode × RatCode)))
        (afterFrame xsR ++ cellEndFrame TR) = some (xs' ++ [(d, T, (T, T))]) :=
      decode_list_append_frame hxs' hend
    rw [allF_decode hxs (Q := fun r => ratPosDen r.2.1 && ratPosDen r.2.2.1 && ratPosDen r.2.2.2)
      fun _ r hr => by
        obtain ⟨-, hs⟩ := decode_pair_fields hr
        obtain ⟨hR, huv⟩ := decode_pair_fields hs
        obtain ⟨hu, hv⟩ := decode_pair_fields huv
        rw [ratPosDenRaw_eq hR, ratPosDenRaw_eq hu, ratPosDenRaw_eq hv]]
    rw [all2_decode hps hxs (Q := fun q r => ratAddProbMulOk r.2.2.1 q r.2.1 r.2.2.2)
      fun _ _ q r hq hr => by
        obtain ⟨-, hs⟩ := decode_pair_fields hr
        obtain ⟨hR, huv⟩ := decode_pair_fields hs
        obtain ⟨hu, hv⟩ := decode_pair_fields huv
        exact ratAddProbMulOkRaw_eq hu hq hR hv]
    rw [all2_decode hxs htail (Q := fun r₁ r₂ => ratEq r₁.2.2.2 r₂.2.2.1)
      fun _ _ r₁ r₂ h₁ h₂ => by
        obtain ⟨-, hs₁⟩ := decode_pair_fields h₁
        obtain ⟨-, huv₁⟩ := decode_pair_fields hs₁
        obtain ⟨-, hv₁⟩ := decode_pair_fields huv₁
        obtain ⟨-, hs₂⟩ := decode_pair_fields h₂
        obtain ⟨-, huv₂⟩ := decode_pair_fields hs₂
        obtain ⟨hu₂, -⟩ := decode_pair_fields huv₂
        exact ratEqRaw_eq hv₁ hu₂]
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.headD_cons, hp₀, hn₀,
      List.tail_cons, Bool.and_assoc]
    rfl

private theorem ic1OkRaw_eq {u₁R rowsR : List Bool} {u₁ : List (List RatCode)}
    {rows : List OuterRow} (hu₁ : bitDecode u₁R = some u₁)
    (hrows : bitDecode rowsR = some rows) :
    ic1OkRaw u₁R rowsR = ic1Ok u₁ rows := by
  simp only [ic1OkRaw, ic1Ok]
  apply all2_decode hu₁ hrows (Q := fun uRow orow =>
    rows.all fun r' =>
      decide (orow.1.length = r'.1.length) &&
      ((orow.1.zip r'.1).all fun cc =>
        decide (cc.2.1 < uRow.length) && decide (cc.1.1 < uRow.length) &&
        ratLe (uRow.getD cc.2.1 ((0, 0), 1)) (uRow.getD cc.1.1 ((0, 0), 1))))
  intro uRowR orowR uRow orow huRow horow
  obtain ⟨hoc, -⟩ := decode_pair_fields horow
  apply allF_decode hrows (Q := fun r' =>
    decide (orow.1.length = r'.1.length) &&
    ((orow.1.zip r'.1).all fun cc =>
      decide (cc.2.1 < uRow.length) && decide (cc.1.1 < uRow.length) &&
      ratLe (uRow.getD cc.2.1 ((0, 0), 1)) (uRow.getD cc.1.1 ((0, 0), 1))))
  intro orowR' orow' horow'
  obtain ⟨hoc', -⟩ := decode_pair_fields horow'
  simp only [firstFrame_delimit, afterFrame_delimit]
  apply all2_decode hoc hoc' (Q := fun c₁ c₂ =>
    decide (c₂.1 < uRow.length) && decide (c₁.1 < uRow.length) &&
    ratLe (uRow.getD c₂.1 ((0, 0), 1)) (uRow.getD c₁.1 ((0, 0), 1)))
  intro c₁R c₂R c₁ c₂ hc₁ hc₂
  obtain ⟨co₁, cv₁, cu₁⟩ := c₁
  obtain ⟨co₂, cv₂, cu₂⟩ := c₂
  obtain ⟨ho₁, -⟩ := decode_pair_fields hc₁
  obtain ⟨ho₂, -⟩ := decode_pair_fields hc₂
  have e₁ := decode_nat_eq ho₁; subst e₁
  have e₂ := decode_nat_eq ho₂; subst e₂
  simp only [ic1PairRaw, frameLt_decode huRow]
  by_cases h2 : decodeNat (firstFrame c₂R) < uRow.length
  · by_cases h1 : decodeNat (firstFrame c₁R) < uRow.length
    · have hf₂ := frameAt_decode huRow h2
      have hf₁ := frameAt_decode huRow h1
      rw [List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h1, ratLeRaw_eq hf₂ hf₁]
    · simp [h1]
  · simp [h2]

private theorem ic2OkRaw_eq {u₂R rowsR : List Bool} {u₂ : List (List RatCode)}
    {rows : List OuterRow} (hu₂ : bitDecode u₂R = some u₂)
    (hrows : bitDecode rowsR = some rows) :
    ic2OkRaw u₂R rowsR = ic2Ok u₂ rows := by
  simp only [ic2OkRaw, ic2Ok]
  apply allF_decode hrows (Q := fun r =>
    decide (u₂.length = r.1.length) &&
    ((u₂.zip r.1).all fun p =>
      r.1.all fun c' =>
        decide (c'.1 < p.1.length) && decide (p.2.1 < p.1.length) &&
        ratLe (p.1.getD c'.1 ((0, 0), 1)) (p.1.getD p.2.1 ((0, 0), 1))))
  intro orowR orow horow
  obtain ⟨hoc, -⟩ := decode_pair_fields horow
  apply all2_decode hu₂ hoc (Q := fun uRow c =>
    orow.1.all fun c' =>
      decide (c'.1 < uRow.length) && decide (c.1 < uRow.length) &&
      ratLe (uRow.getD c'.1 ((0, 0), 1)) (uRow.getD c.1 ((0, 0), 1)))
  intro uRowR cR uRow c huRow hc
  obtain ⟨co, cv, cu⟩ := c
  obtain ⟨ho, -⟩ := decode_pair_fields hc
  have eo := decode_nat_eq ho; subst eo
  apply allF_decode hoc (Q := fun c' =>
    decide (c'.1 < uRow.length) && decide (decodeNat (firstFrame cR) < uRow.length) &&
    ratLe (uRow.getD c'.1 ((0, 0), 1)) (uRow.getD (decodeNat (firstFrame cR)) ((0, 0), 1)))
  intro c'R c' hc'
  obtain ⟨co', cv', cu'⟩ := c'
  obtain ⟨ho', -⟩ := decode_pair_fields hc'
  have eo' := decode_nat_eq ho'; subst eo'
  simp only [ic2CellRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode huRow]
  by_cases h' : decodeNat (firstFrame c'R) < uRow.length
  · by_cases h : decodeNat (firstFrame cR) < uRow.length
    · have hf' := frameAt_decode huRow h'
      have hf := frameAt_decode huRow h
      rw [List.getD_eq_getElem _ _ h', List.getD_eq_getElem _ _ h, ratLeRaw_eq hf' hf]
    · simp [h]
  · simp [h']

private theorem checkRaw_eq {x w : List Bool}
    {i : DeterministicMechanismDesignDominantStrategiesInstance} {cert : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some cert) :
    checkRaw x w = check i cert := by
  obtain ⟨m, a₁, a₂, g, G⟩ := i
  obtain ⟨P₁, P₂, rows, E⟩ := cert
  obtain ⟨hm, hx₁⟩ := decode_pair_fields hx
  obtain ⟨ha₁, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨ha₂, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hg, hG⟩ := decode_pair_fields hx₃
  obtain ⟨hp₁, hu₁⟩ := decode_pair_fields ha₁
  obtain ⟨hp₂, hu₂⟩ := decode_pair_fields ha₂
  obtain ⟨hP₁, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hP₂, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hrows, hE⟩ := decode_pair_fields hw₂
  dsimp only [checkRaw, check]
  rw [agentShapeOkRaw_eq hm ha₁ hP₁,
    agentShapeOkRaw_eq hm ha₂ hP₂,
    objTableOkRaw_eq hm hp₁ hp₂ hg,
    ratPosDenRaw_eq hG,
    ratPosDenRaw_eq hE,
    all2_decode hg hrows (fun _ _ _ _ h1 h2 => outerRowObjOkRaw_eq hm h1 h2),
    allF_decode hrows fun _ r hr => by
      obtain ⟨hrc, hrs⟩ := decode_pair_fields hr
      obtain ⟨hR, -⟩ := decode_pair_fields hrs
      exact weightedSumOkRaw_eq (d := (0 : ℕ)) rfl hp₂ hrc hR,
    weightedSumOkRaw_eq (d := ([] : List Cell)) rfl hp₁ hrows hE,
    ratLeRaw_eq hG hE,
    ic1OkRaw_eq hu₁ hrows,
    ic2OkRaw_eq hu₂ hrows]
  simp only [Bool.and_assoc]

/-! ### The verifier is polynomial-time -/

private theorem polyProbPosDenRaw {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => probPosDenRaw (f s) :=
  polyNotB ((hf.comp polyAfterFrame).comp polyIsEmpty)

private theorem polyRatPosDenRaw {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => ratPosDenRaw (f s) :=
  polyNotB ((polyRD hf).comp polyIsEmpty)

private theorem polyProbTraceOkRaw {ps tr : List Bool → List Bool} (hps : IsPolyTime ps)
    (htr : IsPolyTime tr) : IsPolyTime fun s => probTraceOkRaw (ps s) (tr s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h1 := polyNotB (htr.comp polyIsEmpty)
  have h2 := polyAllF (P := fun _ uv => probPosDenRaw (firstFrame uv) &&
      probPosDenRaw (afterFrame uv))
    (combine Bool.and (polyProbPosDenRaw (hA.comp hF)) (polyProbPosDenRaw (hA.comp hA)))
    (polyConst []) htr
  have h3 := (((htr.comp hF).comp hF).comp hF).comp polyIsEmpty
  have h4 := polyAll2 (P := fun _ q uv => probAddOkRaw (firstFrame uv) q (afterFrame uv))
    (polyProbAddOkRaw ((hA.comp hA).comp hF) (hA.comp hF) ((hA.comp hA).comp hA))
    (polyConst []) hps htr
  have h5 := polyAll2 (P := fun _ uv₁ uv₂ => probEqRaw (afterFrame uv₁) (firstFrame uv₂))
    (polyProbEqRaw ((hA.comp hF).comp hA) ((hA.comp hA).comp hF))
    (polyConst []) htr (polyAppend (htr.comp hA) (polyConst probEndFrame))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h1 h2) h3) h4) h5

private theorem polyAgentShapeOkRaw {m a tr : List Bool → List Bool} (hm : IsPolyTime m)
    (ha : IsPolyTime a) (htr : IsPolyTime tr) :
    IsPolyTime fun s => agentShapeOkRaw (m s) (a s) (tr s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h1 := polyAllF (P := fun _ q => probPosDenRaw q) (polyProbPosDenRaw hA)
    (polyConst []) (ha.comp hF)
  have h2 := polyProbTraceOkRaw (ha.comp hF) htr
  have h3 := polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true]))
    (polyConst []) (ha.comp hF) (ha.comp hA)
  have hrow : IsPolyTime fun s =>
      frameCountEq (firstFrame s) (afterFrame s) &&
        allF (fun _ r => ratPosDenRaw r) [] (afterFrame s) :=
    combine Bool.and (polyFrameCountEq hF hA)
      (polyAllF (P := fun _ r => ratPosDenRaw r) (polyRatPosDenRaw hA) (polyConst []) hA)
  have h4 := polyAllF (P := fun mF row => frameCountEq mF row &&
      allF (fun _ r => ratPosDenRaw r) [] row) hrow hm (ha.comp hA)
  exact combine Bool.and (combine Bool.and (combine Bool.and h1 h2) h3) h4

private theorem polyObjTableOkRaw {m p₁ p₂ g : List Bool → List Bool} (hm : IsPolyTime m)
    (hp₁ : IsPolyTime p₁) (hp₂ : IsPolyTime p₂) (hg : IsPolyTime g) :
    IsPolyTime fun s => objTableOkRaw (m s) (p₁ s) (p₂ s) (g s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h1 := polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst []) hp₁ hg
  have hcol : IsPolyTime fun s =>
      frameCountEq (firstFrame s) (afterFrame s) &&
        allF (fun _ r => ratPosDenRaw r) [] (afterFrame s) :=
    combine Bool.and (polyFrameCountEq hF hA)
      (polyAllF (P := fun _ r => ratPosDenRaw r) (polyRatPosDenRaw hA) (polyConst []) hA)
  have hrow : IsPolyTime fun s =>
      all2 (fun _ _ _ => true) [] (firstFrame (firstFrame s)) (afterFrame s) &&
        allF (fun mF col => frameCountEq mF col && allF (fun _ r => ratPosDenRaw r) [] col)
          (afterFrame (firstFrame s)) (afterFrame s) :=
    combine Bool.and
      (polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true]))
        (polyConst []) (hF.comp hF) hA)
      (polyAllF (P := fun mF col => frameCountEq mF col &&
        allF (fun _ r => ratPosDenRaw r) [] col) hcol (hF.comp hA) hA)
  have h2 := polyAllF (P := fun c row =>
      all2 (fun _ _ _ => true) [] (firstFrame c) row &&
      allF (fun mF col => frameCountEq mF col && allF (fun _ r => ratPosDenRaw r) [] col)
        (afterFrame c) row) hrow (polyPack hp₂ hm) hg
  exact combine Bool.and h1 h2

private theorem polyWeightedSumOkRaw {ps xs T : List Bool → List Bool} (hps : IsPolyTime ps)
    (hxs : IsPolyTime xs) (hT : IsPolyTime T) :
    IsPolyTime fun s => weightedSumOkRaw (ps s) (xs s) (T s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h1 := polyNotB (hxs.comp polyIsEmpty)
  have h2 := polyAllF (P := fun _ r =>
      ratPosDenRaw (firstFrame (afterFrame r)) &&
      ratPosDenRaw (firstFrame (afterFrame (afterFrame r))) &&
      ratPosDenRaw (afterFrame (afterFrame (afterFrame r))))
    (combine Bool.and
      (combine Bool.and (polyRatPosDenRaw ((hA.comp hA).comp hF))
        (polyRatPosDenRaw (((hA.comp hA).comp hA).comp hF)))
      (polyRatPosDenRaw (((hA.comp hA).comp hA).comp hA)))
    (polyConst []) hxs
  have hu₀ := (((hxs.comp hF).comp hA).comp hA).comp hF
  have h3 := polyNatEq (polyRP hu₀) (polyRN hu₀)
  have hr := hA.comp hA
  have h4 := polyAll2 (P := fun _ q r =>
      ratAddProbMulOkRaw (firstFrame (afterFrame (afterFrame r))) q
        (firstFrame (afterFrame r)) (afterFrame (afterFrame (afterFrame r))))
    (polyRatAddProbMulOkRaw (((hr.comp hA).comp hA).comp hF) (hA.comp hF)
      ((hr.comp hA).comp hF) (((hr.comp hA).comp hA).comp hA))
    (polyConst []) hps hxs
  have h5 := polyAll2 (P := fun _ r₁ r₂ =>
      ratEqRaw (afterFrame (afterFrame (afterFrame r₁)))
        (firstFrame (afterFrame (afterFrame r₂))))
    (polyRatEqRaw ((((hA.comp hF).comp hA).comp hA).comp hA)
      ((((hA.comp hA).comp hA).comp hA).comp hF))
    (polyConst []) hxs
    (polyAppend (hxs.comp hA)
      ((polyPack (polyConst []) (polyPack hT (polyPack hT hT))).comp polyDelimit))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h1 h2) h3) h4) h5

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame; have hA := polyAfterFrame
  have hm := hX.comp hF; have hr₁ := hX.comp hA; have ha₁ := hr₁.comp hF
  have hr₂ := hr₁.comp hA; have ha₂ := hr₂.comp hF; have hr₃ := hr₂.comp hA
  have hg := hr₃.comp hF; have hG := hr₃.comp hA
  have hP₁ := hW.comp hF; have hw₁ := hW.comp hA; have hP₂ := hw₁.comp hF
  have hw₂ := hw₁.comp hA; have hrows := hw₂.comp hF; have hE := hw₂.comp hA
  have hcell : IsPolyTime fun s =>
      cellObjOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt ((hA.comp hA).comp hF) hF) (polyFrameLt ((hA.comp hA).comp hF) (hA.comp hF)))
      (polyRatPosDenRaw (((hA.comp hA).comp hA).comp hF)))
      (polyRatEqRaw (((hA.comp hA).comp hA).comp hF)
        (polyFrameAt ((hA.comp hA).comp hF) (hA.comp hF)))
  have houterObj : IsPolyTime fun s =>
      outerRowObjOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAll2 hcell hF (hA.comp hF) ((hA.comp hA).comp hF)
  have hrowSum : IsPolyTime fun s =>
      weightedSumOkRaw (firstFrame s) (firstFrame (afterFrame s))
        (firstFrame (afterFrame (afterFrame s))) :=
    polyWeightedSumOkRaw hF (hA.comp hF) ((hA.comp hA).comp hF)
  have hic1Pair : IsPolyTime fun s =>
      ic1PairRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and
      (polyFrameLt ((hA.comp hA).comp hF) hF) (polyFrameLt ((hA.comp hF).comp hF) hF))
      (polyRatLeRaw (polyFrameAt ((hA.comp hA).comp hF) hF)
        (polyFrameAt ((hA.comp hF).comp hF) hF))
  have hic1Inner : IsPolyTime fun s =>
      all2 ic1PairRaw (firstFrame (firstFrame s)) (afterFrame (firstFrame s))
        (firstFrame (afterFrame s)) :=
    polyAll2 hic1Pair (hF.comp hF) (hF.comp hA) (hA.comp hF)
  have hic1Mid : IsPolyTime fun s =>
      allF (fun c orowR' => all2 ic1PairRaw (firstFrame c) (afterFrame c) (firstFrame orowR'))
        (delimit (firstFrame (afterFrame s)) ++ firstFrame (afterFrame (afterFrame s)))
        (firstFrame s) :=
    polyAllF hic1Inner (polyPack (hA.comp hF) ((hA.comp hA).comp hF)) hF
  have hic1 := polyAll2 (P := fun allRows uRowR orowR =>
      allF (fun c orowR' => all2 ic1PairRaw (firstFrame c) (afterFrame c) (firstFrame orowR'))
        (delimit uRowR ++ firstFrame orowR) allRows) hic1Mid hrows (ha₁.comp hA) hrows
  have hic2Cell : IsPolyTime fun s => ic2CellRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and
      (polyFrameLt (hA.comp hF) (hF.comp hF)) (polyFrameLt (hF.comp hA) (hF.comp hF)))
      (polyRatLeRaw (polyFrameAt (hA.comp hF) (hF.comp hF))
        (polyFrameAt (hF.comp hA) (hF.comp hF)))
  have hic2Mid : IsPolyTime fun s =>
      allF ic2CellRaw (delimit (firstFrame (afterFrame s)) ++
        firstFrame (afterFrame (afterFrame s))) (firstFrame s) :=
    polyAllF hic2Cell (polyPack (hA.comp hF) ((hA.comp hA).comp hF)) hF
  have hic2Row : IsPolyTime fun s =>
      all2 (fun cellsR uRowR c => allF ic2CellRaw (delimit uRowR ++ firstFrame c) cellsR)
        (firstFrame (afterFrame s)) (firstFrame s) (firstFrame (afterFrame s)) :=
    polyAll2 (P := fun cellsR uRowR c => allF ic2CellRaw (delimit uRowR ++ firstFrame c) cellsR)
      hic2Mid (hA.comp hF) hF (hA.comp hF)
  have hic2 := polyAllF (P := fun u₂F orowR =>
      all2 (fun cellsR uRowR c => allF ic2CellRaw (delimit uRowR ++ firstFrame c) cellsR)
        (firstFrame orowR) u₂F (firstFrame orowR)) hic2Row (ha₂.comp hA) hrows
  have h1 := combine Bool.and (combine Bool.and (polyAgentShapeOkRaw hm ha₁ hP₁)
    (polyAgentShapeOkRaw hm ha₂ hP₂)) (polyObjTableOkRaw hm (ha₁.comp hF) (ha₂.comp hF) hg)
  have h2 := combine Bool.and (combine Bool.and (combine Bool.and h1 (polyRatPosDenRaw hG))
    (polyRatPosDenRaw hE)) (polyAll2 houterObj hm hg hrows)
  have h3 := combine Bool.and (combine Bool.and h2
      (polyAllF (P := fun p₂F orowR =>
        weightedSumOkRaw p₂F (firstFrame orowR) (firstFrame (afterFrame orowR)))
        hrowSum (ha₂.comp hF) hrows))
    (polyWeightedSumOkRaw (ha₁.comp hF) hrows hE)
  exact combine Bool.and (combine Bool.and (combine Bool.and h3 (polyRatLeRaw hG hE)) hic1) hic2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hprob : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hrat : PolyDecodable RatCode := polyDecodable_prod hprob polyDecodable_nat
  have hagent : PolyDecodable AgentData :=
    polyDecodable_prod (polyDecodable_list hprob) (polyDecodable_list (polyDecodable_list hrat))
  have hinst : PolyDecodable DeterministicMechanismDesignDominantStrategiesInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hagent
        (polyDecodable_prod hagent
          (polyDecodable_prod (polyDecodable_list (polyDecodable_list (polyDecodable_list hrat)))
            hrat)))
  have hcell : PolyDecodable Cell :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hrat (polyDecodable_prod hrat hrat))
  have horow : PolyDecodable OuterRow :=
    polyDecodable_prod (polyDecodable_list hcell)
      (polyDecodable_prod hrat (polyDecodable_prod hrat hrat))
  have hptrace : PolyDecodable ProbTrace := polyDecodable_list (polyDecodable_prod hprob hprob)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod hptrace
      (polyDecodable_prod hptrace (polyDecodable_prod (polyDecodable_list horow) hrat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Membership in NP -/

/-- **DETERMINISTIC MECHANISM DESIGN WITH DOMINANT STRATEGIES (two agents) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem deterministicMechanismDesignDominantStrategies_mem_NP :
    deterministicMechanismDesignDominantStrategiesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 50000 * (Polynomial.X + 1) ^ 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DeterministicMechanismDesignDominantStrategiesInstance) x with
  | none =>
    simp [deterministicMechanismDesignDominantStrategiesDec, hx, verify]
  | some i =>
    simp only [deterministicMechanismDesignDominantStrategiesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, o, hic, hgoal⟩
      refine ⟨bitEncode (certOf i o), ?_, ?_⟩
      · simpa using length_certOf_le_of_decode hx hw o
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        rw [checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hic hgoal
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some cert =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        rw [checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategies
