/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Open-shop scheduling with two processors and release dates

`multiprocessorTaskOpenShopTwoMachinesReleaseMakespan_mem_NP` proves membership in NP
by checking binary start and end times for the operations.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesReleaseMakespan

open MultipurposeFlowShopPrecedenceMakespan (completionTime StagesWellFormed)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage processingTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)

open BitstringEncoding

section Helpers

open ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyBlocks unframeBits
  unframeBits_encode)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open TM2Recursive (bitsVal bitsVal_encodeNat)
open IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Instance := MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanInstance

private def pack (a b : Bits) : Bits := delimit a ++ b

private theorem first_pack (a b : Bits) : firstFrame (pack a b) = a :=
  firstFrame_delimit a b

private theorem after_pack (a b : Bits) : afterFrame (pack a b) = b :=
  afterFrame_delimit a b

private theorem polyFirst {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => firstFrame (f x)) := hf.comp polyFirstFrame

private theorem polyAfter {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => afterFrame (f x)) := hf.comp polyAfterFrame

private theorem polyListTail {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).tail) := hf.comp polyTail

private theorem polyAnd {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x && g x) := combine Bool.and hf hg

private theorem polyOr {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x || g x) := combine Bool.or hf hg

private theorem polySingleton {f : Bits → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => [f x]) := hf.comp isPolyTime_singleton

private theorem polyNormalize {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => normalizeNat (f x)) := hf.comp isPolyTime_normalizeNat

private theorem polyId : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩

private def digit (x : Bits) : Bool := x.headD false

private theorem polyDigit {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => digit (f x)) := polyHead hf

private theorem bitsVal_digit (a : Bits) :
    bitsVal a = (digit a).toNat + 2 * bitsVal a.tail := by
  cases a with
  | nil => rfl
  | cons b l =>
    cases b with
    | false => simp [bitsVal, digit]
    | true => exact Nat.add_comm (2 * bitsVal l) 1

private def carryOut (a b carry : Bool) : Bool := (a && b) || ((a || b) && carry)

private def sumDigit (a b carry : Bool) : Bool := (a ^^ b) ^^ carry

private theorem polyCarry {a b c : Bits → Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) : IsPolyTime (fun s => carryOut (a s) (b s) (c s)) :=
  polyOr (polyAnd ha hb) (polyAnd (polyOr ha hb) hc)

private theorem polySumDigit {a b c : Bits → Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) : IsPolyTime (fun s => sumDigit (a s) (b s) (c s)) :=
  combine xor (combine xor ha hb) hc

private def addState (a b c : Bits) (carry valid : Bool) : Bits :=
  pack a (pack b (pack c [carry, valid]))

private def addStep (s : Bits) : Bits :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := firstFrame (afterFrame (afterFrame s))
  let flags := afterFrame (afterFrame (afterFrame s))
  let carry := digit flags
  addState a.tail b.tail c.tail (carryOut (digit a) (digit b) carry)
    (digit flags.tail && (sumDigit (digit a) (digit b) carry == digit c))

private theorem polyAddStep : IsPolyTime addStep := by
  have ha := polyFirst polyId
  have hb := polyFirst (polyAfter polyId)
  have hc := polyFirst (polyAfter (polyAfter polyId))
  have hs := polyAfter (polyAfter (polyAfter polyId))
  have hd := polyDigit hs
  exact polyPack (polyListTail ha) (polyPack (polyListTail hb) (polyPack (polyListTail hc)
    (polyAppend (polySingleton (polyCarry (polyDigit ha) (polyDigit hb) hd))
      (polySingleton (polyAnd (polyDigit (polyListTail hs))
        (combine (· == ·) (polySumDigit (polyDigit ha) (polyDigit hb) hd) (polyDigit hc)))))))

private theorem addStep_length (s : Bits) : (addStep s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  simp only [addStep, addState, pack, List.length_append, length_delimit, List.length_tail,
    List.length_cons, List.length_nil]
  omega

private def addVerdict (s : Bits) : Bool :=
  let flags := afterFrame (afterFrame (afterFrame s))
  !digit flags && digit flags.tail

private theorem polyAddVerdict : IsPolyTime addVerdict := by
  have h := polyAfter (polyAfter (polyAfter polyId))
  exact polyAnd (polyNotB (polyDigit h)) (polyDigit (polyListTail h))

private theorem add_digit (a b c carry valid : Bool) (A B C : ℕ) :
    ((valid && (sumDigit a b carry == c)) &&
      decide (A + B + (carryOut a b carry).toNat = C)) =
    (valid && decide (a.toNat + 2 * A + (b.toNat + 2 * B) + carry.toNat = c.toNat + 2 * C)) := by
  rw [Bool.eq_iff_iff]
  cases a <;> cases b <;> cases c <;> cases carry <;> cases valid <;>
    simp [sumDigit, carryOut] <;> omega

private theorem addStep_iterate (k : ℕ) (a b c : Bits) (carry valid : Bool)
    (ha : a.length ≤ k) (hb : b.length ≤ k) (hc : c.length ≤ k) :
    addVerdict (addStep^[k] (addState a b c carry valid)) =
      (valid && decide (bitsVal a + bitsVal b + carry.toNat = bitsVal c)) := by
  induction k generalizing a b c carry valid with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : c.length = 0)]
    cases carry <;> simp [addVerdict, addState, after_pack, digit, bitsVal]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [addStep, addState, first_pack, after_pack]
    change addVerdict
      (addStep^[k] (addState a.tail b.tail c.tail (carryOut (digit a) (digit b) carry)
        (valid && (sumDigit (digit a) (digit b) carry == digit c)))) = _
    rw [ih _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega),
      add_digit, bitsVal_digit a, bitsVal_digit b, bitsVal_digit c]

private def addRaw (s : Bits) : Bool :=
  let t := addState (normalizeNat (firstFrame s)) (normalizeNat (firstFrame (afterFrame s)))
    (normalizeNat (afterFrame (afterFrame s))) false true
  addVerdict (addStep^[(bitEncode t).length + 1] t)

private theorem polyAddRaw : IsPolyTime addRaw := by
  have hi := polyPack (polyNormalize (polyFirst polyId))
    (polyPack (polyNormalize (polyFirst (polyAfter polyId)))
      (polyPack (polyNormalize (polyAfter (polyAfter polyId))) (polyConst [false, true])))
  have hloop := IsPolyTime.iterate polyAddStep 15 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := addStep_length s
    omega
  exact (hi.comp hloop).comp polyAddVerdict

private theorem addRaw_eq (s : Bits) :
    addRaw s = decide (decodeNat (firstFrame s) + decodeNat (firstFrame (afterFrame s)) =
      decodeNat (afterFrame (afterFrame s))) := by
  unfold addRaw
  rw [addStep_iterate]
  · simp [normalizeNat_eq_encode_decode, bitsVal_encodeNat]
  all_goals
    simp only [length_bitEncode_bits, addState, pack, List.length_append, length_delimit]
    omega

private theorem polyNatAddEq {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime (fun x => decide (decodeNat (a x) + decodeNat (b x) = decodeNat (c x))) := by
  have h := (polyPack ha (polyPack hb hc)).comp polyAddRaw
  change IsPolyTime (fun s => addRaw (delimit (a s) ++ (delimit (b s) ++ c s))) at h
  simpa only [addRaw_eq, firstFrame_delimit, afterFrame_delimit] using h

/-! ### The bitstring verifier -/

-- An operation record contains its job index, stage index, start and end, in that order.
private abbrev Operation := ℕ × ℕ × ℕ × ℕ

private abbrev Certificate := ℕ × ℕ × List Operation

private def stageField (x : Bits) : Bits := firstFrame (afterFrame (firstFrame x))
private def jobField (x : Bits) : Bits := firstFrame (afterFrame (afterFrame (firstFrame x)))
private def deadlineField (x : Bits) : Bits := afterFrame (afterFrame (afterFrame (firstFrame x)))

private def stageIndex (a : Bits) : Bits := firstFrame (afterFrame a)
private def startField (a : Bits) : Bits := firstFrame (afterFrame (afterFrame a))
private def endField (a : Bits) : Bits := afterFrame (afterFrame (afterFrame a))

private def natEq (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)
private def natLt (a b : Bits) : Bool := decide (decodeNat a < decodeNat b)
private def natLe (a b : Bits) : Bool := !natLt b a
private def addEq (a b c : Bits) : Bool := decide (decodeNat a + decodeNat b = decodeNat c)

private def sameSize (a b : Bits) : Bool := all2 (fun _ _ _ => true) [] a b

private def containsMachine (a m : Bits) : Bool := anyF natEq m a

private def subsetMachines (a b : Bits) : Bool := allF containsMachine a b

private def shareMachine (a b : Bits) : Bool := anyF containsMachine a b

private def validMachines (m a : Bits) : Bool := allF (fun m k => natLt k m) m a

private def baseCheck (x w : Bits) : Bool :=
  let m := firstFrame (firstFrame x)
  let n := firstFrame w
  let r := firstFrame (afterFrame w)
  natEq m (encodeNat 2) && natLt [] n && natLt [] r &&
    frameCountEq n (jobField x) && frameCountEq r (stageField x) &&
    sameSize (afterFrame x) (jobField x) &&
    allF sameSize (stageField x) (jobField x) &&
    allF validMachines m (stageField x)

private def withinBounds (x a : Bits) : Bool :=
  frameLt (firstFrame a) (jobField x) && frameLt (stageIndex a) (stageField x)

private def timesCheck (x a : Bits) : Bool :=
  let j := firstFrame a
  let s := stageIndex a
  let t := startField a
  let z := endField a
  natLe (frameAt j (afterFrame x)) t && natLe z (deadlineField x) &&
    addEq t (frameAt s (frameAt j (jobField x))) z

private def origin (a : Bits) : Bool := natEq (firstFrame a) [] && natEq (stageIndex a) []

private def nextJob (a b : Bits) : Bool :=
  addEq (firstFrame a) (encodeNat 1) (firstFrame b) && natEq (stageIndex a) (stageIndex b)

private def nextStage (a b : Bits) : Bool :=
  natEq (firstFrame a) (firstFrame b) && addEq (stageIndex a) (encodeNat 1) (stageIndex b)

private def coverageCheck (w a : Bits) : Bool :=
  (addEq (firstFrame a) (encodeNat 1) (firstFrame w) ||
    anyF nextJob a (afterFrame (afterFrame w))) &&
  (addEq (stageIndex a) (encodeNat 1) (firstFrame (afterFrame w)) ||
    anyF nextStage a (afterFrame (afterFrame w)))

private def pairCheck (x a b : Bits) : Bool :=
  let ma := frameAt (stageIndex a) (stageField x)
  let mb := frameAt (stageIndex b) (stageField x)
  let sj := natEq (firstFrame a) (firstFrame b)
  let ss := natEq (stageIndex a) (stageIndex b)
  (ss || !(subsetMachines ma mb && subsetMachines mb ma)) &&
    ((sj && ss) || !(sj || shareMachine ma mb) ||
      natEq (startField a) (endField a) || natEq (startField b) (endField b) ||
      natLe (endField a) (startField b) || natLe (endField b) (startField a))

private def checkRaw (x w : Bits) : Bool :=
  let ops := afterFrame (afterFrame w)
  baseCheck x w && anyF (fun _ => origin) [] ops &&
    allF (fun x a => withinBounds x a && timesCheck x a) x ops &&
    allF coverageCheck w ops &&
    allF (fun c a => allF (fun d b => pairCheck (firstFrame d) (afterFrame d) b)
      (pack (firstFrame c) a) (afterFrame c)) (pack x ops) ops

-- Each rule recognizes a polynomial-time primitive and reduces the goal to its arguments.
local macro "poly_primitive" : tactic => `(tactic|
  first
  | exact polyId
  | exact polyConst _
  | apply polyFirst
  | apply polyAfter
  | apply polyPack
  | apply polyAnd
  | apply polyOr
  | apply polyNotB
  | apply polyNatEq
  | apply polyNatLt
  | apply polyNatAddEq
  | apply polyFrameAt
  | apply polyFrameLt
  | apply polyFrameCountEq
  | apply polyAllF
  | apply polyAnyF
  | apply polyAll2
  | exact polyHead (polyConst [true]))

private theorem polyCheckRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime (fun z => checkRaw (x z) (w z)) := by
  unfold checkRaw baseCheck withinBounds timesCheck coverageCheck pairCheck origin nextJob
    nextStage validMachines subsetMachines shareMachine containsMachine sameSize
    stageField jobField deadlineField stageIndex startField endField natEq natLe addEq
  unfold natLt
  repeat' first | exact hx | exact hw | poly_primitive

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) p.1).isSome &&
    (bitDecode (α := Certificate) p.2).isSome && checkRaw p.1 p.2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hl := polyDecodable_list polyDecodable_nat
  have hll := polyDecodable_list hl
  have hi : PolyDecodable Instance := polyDecodable_prod
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hll
      (polyDecodable_prod hll polyDecodable_nat))) hl
  have hc : PolyDecodable Certificate := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))
  refine polyFromRaw (polyAnd (polyAnd (hi _ hx) (hc _ hw)) (polyCheckRaw hx hw)) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Interpreting the verifier checks -/

private theorem allF_mem_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → Prop} {c x : Bits} {as : List α} (h : bitDecode x = some as)
    (hPQ : ∀ b a, bitDecode b = some a → a ∈ as → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ as, Q a := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [allF, hb]
  clear h hb hm
  induction hf with
  | nil => simp
  | @cons b a bs as hba _ ih =>
    have hhead := hPQ b a hba (List.mem_cons_self ..)
    have htail := ih (fun b a h ha => hPQ b a h (List.mem_cons_of_mem _ ha))
    simp only [List.all_cons, Bool.and_eq_true, hhead, htail]
    constructor
    · rintro ⟨h₁, h₂⟩ z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h₁
      · exact h₂ _ hz
    · intro h
      exact ⟨h _ (List.mem_cons_self ..), fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

private theorem allF_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → Prop} {c x : Bits} {as : List α} (h : bitDecode x = some as)
    (hPQ : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ as, Q a :=
  allF_mem_iff h fun b a hb _ => hPQ b a hb

private theorem anyF_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → Prop} {c x : Bits} {as : List α} (h : bitDecode x = some as)
    (hPQ : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c x = true ↔ ∃ a ∈ as, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) h
    (fun b a hb => Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hPQ b a hb))]
  simp [List.any_eq_true]

private theorem value_of_decode {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    decodeNat x = n := Option.some.inj h

private theorem sameSize_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y : Bits} {as : List α} {bs : List β} (hx : bitDecode x = some as)
    (hy : bitDecode y = some bs) : sameSize x y = true ↔ as.length = bs.length := by
  rw [sameSize, all2_decode (Q := fun _ _ => true) hx hy (fun _ _ _ _ _ _ => rfl)]
  simp

private theorem containsMachine_iff {m a : Bits} {as : List ℕ} (ha : bitDecode a = some as) :
    containsMachine a m = true ↔ decodeNat m ∈ as := by
  unfold containsMachine
  rw [anyF_iff ha (Q := fun k => decodeNat m = k)]
  · simp
  · intro b k hb
    simp [natEq, value_of_decode hb]

private theorem subsetMachines_iff {a b : Bits} {as bs : List ℕ} (ha : bitDecode a = some as)
    (hb : bitDecode b = some bs) : subsetMachines a b = true ↔ ∀ k ∈ bs, k ∈ as := by
  exact allF_iff hb fun p k hp => by rw [containsMachine_iff ha, value_of_decode hp]

private theorem shareMachine_iff {a b : Bits} {as bs : List ℕ} (ha : bitDecode a = some as)
    (hb : bitDecode b = some bs) : shareMachine a b = true ↔ ∃ k, k ∈ as ∧ k ∈ bs := by
  rw [shareMachine, anyF_iff hb (Q := fun k => k ∈ as)]
  · simp only [and_comm]
  · intro p k hp
    rw [containsMachine_iff ha, value_of_decode hp]

private theorem validMachines_iff {m a : Bits} {as : List ℕ} (ha : bitDecode a = some as) :
    validMachines m a = true ↔ ∀ k ∈ as, k < decodeNat m := by
  exact allF_iff ha fun p k hp => by simp [natLt, value_of_decode hp]

private structure InstanceFields (x : Bits) (i : Instance) : Prop where
  machines : decodeNat (firstFrame (firstFrame x)) = i.1.1
  stages : bitDecode (stageField x) = some i.1.2.1
  jobs : bitDecode (jobField x) = some i.1.2.2.1
  deadline : decodeNat (deadlineField x) = i.1.2.2.2
  releases : bitDecode (afterFrame x) = some i.2

private theorem instanceFields {x : Bits} {i : Instance} (h : bitDecode x = some i) :
    InstanceFields x i := by
  obtain ⟨⟨m, stages, jobs, bound⟩, releases⟩ := i
  obtain ⟨hi, hr⟩ := decode_pair_fields h
  obtain ⟨hm, hi⟩ := decode_pair_fields hi
  obtain ⟨hs, hi⟩ := decode_pair_fields hi
  obtain ⟨hj, hd⟩ := decode_pair_fields hi
  exact ⟨value_of_decode hm, hs, hj, value_of_decode hd, hr⟩

private structure CertificateFields (w : Bits) (c : Certificate) : Prop where
  jobs : decodeNat (firstFrame w) = c.1
  stages : decodeNat (firstFrame (afterFrame w)) = c.2.1
  operations : bitDecode (afterFrame (afterFrame w)) = some c.2.2

private theorem certificateFields {w : Bits} {c : Certificate} (h : bitDecode w = some c) :
    CertificateFields w c := by
  obtain ⟨n, r, ops⟩ := c
  obtain ⟨hn, hr⟩ := decode_pair_fields h
  obtain ⟨hr, ho⟩ := decode_pair_fields hr
  exact ⟨value_of_decode hn, value_of_decode hr, ho⟩

private structure OperationFields (a : Bits) (o : Operation) : Prop where
  job : decodeNat (firstFrame a) = o.1
  stage : decodeNat (stageIndex a) = o.2.1
  start : decodeNat (startField a) = o.2.2.1
  finish : decodeNat (endField a) = o.2.2.2

private theorem operationFields {a : Bits} {o : Operation} (h : bitDecode a = some o) :
    OperationFields a o := by
  obtain ⟨j, s, t, z⟩ := o
  obtain ⟨hj, h⟩ := decode_pair_fields h
  obtain ⟨hs, h⟩ := decode_pair_fields h
  obtain ⟨ht, hz⟩ := decode_pair_fields h
  exact ⟨value_of_decode hj, value_of_decode hs, value_of_decode ht, value_of_decode hz⟩

private structure Shape (i : Instance) (c : Certificate) : Prop where
  twoMachines : i.1.1 = 2
  jobsPositive : 0 < c.1
  stagesPositive : 0 < c.2.1
  jobsCount : c.1 = i.1.2.2.1.length
  stagesCount : c.2.1 = i.1.2.1.length
  releaseCount : i.2.length = i.1.2.2.1.length
  rowLengths : ∀ row ∈ i.1.2.2.1, row.length = i.1.2.1.length
  machinesInRange : ∀ row ∈ i.1.2.1, ∀ k ∈ row, k < i.1.1

private theorem baseCheck_iff {x w : Bits} {i : Instance} {c : Certificate}
    (hx : InstanceFields x i) (hw : CertificateFields w c) : baseCheck x w = true ↔ Shape i c := by
  have hrows : allF sameSize (stageField x) (jobField x) = true ↔
      ∀ row ∈ i.1.2.2.1, row.length = i.1.2.1.length :=
    allF_iff hx.jobs fun _ _ h => (sameSize_iff hx.stages h).trans eq_comm
  have hmachines : allF validMachines (firstFrame (firstFrame x)) (stageField x) = true ↔
      ∀ row ∈ i.1.2.1, ∀ k ∈ row, k < i.1.1 :=
    allF_iff hx.stages fun _ _ h => by rw [validMachines_iff h, hx.machines]
  simp only [baseCheck, Bool.and_eq_true, natEq, natLt, decide_eq_true_eq, hx.machines,
    hw.jobs, hw.stages, decode_encodeNat, frameCountEq_decode hx.jobs,
    frameCountEq_decode hx.stages, sameSize_iff hx.releases hx.jobs, hrows, hmachines]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hm, hn⟩, hr⟩, hj⟩, hs⟩, hl⟩, hrow⟩, hk⟩
    exact ⟨hm, hn, hr, hj.symm, hs.symm, hl, hrow, hk⟩
  · rintro ⟨hm, hn, hr, hj, hs, hl, hrow, hk⟩
    exact ⟨⟨⟨⟨⟨⟨⟨hm, hn⟩, hr⟩, hj.symm⟩, hs.symm⟩, hl⟩, hrow⟩, hk⟩

private def Bounded (i : Instance) (o : Operation) : Prop :=
  o.1 < i.1.2.2.1.length ∧ o.2.1 < i.1.2.1.length

private def Times (i : Instance) (o : Operation) : Prop :=
  i.2.getD o.1 0 ≤ o.2.2.1 ∧ o.2.2.2 ≤ i.1.2.2.2 ∧
    o.2.2.1 + ((i.1.2.2.1.getD o.1 []).getD o.2.1 0) = o.2.2.2

private theorem bounds_iff {x a : Bits} {i : Instance} {o : Operation}
    (hx : InstanceFields x i) (ha : OperationFields a o) :
    withinBounds x a = true ↔ Bounded i o := by
  simp [withinBounds, Bounded, frameLt_decode hx.jobs, frameLt_decode hx.stages,
    ha.job, ha.stage]

private theorem frameAt_getD {α : Type} [BitstringEncoding α] {x j : Bits} {as : List α}
    (hx : bitDecode x = some as) (hj : decodeNat j < as.length) (default : α) :
    bitDecode (frameAt j x) = some (as.getD (decodeNat j) default) := by
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using frameAt_decode hx hj

private theorem times_iff {x a : Bits} {i : Instance} {c : Certificate} {o : Operation}
    (hx : InstanceFields x i) (ha : OperationFields a o) (hs : Shape i c)
    (hb : Bounded i o) : timesCheck x a = true ↔ Times i o := by
  have hj : decodeNat (firstFrame a) < i.1.2.2.1.length := ha.job ▸ hb.1
  have hr := frameAt_getD hx.releases (hs.releaseCount.symm ▸ hj) 0
  have hp := frameAt_getD hx.jobs hj []
  have hrow : (i.1.2.2.1.getD (decodeNat (firstFrame a)) []).length = i.1.2.1.length := by
    apply hs.rowLengths
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hz := frameAt_getD hp (hrow.symm ▸ (ha.stage ▸ hb.2)) 0
  simp [timesCheck, Times, natLe, natLt, addEq, value_of_decode hr, value_of_decode hz,
    ha.job, ha.stage, ha.start, ha.finish, hx.deadline, and_assoc]

private theorem origin_iff {a : Bits} {o : Operation} (h : bitDecode a = some o) :
    origin a = true ↔ o.1 = 0 ∧ o.2.1 = 0 := by
  have ha := operationFields h
  have hzero : decodeNat [] = 0 := rfl
  simp [origin, natEq, ha.job, ha.stage, hzero]

private def Coverage (c : Certificate) (o : Operation) : Prop :=
  (o.1 + 1 = c.1 ∨ ∃ p ∈ c.2.2, o.1 + 1 = p.1 ∧ o.2.1 = p.2.1) ∧
  (o.2.1 + 1 = c.2.1 ∨ ∃ p ∈ c.2.2, o.1 = p.1 ∧ o.2.1 + 1 = p.2.1)

private theorem coverage_iff {w a : Bits} {c : Certificate} {o : Operation}
    (hw : CertificateFields w c) (ha : OperationFields a o) :
    coverageCheck w a = true ↔ Coverage c o := by
  have hNextJob : anyF nextJob a (afterFrame (afterFrame w)) = true ↔
      ∃ p ∈ c.2.2, o.1 + 1 = p.1 ∧ o.2.1 = p.2.1 :=
    anyF_iff hw.operations fun _ _ h => by
      have hp := operationFields h
      simp [nextJob, addEq, natEq, decode_encodeNat, ha.job, ha.stage, hp.job, hp.stage]
  have hNextStage : anyF nextStage a (afterFrame (afterFrame w)) = true ↔
      ∃ p ∈ c.2.2, o.1 = p.1 ∧ o.2.1 + 1 = p.2.1 :=
    anyF_iff hw.operations fun _ _ h => by
      have hp := operationFields h
      simp [nextStage, addEq, natEq, decode_encodeNat, ha.job, ha.stage, hp.job, hp.stage]
  simp [coverageCheck, Coverage, addEq, decode_encodeNat, ha.job, ha.stage,
    hw.jobs, hw.stages, hNextJob, hNextStage]

private def machinesFor (i : Instance) (o : Operation) : List ℕ := i.1.2.1.getD o.2.1 []

private def Separated (a b : Operation) : Prop :=
  a.2.2.1 = a.2.2.2 ∨ b.2.2.1 = b.2.2.2 ∨
    a.2.2.2 ≤ b.2.2.1 ∨ b.2.2.2 ≤ a.2.2.1

private def PairOK (i : Instance) (a b : Operation) : Prop :=
  (a.2.1 = b.2.1 ∨ (machinesFor i a).toFinset ≠ (machinesFor i b).toFinset) ∧
  ((a.1 = b.1 ∧ a.2.1 = b.2.1) ∨
    ¬ (a.1 = b.1 ∨ ∃ k, k ∈ machinesFor i a ∧ k ∈ machinesFor i b) ∨ Separated a b)

private theorem subset_both_iff (a b : List ℕ) :
    ((∀ k ∈ b, k ∈ a) ∧ (∀ k ∈ a, k ∈ b)) ↔ a.toFinset = b.toFinset := by
  constructor
  · rintro ⟨hb, ha⟩
    ext k
    simpa only [List.mem_toFinset] using ⟨ha k, hb k⟩
  · intro h
    have key : ∀ k, k ∈ a ↔ k ∈ b := by
      intro k
      simpa only [List.mem_toFinset] using
        (show k ∈ a.toFinset ↔ k ∈ b.toFinset by rw [h])
    exact ⟨fun k => (key k).mpr, fun k => (key k).mp⟩

private theorem pair_iff {x a b : Bits} {i : Instance} {u v : Operation}
    (hx : InstanceFields x i) (ha : OperationFields a u) (hb : OperationFields b v)
    (hu : Bounded i u) (hv : Bounded i v) : pairCheck x a b = true ↔ PairOK i u v := by
  have hma : bitDecode (frameAt (stageIndex a) (stageField x)) = some (machinesFor i u) := by
    have he := frameAt_getD hx.stages (ha.stage ▸ hu.2) []
    rw [ha.stage] at he
    exact he
  have hmb : bitDecode (frameAt (stageIndex b) (stageField x)) = some (machinesFor i v) := by
    have he := frameAt_getD hx.stages (hb.stage ▸ hv.2) []
    rw [hb.stage] at he
    exact he
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> simp
  simp only [pairCheck, PairOK, Separated, natLe, natLt, natEq, Bool.and_eq_true,
    Bool.or_eq_true, neg, decide_eq_true_eq, Nat.not_lt, ha.job, hb.job, ha.stage, hb.stage,
    ha.start, hb.start, ha.finish, hb.finish, subsetMachines_iff hma hmb,
    subsetMachines_iff hmb hma, subset_both_iff, shareMachine_iff hma hmb, or_assoc]

private structure Checked (i : Instance) (c : Certificate) : Prop where
  shape : Shape i c
  origin : ∃ o ∈ c.2.2, o.1 = 0 ∧ o.2.1 = 0
  times : ∀ o ∈ c.2.2, Bounded i o ∧ Times i o
  covered : ∀ o ∈ c.2.2, Coverage c o
  pairs : ∀ a ∈ c.2.2, ∀ b ∈ c.2.2, PairOK i a b

private theorem checkRaw_iff {x w : Bits} {i : Instance} {c : Certificate}
    (hi : bitDecode x = some i) (hc : bitDecode w = some c) :
    checkRaw x w = true ↔ Checked i c := by
  have hx := instanceFields hi
  have hw := certificateFields hc
  have ho := anyF_iff hw.operations (P := fun _ => origin) (c := []) fun _ _ => origin_iff
  have hv := allF_iff hw.operations (P := coverageCheck) (c := w)
    fun _ _ h => coverage_iff hw (operationFields h)
  have ht (hs : Shape i c) :
      allF (fun x a => withinBounds x a && timesCheck x a) x
        (afterFrame (afterFrame w)) = true ↔ ∀ o ∈ c.2.2, Bounded i o ∧ Times i o :=
    allF_iff hw.operations fun _ o h => by
      have ha := operationFields h
      rw [Bool.and_eq_true, bounds_iff hx ha]
      by_cases hb : Bounded i o
      · rw [times_iff hx ha hs hb]
      · simp [hb]
  have hp (hb : ∀ o ∈ c.2.2, Bounded i o) :
      allF (fun z a => allF (fun d b => pairCheck (firstFrame d) (afterFrame d) b)
        (pack (firstFrame z) a) (afterFrame z)) (pack x (afterFrame (afterFrame w)))
        (afterFrame (afterFrame w)) = true ↔
        ∀ a ∈ c.2.2, ∀ b ∈ c.2.2, PairOK i a b := by
    apply allF_mem_iff hw.operations
    intro a u hu hum
    simp only [first_pack, after_pack]
    apply allF_mem_iff hw.operations
    intro b v hv hvm
    rw [first_pack, after_pack]
    exact pair_iff hx (operationFields hu) (operationFields hv) (hb u hum) (hb v hvm)
  simp only [checkRaw, Bool.and_eq_true, baseCheck_iff hx hw, ho, hv]
  constructor
  · rintro ⟨⟨⟨⟨hs, ho⟩, htime⟩, hcov⟩, hpair⟩
    have htime := (ht hs).1 htime
    exact ⟨hs, ho, htime, hcov, (hp fun o h => (htime o h).1).1 hpair⟩
  · rintro ⟨hs, ho, htime, hcov, hpair⟩
    exact ⟨⟨⟨⟨hs, ho⟩, (ht hs).2 htime⟩, hcov⟩, (hp fun o h => (htime o h).1).2 hpair⟩

/-! ### Checked certificates and schedules -/

private theorem all_present {i : Instance} {c : Certificate} (h : Checked i c) :
    ∀ j < c.1, ∀ s < c.2.1, ∃ a ∈ c.2.2, a.1 = j ∧ a.2.1 = s := by
  have jobs (j : ℕ) (hj : j < c.1) : ∃ a ∈ c.2.2, a.1 = j ∧ a.2.1 = 0 := by
    induction j with
    | zero => exact h.origin
    | succ j ih =>
      obtain ⟨a, ha, haj, has⟩ := ih (by omega)
      rcases (h.covered a ha).1 with hend | ⟨b, hb, hbj, hbs⟩
      · omega
      · exact ⟨b, hb, by omega, by omega⟩
  intro j hj s hs
  induction s with
  | zero => exact jobs j hj
  | succ s ih =>
    obtain ⟨a, ha, haj, has⟩ := ih (by omega)
    rcases (h.covered a ha).2 with hend | ⟨b, hb, hbj, hbs⟩
    · omega
    · exact ⟨b, hb, by omega, by omega⟩

private theorem disjoint_iff {t z u v : ℕ} (ht : t ≤ z) (hu : u ≤ v) :
    Disjoint (Finset.Ico t z) (Finset.Ico u v) ↔ t = z ∨ u = v ∨ z ≤ u ∨ v ≤ t := by
  simp only [Finset.disjoint_left, Finset.mem_Ico]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact h (a := max t u) ⟨le_max_left _ _, max_lt (by omega) (by omega)⟩
      ⟨le_max_right _ _, max_lt (by omega) (by omega)⟩
  · rintro (he | he | hle | hle) k hk hm <;> omega

private theorem machinesFor_eq {i : Instance} {a : Operation} {s : Stage i.1}
    (h : a.2.1 = s.val) : machinesFor i a = i.1.2.1.get s := by
  rw [machinesFor, h]
  simp [List.getD_eq_getElem?_getD]

private theorem timeValue_eq {i : Instance} {a : Operation} {j : Job i.1} {s : Stage i.1}
    (hj : a.1 = j.val) (hs : a.2.1 = s.val) :
    (i.1.2.2.1.getD a.1 []).getD a.2.1 0 = processingTime i.1 j s := by
  rw [hj, hs]
  simp [processingTime, List.getD_eq_getElem?_getD]

private theorem checked_sound {i : Instance} {c : Certificate} (h : Checked i c) :
    WellFormed i ∧ MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanFeasible i := by
  classical
  have hp (j : Job i.1) (s : Stage i.1) :
      ∃ a ∈ c.2.2, a.1 = j.val ∧ a.2.1 = s.val :=
    all_present h j.val (h.shape.jobsCount.symm ▸ j.isLt)
      s.val (h.shape.stagesCount.symm ▸ s.isLt)
  choose a ham haj has using hp
  have htimes (j : Job i.1) (s : Stage i.1) := (h.times _ (ham j s)).2
  have hend (j : Job i.1) (s : Stage i.1) :
      (a j s).2.2.1 + processingTime i.1 j s = (a j s).2.2.2 := by
    rw [← timeValue_eq (haj j s) (has j s)]
    exact (htimes j s).2.2
  have hle (j : Job i.1) (s : Stage i.1) : (a j s).2.2.1 ≤ (a j s).2.2.2 :=
    (hend j s) ▸ Nat.le_add_right _ _
  let σ (j : Job i.1) (s : Stage i.1) := (a j s).2.2.1
  let j₀ : Job i.1 := ⟨0, h.shape.jobsCount ▸ h.shape.jobsPositive⟩
  have hnd : (i.1.2.1.map List.toFinset).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro s t he
    let s' : Stage i.1 := ⟨s.val, by simpa using s.isLt⟩
    let t' : Stage i.1 := ⟨t.val, by simpa using t.isLt⟩
    have key := (h.pairs _ (ham j₀ s') _ (ham j₀ t')).1
    rw [has, has, machinesFor_eq (has j₀ s'), machinesFor_eq (has j₀ t')] at key
    have he' : (i.1.2.1.get s').toFinset = (i.1.2.1.get t').toFinset := by
      simpa [List.get_eq_getElem, s', t'] using he
    exact Fin.ext (key.resolve_right (not_not_intro he'))
  refine ⟨⟨⟨h.shape.twoMachines, ⟨?_, h.shape.machinesInRange, hnd⟩, h.shape.rowLengths,
    h.shape.jobsCount ▸ h.shape.jobsPositive⟩, h.shape.releaseCount⟩, σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro he
    have hp := h.shape.stagesCount ▸ h.shape.stagesPositive
    simp [he] at hp
  · intro j s t hst
    have key := (h.pairs _ (ham j s) _ (ham j t)).2
    rw [haj, haj, has, has] at key
    have hsep := (key.resolve_left (fun he => hst (Fin.ext he.2))).resolve_left
      (fun hn => hn (Or.inl rfl))
    change Disjoint (Finset.Ico _ _) (Finset.Ico _ _)
    dsimp only [σ]
    rw [hend, hend]
    exact (disjoint_iff (hle j s) (hle j t)).2 hsep
  · intro j s k t hne hshare
    have key := (h.pairs _ (ham j s) _ (ham k t)).2
    rw [haj, haj, has, has, machinesFor_eq (has j s), machinesFor_eq (has k t)] at key
    have hconflict := key.resolve_left (fun he => hne (Prod.ext (Fin.ext he.1) (Fin.ext he.2)))
    have hsep := hconflict.resolve_left (fun hn => hn (Or.inr hshare))
    dsimp only [σ]
    rw [hend, hend]
    exact (disjoint_iff (hle j s) (hle k t)).2 hsep
  · intro j s
    simpa [σ, haj j s] using (htimes j s).1
  · intro j
    apply Finset.sup_le
    intro s _
    simpa [σ, hend j s] using (htimes j s).2.1

private def recordFor (i : Instance) (σ : Job i.1 → Stage i.1 → ℕ)
    (j : Job i.1) (s : Stage i.1) : Operation :=
  (j.val, s.val, σ j s, σ j s + processingTime i.1 j s)

private def certificateOf (i : Instance) (σ : Job i.1 → Stage i.1 → ℕ) : Certificate :=
  (i.1.2.2.1.length, i.1.2.1.length,
    (List.ofFn fun j : Job i.1 => List.ofFn fun s => recordFor i σ j s).flatten)

private theorem record_mem {i : Instance} {σ : Job i.1 → Stage i.1 → ℕ} {a : Operation} :
    a ∈ (certificateOf i σ).2.2 ↔ ∃ j s, a = recordFor i σ j s := by
  change _ ∈ (List.ofFn _).flatten ↔ _
  simp only [List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, h⟩
    obtain ⟨s, hs⟩ := List.mem_ofFn.mp h
    exact ⟨j, s, hs.symm⟩
  · rintro ⟨j, s, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, List.mem_ofFn.mpr ⟨s, rfl⟩⟩

private theorem end_le {i : Instance} {σ : Job i.1 → Stage i.1 → ℕ}
    (h : ∀ j, completionTime (processingTime i.1) σ j ≤ i.1.2.2.2)
    (j : Job i.1) (s : Stage i.1) : σ j s + processingTime i.1 j s ≤ i.1.2.2.2 :=
  (Finset.le_sup (s := Finset.univ) (f := fun s => σ j s + processingTime i.1 j s)
    (Finset.mem_univ s)).trans (h j)

private theorem checked_complete {i : Instance} {σ : Job i.1 → Stage i.1 → ℕ}
    (hw : WellFormed i) (hd : IsMPTOpenShopSchedule i.1.2.1 (processingTime i.1) σ)
    (hr : ∀ (j : Job i.1) s, i.2.getD j 0 ≤ σ j s)
    (hk : ∀ j, completionTime (processingTime i.1) σ j ≤ i.1.2.2.2) :
    Checked i (certificateOf i σ) := by
  rcases hw with ⟨⟨hm, ⟨hs, hmachines, hnd⟩, hrows, hj⟩, hl⟩
  have hs' : 0 < i.1.2.1.length := List.length_pos_iff.mpr hs
  refine ⟨⟨hm, hj, hs', rfl, rfl, hl, hrows, hmachines⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, record_mem.mpr ⟨⟨0, hj⟩, ⟨0, hs'⟩, rfl⟩, rfl, rfl⟩
  · intro a ha
    obtain ⟨j, s, rfl⟩ := record_mem.mp ha
    refine ⟨⟨j.isLt, s.isLt⟩, hr j s, end_le hk j s, ?_⟩
    rw [timeValue_eq (a := recordFor i σ j s) (j := j) (s := s) rfl rfl]
    rfl
  · intro a ha
    obtain ⟨j, s, rfl⟩ := record_mem.mp ha
    constructor
    · by_cases h : j.val + 1 < i.1.2.2.1.length
      · exact Or.inr ⟨_, record_mem.mpr ⟨⟨j.val + 1, h⟩, s, rfl⟩, rfl, rfl⟩
      · exact Or.inl (Nat.le_antisymm j.isLt (Nat.le_of_not_gt h))
    · by_cases h : s.val + 1 < i.1.2.1.length
      · exact Or.inr ⟨_, record_mem.mpr ⟨j, ⟨s.val + 1, h⟩, rfl⟩, rfl, rfl⟩
      · exact Or.inl (Nat.le_antisymm s.isLt (Nat.le_of_not_gt h))
  · intro a ha b hb
    obtain ⟨j, s, rfl⟩ := record_mem.mp ha
    obtain ⟨k, t, rfl⟩ := record_mem.mp hb
    rw [PairOK, machinesFor_eq (s := s) rfl, machinesFor_eq (s := t) rfl]
    refine ⟨?_, ?_⟩
    · by_cases h : s.val = t.val
      · exact Or.inl h
      · refine Or.inr fun he => h ?_
        have he' : (i.1.2.1.map List.toFinset).get ⟨s.val, by simp⟩ =
            (i.1.2.1.map List.toFinset).get ⟨t.val, by simp⟩ := by
          simpa [List.get_eq_getElem] using he
        have hi := (List.nodup_iff_injective_get.mp hnd) he'
        exact congrArg (fun q : Fin (i.1.2.1.map List.toFinset).length => q.val) hi
    · by_cases h : (j, s) = (k, t)
      · exact Or.inl ⟨congrArg (fun a => a.1.val) h, congrArg (fun a => a.2.val) h⟩
      · refine Or.inr ?_
        by_cases hc : j.val = k.val ∨ ∃ m, m ∈ i.1.2.1.get s ∧ m ∈ i.1.2.1.get t
        · apply Or.inr
          apply (disjoint_iff (Nat.le_add_right _ _) (Nat.le_add_right _ _)).1
          rcases hc with hjob | hmachine
          · have hjob : j = k := Fin.ext hjob
            subst k
            exact hd.1 j s t (fun he => h (by rw [he]))
          · exact hd.2 j s k t h hmachine
        · exact Or.inl hc

private theorem operations_length (i : Instance) (σ : Job i.1 → Stage i.1 → ℕ) :
    (certificateOf i σ).2.2.length = i.1.2.2.1.length * i.1.2.1.length := by
  simp [certificateOf, List.length_flatten, List.map_ofFn, Function.comp_def, List.ofFn_const,
    List.sum_replicate]

private theorem encode_operations_le (ops : List Operation) (m : ℕ)
    (h : ∀ a ∈ ops, a.1.size ≤ m ∧ a.2.1.size ≤ m ∧ a.2.2.1.size ≤ m ∧ a.2.2.2.size ≤ m) :
    (bitEncode ops).length ≤ ops.length * (14 * m + 7) := by
  induction ops with
  | nil => exact Nat.zero_le _
  | cons a ops ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    change (delimit (delimit (bitEncode a.1) ++
      (delimit (bitEncode a.2.1) ++ (delimit (bitEncode a.2.2.1) ++ bitEncode a.2.2.2))) ++
      bitEncode ops).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul]
    omega

private noncomputable def certificateBound : Polynomial ℕ :=
  Polynomial.C 4 * (Polynomial.X + 1) + Polynomial.C 2 +
    Polynomial.X ^ 2 * (Polynomial.C 14 * (Polynomial.X + 1) + Polynomial.C 7)

private theorem certificate_short {x : Bits} {i : Instance} {σ : Job i.1 → Stage i.1 → ℕ}
    (hi : bitDecode x = some i)
    (hk : ∀ j, completionTime (processingTime i.1) σ j ≤ i.1.2.2.2) :
    (bitEncode (certificateOf i σ)).length ≤ certificateBound.eval x.length := by
  have hx := instanceFields hi
  have l₁ := length_frames x
  have l₂ := length_frames (firstFrame x)
  have l₃ := length_frames (afterFrame (firstFrame x))
  have l₄ := length_frames (afterFrame (afterFrame (firstFrame x)))
  have hj : i.1.2.2.1.length ≤ x.length := by
    have := decoded_list_length_le hx.jobs
    unfold jobField at this
    omega
  have hs : i.1.2.1.length ≤ x.length := by
    have := decoded_list_length_le hx.stages
    unfold stageField at this
    omega
  have hd : i.1.2.2.2.size ≤ x.length + 1 := by
    have hd := length_normalizeNat_le (deadlineField x)
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, hx.deadline] at hd
    unfold deadlineField at hd
    omega
  have hpow (n : ℕ) : n < 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hb (n : ℕ) (hn : n ≤ x.length) : n.size ≤ x.length + 1 :=
    (Nat.size_le.mpr (hn.trans_lt (hpow _))).trans (Nat.le_succ _)
  have hops := encode_operations_le (certificateOf i σ).2.2 (x.length + 1) (by
    intro a ha
    obtain ⟨j, s, rfl⟩ := record_mem.mp ha
    exact ⟨hb j.val (j.isLt.le.trans hj), hb s.val (s.isLt.le.trans hs),
      (Nat.size_le_size (Nat.le_add_right _ _)).trans
        ((Nat.size_le_size (end_le hk j s)).trans hd),
      (Nat.size_le_size (end_le hk j s)).trans hd⟩)
  rw [operations_length] at hops
  have hmul := Nat.mul_le_mul_right (14 * (x.length + 1) + 7) (Nat.mul_le_mul hj hs)
  have hnj := hb _ hj
  have hns := hb _ hs
  change (delimit (bitEncode i.1.2.2.1.length) ++
    (delimit (bitEncode i.1.2.1.length) ++ bitEncode (certificateOf i σ).2.2)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    certificateBound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, pow_two]
  omega

end Helpers

/-- **`OMPT2|r_i|C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopTwoMachinesReleaseMakespan_mem_NP :
    multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨certificateBound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec, verify, hx]
  | some i =>
    simp only [multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hd, hr, hk⟩
      refine ⟨bitEncode (certificateOf i σ), certificate_short hx hk, ?_⟩
      have hc := bitDecode_bitEncode (certificateOf i σ)
      simpa [verify, hx, hc] using
        (checkRaw_iff hx hc).2 (checked_complete hw hd hr hk)
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Certificate) w with
      | none => simp [verify, hx, hc] at hv
      | some c =>
        exact checked_sound ((checkRaw_iff hx hc).1 (by simpa [verify, hx, hc] using hv))

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesReleaseMakespan
