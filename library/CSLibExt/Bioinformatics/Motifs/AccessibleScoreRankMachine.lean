/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Motifs.AccessibleScoreTables
public import CSLibExt.Bioinformatics.Motifs.AccessibleScoreDefs

/-!
# The rank search is a polynomial-time machine

A register machine runs the binary search of `accessibleViaThreshold` on binary numerals: the
middle rank is the floor of half the sum of the bounds. The oracle is called on the table,
the rank and the size, and the sign and magnitude of its answer are compared with the target.
The machine runs for one more step than the length of its initial encoding. The rank search
can finish before that iteration budget is exhausted.
-/

@[expose] public section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.Fueled
open WantedExt.Biology.AccessibleScoreWanted

namespace Cslib.Bioinformatics.Motifs.PWM

/-- Decode the argument `(table, (rank, size))` of a threshold oracle from its encoding.

Source: derived here. -/
def decThr (x : List Bool) : List Bool × ℕ × ℕ :=
  (unframeBits (field true false x),
    (bitsVal (field true false (field false true x)),
      bitsVal (field false true (field false true x))))

theorem decThr_encode (q : List Bool × ℕ × ℕ) : decThr (bitEncode q) = q := by
  rcases q with ⟨l, a, b⟩
  change decThr (delimit (bitEncode l) ++ (delimit (encodeNat a) ++ encodeNat b)) = _
  simp [decThr, field_delimit, unframeBits_encode, bitsVal_encodeNat]

theorem isPolyTime_decThr : IsPolyTime decThr := by
  have hU := isPolyTime_unframeBits
  have hC := isPolyTime_canonF
  have hF1 := polyField true false
  have hF2 := polyField false true
  have hA : IsPolyTime fun y =>
      delimit (frameBits (unframeBits (field true false (unframeBits y)))) :=
    (((hU.comp hF1).comp hU).comp isPolyTime_frameBits).comp polyDelimit
  have hB : IsPolyTime fun y => delimit (canonF (field true false (field false true
      (unframeBits y)))) :=
    ((((hU.comp hF2).comp hF1).comp hC).comp polyDelimit)
  have hC' : IsPolyTime fun y => canonF (field false true (field false true (unframeBits y))) :=
    (((hU.comp hF2).comp hF2).comp hC)
  refine polyEncoded (f := fun y => delimit (frameBits (unframeBits (field true false
      (unframeBits y)))) ++ (delimit (canonF (field true false (field false true
      (unframeBits y)))) ++ canonF (field false true (field false true (unframeBits y)))))
    (polyAppend hA (polyAppend hB hC')) (fun x => ?_)
  simp only [unframeBits_encode, decThr, canonF_eq, frameBits_eq]
  rfl

/-- The answer of a threshold oracle for a table, a rank and a size given as bit strings: the
sign followed by the magnitude.

Source: derived here. -/
def oracleBits (f : List Bool × ℕ × ℕ → Bool × ℕ) (tab mid nn : List Bool) : List Bool :=
  (f (tab, (bitsVal mid, bitsVal nn))).1 :: encodeNat (f (tab, (bitsVal mid, bitsVal nn))).2

theorem rep_oracleBits {f : List Bool × ℕ × ℕ → Bool × ℕ} (hf : IsPolyTime f) :
    Rep (fun p : List Bool × List Bool × List Bool => oracleBits f p.1 p.2.1 p.2.2) := by
  have hfr : Rep f := Rep.of_dec hf decThr isPolyTime_decThr decThr_encode
  have hin : Rep (fun p : List Bool × List Bool × List Bool =>
      (p.1, (bitsVal p.2.1, bitsVal p.2.2))) :=
    Rep.pair Rep.fst (Rep.pair
      (Rep.comp (f := fun p : List Bool × List Bool × List Bool => p.2.1)
        (g := fun l : List Bool => bitsVal l)
        (Rep.comp (f := fun p : List Bool × List Bool × List Bool => p.2)
          (g := fun u : List Bool × List Bool => u.1) Rep.snd Rep.fst) Rep.natOfBits)
      (Rep.comp (f := fun p : List Bool × List Bool × List Bool => p.2.2)
        (g := fun l : List Bool => bitsVal l)
        (Rep.comp (f := fun p : List Bool × List Bool × List Bool => p.2)
          (g := fun u : List Bool × List Bool => u.2) Rep.snd Rep.snd) Rep.natOfBits))
  have hout : Rep (fun r : Bool × ℕ => r.1 :: encodeNat r.2) := by
    refine ⟨fun y => frameBits (field true false y) ++ frameBits (field false true y),
      polyAppend ((polyField true false).comp isPolyTime_frameBits)
        ((polyField false true).comp isPolyTime_frameBits), fun r => ?_⟩
    change frameBits (field true false (delimit [r.1] ++ encodeNat r.2)) ++
      frameBits (field false true (delimit [r.1] ++ encodeNat r.2)) = _
    rw [field_delimit, field_delimit, frameBits_eq, frameBits_eq]
    simp only [↓reduceIte, Bool.false_eq_true, List.append_nil, List.nil_append]
    rw [← Rep.bitEncode_append]
    rfl
  exact Rep.comp (f := fun p : List Bool × List Bool × List Bool =>
      f (p.1, (bitsVal p.2.1, bitsVal p.2.2)))
    (g := fun r : Bool × ℕ => r.1 :: encodeNat r.2)
    (Rep.comp (f := fun p : List Bool × List Bool × List Bool =>
        (p.1, (bitsVal p.2.1, bitsVal p.2.2))) (g := f) hin hfr) hout

/-! ### The search machine -/

/-- The first result of the comparison, as a one-bit string.

Source: derived here. -/
def ltBitF (p : List Bool × List Bool) : List Bool := [(cmpBits p.1 p.2).1]

/-- The second result of the comparison, as a one-bit string.

Source: derived here. -/
def eqBitF (p : List Bool × List Bool) : List Bool := [(cmpBits p.1 p.2).2]

theorem rep_ltBit : Rep ltBitF :=
  Rep.comp (f := fun p : List Bool × List Bool => cmpBits p.1 p.2)
    (g := fun q : Bool × Bool => [q.1]) Rep.cmpBits
    (Rep.comp (f := fun q : Bool × Bool => q.1) (g := fun b : Bool => [b]) Rep.fst rep_single)

theorem rep_eqBit : Rep eqBitF :=
  Rep.comp (f := fun p : List Bool × List Bool => cmpBits p.1 p.2)
    (g := fun q : Bool × Bool => [q.2]) Rep.cmpBits
    (Rep.comp (f := fun q : Bool × Bool => q.2) (g := fun b : Bool => [b]) Rep.snd rep_single)

section search

variable (f : List Bool × ℕ × ℕ → Bool × ℕ)
  (hO : Rep (fun p : List Bool × List Bool × List Bool => oracleBits f p.1 p.2.1 p.2.2))

/-- The middle rank.

Source: derived here. -/
def eMid : E := .tail (.call2 (fun p : List Bool × List Bool => addBits p.1 p.2) Rep.addBits
  (.reg 3) (.reg 4))

/-- The oracle's answer at the middle rank.

Source: derived here. -/
def eOut : E := .call3 (fun p : List Bool × List Bool × List Bool => oracleBits f p.1 p.2.1 p.2.2)
  hO (.reg 5) eMid (.reg 7)

/-- Whether the search stops without an answer.

Source: derived here. -/
def eStop : E :=
  .fn (fun a b _ => [a || b]) (.isNil (.reg 2))
    (.call2 ltBitF rep_ltBit (.reg 4) (.reg 3)) (.const [])

/-- Whether the middle score equals the target.

Source: derived here. -/
def eSEq : E :=
  .fn (fun sg e z => [(!sg && e) || (sg && z)]) (.head (eOut f hO))
    (.call2 eqBitF rep_eqBit (.tail (eOut f hO)) (.reg 6))
    (.fn (fun a b _ => [a && b]) (.call2 eqBitF rep_eqBit (.tail (eOut f hO)) (.const []))
      (.call2 eqBitF rep_eqBit (.reg 6) (.const [])) (.const []))

/-- Whether the target is below the middle score.

Source: derived here. -/
def eTLt : E :=
  .fn (fun sg l _ => [!sg && l]) (.head (eOut f hO))
    (.call2 ltBitF rep_ltBit (.reg 6) (.tail (eOut f hO))) (.const [])

/-- The program of the search machine. Registers: done flag, result flag, fuel, low rank, high
rank, table, target and size.

Source: derived here. -/
def srP : ℕ → E
  | 0 => .ite (.head (.reg 0)) (.reg 0)
      (.ite eStop (.const [true]) (.ite (eSEq f hO) (.const [true]) (.reg 0)))
  | 1 => .ite (.head (.reg 0)) (.reg 1)
      (.ite eStop (.const [false]) (.ite (eSEq f hO) (.const [true]) (.reg 1)))
  | 2 => .ite (.head (.reg 0)) (.reg 2)
      (.ite eStop (.reg 2) (.ite (eSEq f hO) (.reg 2) (.tail (.reg 2))))
  | 3 => .ite (.head (.reg 0)) (.reg 3)
      (.ite eStop (.reg 3) (.ite (eSEq f hO) (.reg 3)
        (.ite (eTLt f hO) (.call2 (fun p : List Bool × List Bool => addBits p.1 p.2) Rep.addBits
          eMid (.const [true])) (.reg 3))))
  | 4 => .ite (.head (.reg 0)) (.reg 4)
      (.ite eStop (.reg 4) (.ite (eSEq f hO) (.reg 4)
        (.ite (eTLt f hO) (.reg 4) (.call1 predBits Rep.predBits eMid))))
  | i => .reg i

/-- A state of the search machine.

Source: derived here. -/
def srSt (d r : Bool) (fuel lo hi tab tgt n : List Bool) : R8 :=
  ⟨[d], [r], fuel, lo, hi, tab, tgt, n⟩

/-- The middle rank of two ranks given as bit strings.

Source: derived here. -/
def srMid (lo hi : List Bool) : List Bool := (addBits lo hi).tail

/-- Whether the search stops: out of fuel, or an empty interval.

Source: derived here. -/
def srStop (fuel lo hi : List Bool) : Bool := fuel.isEmpty || (cmpBits hi lo).1

/-- Whether the oracle's score at the middle rank equals the target.

Source: derived here. -/
def srEq (tab tgt lo hi n : List Bool) : Bool :=
  (!(oracleBits f tab (srMid lo hi) n).headD false &&
      (cmpBits (oracleBits f tab (srMid lo hi) n).tail tgt).2) ||
    ((oracleBits f tab (srMid lo hi) n).headD false &&
      ((cmpBits (oracleBits f tab (srMid lo hi) n).tail []).2 && (cmpBits tgt []).2))

/-- Whether the target is below the oracle's score at the middle rank.

Source: derived here. -/
def srLt (tab tgt lo hi n : List Bool) : Bool :=
  !(oracleBits f tab (srMid lo hi) n).headD false &&
    (cmpBits tgt (oracleBits f tab (srMid lo hi) n).tail).1

theorem srStep (d r : Bool) (fuel lo hi tab tgt n : List Bool) :
    runStep (srP f hO) (srSt d r fuel lo hi tab tgt n) =
      if d = true then srSt d r fuel lo hi tab tgt n
      else if srStop fuel lo hi = true then srSt true false fuel lo hi tab tgt n
      else if srEq f tab tgt lo hi n = true then srSt true true fuel lo hi tab tgt n
      else if srLt f tab tgt lo hi n = true then
        srSt false r fuel.tail (addBits (srMid lo hi) [true]) hi tab tgt n
      else srSt false r fuel.tail lo (predBits (srMid lo hi)) tab tgt n := by
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simp [runStep, srP, eStop, eSEq, eTLt, eOut, eMid, E.eval, R8.get, srSt, ltBitF, eqBitF,
      srStop, srEq, srLt, srMid]
    split_ifs <;> simp_all
  · simp [runStep, srP, E.eval, R8.get, srSt]

theorem bitsVal_srMid (lo hi : List Bool) :
    bitsVal (srMid lo hi) = (bitsVal lo + bitsVal hi) / 2 := by
  have h := bitsVal_eq_head_tail (addBits lo hi)
  rw [bitsVal_addBits] at h
  have := Bool.toNat_le ((addBits lo hi).headD false)
  unfold srMid
  omega

theorem srStop_iff (fuel lo hi : List Bool) :
    srStop fuel lo hi = true ↔ fuel = [] ∨ bitsVal hi < bitsVal lo := by
  simp [srStop, (cmpBits_spec _ _).1]

theorem srEq_iff (tab tgt lo hi n : List Bool) :
    srEq f tab tgt lo hi n = true ↔
      signedOutput (f (tab, ((bitsVal lo + bitsVal hi) / 2, bitsVal n))) = (bitsVal tgt : ℤ) := by
  simp only [srEq, oracleBits, bitsVal_srMid]
  generalize f (tab, ((bitsVal lo + bitsVal hi) / 2, bitsVal n)) = o
  obtain ⟨sg, mg⟩ := o
  have h0 : bitsVal ([] : List Bool) = 0 := rfl
  cases sg <;> simp [signedOutput, (cmpBits_spec _ _).2, bitsVal_encodeNat, h0]

theorem srLt_iff (tab tgt lo hi n : List Bool) :
    srLt f tab tgt lo hi n = true ↔
      (bitsVal tgt : ℤ) < signedOutput (f (tab, ((bitsVal lo + bitsVal hi) / 2, bitsVal n))) := by
  simp only [srLt, oracleBits, bitsVal_srMid]
  generalize f (tab, ((bitsVal lo + bitsVal hi) / 2, bitsVal n)) = o
  obtain ⟨sg, mg⟩ := o
  cases sg <;> simp [signedOutput, (cmpBits_spec _ _).1, bitsVal_encodeNat]

theorem srDone (k : ℕ) (r : Bool) (fuel lo hi tab tgt n : List Bool) :
    (runStep (srP f hO))^[k] (srSt true r fuel lo hi tab tgt n) =
      srSt true r fuel lo hi tab tgt n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, srStep]
    simpa using ih

theorem srStep_stop (r : Bool) (fuel lo hi tab tgt n : List Bool)
    (h : srStop fuel lo hi = true) :
    runStep (srP f hO) (srSt false r fuel lo hi tab tgt n) =
      srSt true false fuel lo hi tab tgt n := by
  rw [srStep]; simp only [Bool.false_eq_true, ↓reduceIte, h]

theorem srStep_eq (r : Bool) (fuel lo hi tab tgt n : List Bool)
    (h1 : ¬ srStop fuel lo hi = true) (h : srEq f tab tgt lo hi n = true) :
    runStep (srP f hO) (srSt false r fuel lo hi tab tgt n) =
      srSt true true fuel lo hi tab tgt n := by
  rw [srStep]; simp only [Bool.false_eq_true, ↓reduceIte, h1, h]

theorem srStep_lt (r : Bool) (fuel lo hi tab tgt n : List Bool)
    (h1 : ¬ srStop fuel lo hi = true) (h2 : ¬ srEq f tab tgt lo hi n = true)
    (h : srLt f tab tgt lo hi n = true) :
    runStep (srP f hO) (srSt false r fuel lo hi tab tgt n) =
      srSt false r fuel.tail (addBits (srMid lo hi) [true]) hi tab tgt n := by
  rw [srStep]; simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, h]

theorem srStep_gt (r : Bool) (fuel lo hi tab tgt n : List Bool)
    (h1 : ¬ srStop fuel lo hi = true) (h2 : ¬ srEq f tab tgt lo hi n = true)
    (h : ¬ srLt f tab tgt lo hi n = true) :
    runStep (srP f hO) (srSt false r fuel lo hi tab tgt n) =
      srSt false r fuel.tail lo (predBits (srMid lo hi)) tab tgt n := by
  rw [srStep]; simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, h]

theorem srRun (tab tgt n : List Bool) : ∀ (fuel lo hi : List Bool) (k : ℕ),
    fuel.length + 1 ≤ k → 1 ≤ bitsVal lo →
    (((runStep (srP f hO))^[k] (srSt false false fuel lo hi tab tgt n)).a1.headD false) =
      searchRanks (fun j => signedOutput (f (tab, (j, bitsVal n)))) (bitsVal tgt : ℤ)
        fuel.length (bitsVal lo) (bitsVal hi) := by
  intro fuel
  induction fuel with
  | nil =>
    intro lo hi k hk _
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have : srStop [] lo hi = true := by simp [srStop]
    rw [Function.iterate_succ_apply, srStep_stop f hO _ _ _ _ _ _ _ this, srDone]
    simp [srSt, searchRanks]
  | cons b fuel ih =>
    intro lo hi k hk hlo
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    by_cases hs : srStop (b :: fuel) lo hi = true
    · have hlt : bitsVal hi < bitsVal lo := by
        rcases (srStop_iff _ _ _).mp hs with h | h
        · exact absurd h (by simp)
        · exact h
      rw [Function.iterate_succ_apply, srStep_stop f hO _ _ _ _ _ _ _ hs, srDone]
      simp [srSt, searchRanks, hlt]
    · have hlt : ¬ bitsVal hi < bitsVal lo := by
        intro h; exact hs ((srStop_iff _ _ _).mpr (Or.inr h))
      have hle : bitsVal lo ≤ bitsVal hi := by omega
      by_cases he : srEq f tab tgt lo hi n = true
      · have he' := (srEq_iff f tab tgt lo hi n).mp he
        rw [Function.iterate_succ_apply, srStep_eq f hO _ _ _ _ _ _ _ hs he, srDone]
        simp [srSt, searchRanks, hlt, he']
      · have he' : ¬ signedOutput (f (tab, ((bitsVal lo + bitsVal hi) / 2, bitsVal n))) =
            (bitsVal tgt : ℤ) := fun h => he ((srEq_iff f tab tgt lo hi n).mpr h)
        by_cases hl : srLt f tab tgt lo hi n = true
        · have hl' := (srLt_iff f tab tgt lo hi n).mp hl
          rw [Function.iterate_succ_apply, srStep_lt f hO _ _ _ _ _ _ _ hs he hl]
          rw [List.tail_cons, ih _ _ k' (by simpa using hk)
            (by rw [bitsVal_addBits]; simp)]
          simp [searchRanks, hlt, he', hl', bitsVal_addBits, bitsVal_srMid]
        · have hl' : ¬ (bitsVal tgt : ℤ) <
              signedOutput (f (tab, ((bitsVal lo + bitsVal hi) / 2, bitsVal n))) :=
            fun h => hl ((srLt_iff f tab tgt lo hi n).mpr h)
          have hmid : 1 ≤ bitsVal (srMid lo hi) := by rw [bitsVal_srMid]; omega
          rw [Function.iterate_succ_apply, srStep_gt f hO _ _ _ _ _ _ _ hs he hl]
          rw [List.tail_cons, ih _ _ k' (by simpa using hk) hlo]
          have hp := bitsVal_predBits _ hmid
          have hm := bitsVal_srMid lo hi
          simp only [searchRanks, hlt, he', hl', ↓reduceIte, List.length_cons]
          rw [show bitsVal (predBits (srMid lo hi)) = (bitsVal lo + bitsVal hi) / 2 - 1 by omega]

set_option maxHeartbeats 400000 in
-- The case analysis over the five conditional register updates is large.
theorem srP_mx (s : R8) : (runStep (srP f hO) s).mx ≤ s.mx + 2 := by
  unfold R8.mx
  simp only [runStep, srP, E.eval, R8.get, eStop, eSEq, eTLt, eOut, eMid]
  have h1 := length_addBits s.a3 s.a4
  have h2 := length_addBits (addBits s.a3 s.a4).tail [true]
  have h3 := length_predBits (addBits s.a3 s.a4).tail
  have h4 : (addBits s.a3 s.a4).tail.length ≤ (addBits s.a3 s.a4).length := by simp
  have h5 : ([true] : List Bool).length = 1 := rfl
  split_ifs <;> simp <;> omega

end search

/-! ### The initial state and the polynomial-time bound -/

/-- `2 ^ m` in binary, for a list of length `m`: `m` zeros and then a one.

Source: derived here. -/
def pow2Raw : List Bool → List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => [true]) ()

theorem pow2Raw_eq (l : List Bool) : pow2Raw l = List.replicate l.length false ++ [true] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [pow2Raw, scan] at ih ⊢
    rw [ih]; simp [List.replicate_succ]

theorem isPolyTime_pow2Raw : IsPolyTime pow2Raw := polyScan _ _ _

theorem bitsVal_pow2Raw (l : List Bool) : bitsVal (pow2Raw l) = 2 ^ l.length := by
  rw [pow2Raw_eq]
  induction l.length with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, pow_succ]; omega

/-- The unary fuel list of the search: one more entry than the number of columns.

Source: derived here. -/
def thrFuel (x : List Bool) : List Bool := [false] ++ marks [false] (field false true x)

/-- The size of the rank range, `2 ^ m`, in binary.

Source: derived here. -/
def thrN (x : List Bool) : List Bool := pow2Raw (marks [false] (field false true x))

/-- The table with target zero, as a signed table.

Source: derived here. -/
def thrTab (x : List Bool) : List Bool := natTableToIntTable (natTableZero x)

/-- The target of a table.

Source: derived here. -/
def thrTgt (x : List Bool) : List Bool := field true false (field true false x)

/-- The initial state of the search machine on an input table.

Source: derived here. -/
def srInit (x : List Bool) : R8 :=
  srSt false false (thrFuel x) [true] (thrN x) (thrTab x) (thrTgt x) (thrN x)

theorem rep_srInit : Rep srInit := by
  have hm : IsPolyTime fun x : List Bool => marks [false] (field false true x) :=
    (polyField false true).comp (polyBlocks _ _ _)
  have hF : Rep thrFuel := Rep.of_list (polyAppend (isPolyTime_const [false]) hm)
  have hN : Rep thrN := Rep.of_list (hm.comp isPolyTime_pow2Raw)
  have hT : Rep thrTab := Rep.of_list (isPolyTime_natTableZero.comp isPolyTime_natTableToIntTable)
  have hG : Rep thrTgt :=
    Rep.of_list ((polyField true false).comp (polyField true false))
  exact R8.rep_mk (g0 := fun _ => [false]) (g1 := fun _ => [false]) (g2 := thrFuel)
    (g3 := fun _ => [true]) (g4 := thrN) (g5 := thrTab) (g6 := thrTgt) (g7 := thrN)
    (Rep.const _) (Rep.const _) hF (Rep.const _) hN hT hG hN

theorem srSt_enc_ge (d r : Bool) (fuel lo hi tab tgt n : List Bool) :
    fuel.length ≤ (bitEncode (srSt d r fuel lo hi tab tgt n)).length := by
  have h := R8.tot_le_enc (srSt d r fuel lo hi tab tgt n)
  unfold R8.tot at h
  have h2 : (srSt d r fuel lo hi tab tgt n).a2.length = fuel.length := rfl
  omega

theorem marks_fr_false (ps : List (List Bool)) :
    marks [false] (fr ps) = List.replicate ps.length false := by
  rw [fr, MetaMathlibExt.Complexity.NPComplete.EqualCardinalityPartition.frames, marks_frames]
  simp

section final

variable (f : List Bool × ℕ × ℕ → Bool × ℕ)
  (hO : Rep (fun p : List Bool × List Bool × List Bool => oracleBits f p.1 p.2.1 p.2.2))

/-- The decider built from an oracle for exact thresholds: a table check, then the search machine
run for one more step than the length of its initial encoding.

Source: derived here. -/
def thrAnswer (x : List Bool) : Bool :=
  tabValid x &&
    ((runStep (srP f hO))^[(bitEncode (srInit x)).length + 1] (srInit x)).a1.headD false

theorem isPolyTime_thrAnswer : IsPolyTime (thrAnswer f hO) := by
  have hl := isPolyTime_loop (init := srInit) rep_srInit (srP f hO) R8.mx 48 7 2
    R8.enc_le_mx (srP_mx f hO) R8.mx_le_enc
    (out := fun s : R8 => (R8.get 1 s).headD false)
    (Rep.comp (f := R8.get 1) (g := fun l : List Bool => l.headD false) (R8.rep_get 1)
      (Rep.headD false))
  exact (Rep.band' rep_tabValid (Rep.of_list hl)).isPolyTime

theorem accessibleViaThreshold_eq (x : List Bool) :
    accessibleViaThreshold f x = thrAnswer f hO x := by
  cases hd : decodeNatTable x with
  | none =>
    have hv : tabValid x = false := by
      by_contra h
      have := (tabValid_iff x).mp (by simpa using h)
      simp [hd] at this
    simp [accessibleViaThreshold, thrAnswer, hd, hv]
  | some p =>
    obtain ⟨cols, t⟩ := p
    have hx := decodeNatTable_eq_some.mp hd
    subst hx
    have hm : marks [false] (field false true (encodeNatTable cols t)) =
        List.replicate cols.length false := by
      have : field false true (encodeNatTable cols t) =
          fr ((cols.map Prod.snd).map encodeNat) := by
        rw [encodeNatTable_eq]
        simp [field_delimit, fr,
          MetaMathlibExt.Complexity.NPComplete.EqualCardinalityPartition.frames,
          row, List.flatMap_def, List.map_map, Function.comp_def]
      rw [this, marks_fr_false]; simp
    have htab : thrTab (encodeNatTable cols t) = encodeIntTable (castCols cols) 0 := by
      unfold thrTab
      rw [natTableZero_encode, natTableToIntTable_encode]; rfl
    have htgt : thrTgt (encodeNatTable cols t) = encodeNat t := by
      unfold thrTgt
      rw [encodeNatTable_eq]
      simp [field_delimit]
    have hN : thrN (encodeNatTable cols t) = List.replicate cols.length false ++ [true] := by
      unfold thrN; rw [hm, pow2Raw_eq]; simp
    have hF : thrFuel (encodeNatTable cols t) = false :: List.replicate cols.length false := by
      unfold thrFuel; rw [hm]; rfl
    have hinit : srInit (encodeNatTable cols t) =
        srSt false false (false :: List.replicate cols.length false) [true]
          (List.replicate cols.length false ++ [true]) (encodeIntTable (castCols cols) 0)
          (encodeNat t) (List.replicate cols.length false ++ [true]) := by
      unfold srInit; rw [htab, htgt, hN, hF]
    have hk := srSt_enc_ge false false (false :: List.replicate cols.length false) [true]
          (List.replicate cols.length false ++ [true]) (encodeIntTable (castCols cols) 0)
          (encodeNat t) (List.replicate cols.length false ++ [true])
    simp only [thrAnswer, tabValid_encode, Bool.true_and, hinit]
    rw [srRun f hO _ _ _ _ _ _ _
      (by simp only [List.length_cons, List.length_replicate] at hk ⊢; omega)
      (by simp)]
    have hlen : (false :: List.replicate cols.length false).length = cols.length + 1 := by simp
    have hv : bitsVal (List.replicate cols.length false ++ [true]) = 2 ^ cols.length := by
      have := bitsVal_pow2Raw (List.replicate cols.length false)
      rw [pow2Raw_eq] at this; simpa using this
    simp only [accessibleViaThreshold, decodeNatTable_encode, hlen, hv, bitsVal_encodeNat]
    rfl

end final

end Cslib.Bioinformatics.Motifs.PWM

namespace Cslib.Bioinformatics.Motifs.PWM

/-- A polynomial-time oracle for exact thresholds gives a polynomial-time decider.

Source: derived here. -/
theorem isPolyTime_accessibleViaThreshold {f : List Bool × ℕ × ℕ → Bool × ℕ}
    (hf : IsPolyTime f) : IsPolyTime (accessibleViaThreshold f) := by
  have hO := rep_oracleBits hf
  have h : accessibleViaThreshold f = thrAnswer f hO := funext (accessibleViaThreshold_eq f hO)
  rw [h]
  exact isPolyTime_thrAnswer f hO

end Cslib.Bioinformatics.Motifs.PWM
