/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSATDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSAT.Internal.Gates
import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSAT.Internal.PolyTools
import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSAT.Internal.Verifier
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Succinct 3SAT is in NEXP

`succinctThreeSatDec_mem_NEXP`: succinct 3SAT is in `NEXP`. A witness is the list of the values of
the variables, and `check` is the predicate that tests it.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Checking a descriptor -/

/-- Whether the gate `g.1` may stand at index `g.2` of a descriptor for `n`. -/
private def gateCheck (n : ℕ) (g : S3Gate × ℕ) : Bool :=
  decide (g.1.1 < 5) && (decide (2 < g.1.1) || decide (g.1.2.length = 1)) &&
    g.1.2.all fun r => decide (r < if g.1.1 = 0 then n + 2 else if g.1.1 = 1 then 2 else g.2)

private theorem gateCheck_iff (n b : ℕ) (g : S3Gate) :
    gateCheck n (g, b) = true ↔ GateOk n b g := by
  obtain ⟨k, l⟩ := g
  match k, l with
  | 0, [] | 0, [_] | 0, _ :: _ :: _ | 1, [] | 1, [_] | 1, _ :: _ :: _ | 2, [] | 2, [_]
  | 2, _ :: _ :: _ | 3, _ | 4, _ | _ + 5, _ => simp [gateCheck, GateOk]

/-! ### Evaluating a descriptor -/

/-- The value of input `r` of a descriptor for `n` on literal `j` of clause `i`, where
`a = ((n, i), j)`. -/
private def inputBit (a : (ℕ × ℕ) × ℕ) (r : ℕ) : Bool :=
  if r < a.1.1 then a.1.2.testBit r else decide (r < a.1.1 + 2) && a.2.testBit (r - a.1.1)

/-- The value of a gate on given values of the gates before it. -/
private def gateOut (a : (ℕ × ℕ) × ℕ) (v : List Bool) (g : S3Gate) : Bool :=
  if g.1 = 0 then g.2.any (inputBit a) else if g.1 = 1 then g.2.any fun r => decide (r = 1)
    else if g.1 = 2 then !g.2.any fun r => v.getD r false
      else if g.1 = 3 then g.2.all fun r => v.getD r false else g.2.any fun r => v.getD r false

/-- One step of the evaluation: the value of the gate `p.2` is added to the list `p.1.2`. -/
private def evalStep (p : (((ℕ × ℕ) × ℕ) × List Bool) × S3Gate) : ((ℕ × ℕ) × ℕ) × List Bool :=
  (p.1.1, p.1.2 ++ [gateOut p.1.1 p.1.2 p.2])

/-- The values of the gates. -/
private def values (a : (ℕ × ℕ) × ℕ) (C : List S3Gate) : List Bool :=
  (C.foldl (fun s g => evalStep (s, g)) (a, [])).2

private theorem inputBit_eq (n i j r : ℕ) :
    inputBit ((n, i), j) r = (s3BitsOf i n ++ s3BitsOf j 2).getD r false := by
  have hl : (s3BitsOf i n).length = n := by simp [s3BitsOf]
  unfold inputBit
  by_cases h : r < n
  · rw [ite_eq_left h, List.getD_append _ _ _ _ (by omega), getD_s3BitsOf]
    simp [h]
  · rw [ite_eq_right h, List.getD_append_right _ _ _ _ (by omega), getD_s3BitsOf, hl]
    congr 1
    exact decide_eq_decide.mpr (by simp only; omega)

private theorem gateOut_eq {n b : ℕ} (i j : ℕ) (v : List Bool) : ∀ {g : S3Gate}, GateOk n b g →
    gateOut ((n, i), j) v g = gateSem (fun r => (s3BitsOf i n ++ s3BitsOf j 2).getD r false)
      (fun r => v.getD r false) g
  | (0, [r]), _ => by simp [gateOut, gateSem, inputBit_eq]
  | (1, [_]), _ => by simp [gateOut, gateSem]
  | (2, [_]), _ => by simp [gateOut, gateSem]
  | (3, _), _ => rfl
  | (4, _), _ => rfl

private theorem values_eq {C : List S3Gate} {n : ℕ} (hC : OkFrom n 0 C) (i j : ℕ) :
    values ((n, i), j) C = s3CircuitEval C (s3BitsOf i n ++ s3BitsOf j 2) n := by
  have h : C.foldl (fun s g => evalStep (s, g)) (((n, i), j), []) =
      (((n, i), j), s3CircuitEval C (s3BitsOf i n ++ s3BitsOf j 2) n) := by
    induction C using List.reverseRecOn with
    | nil => rfl
    | append_singleton C g ih =>
      have hg : GateOk n C.length g := by simpa using hC C.length g (by simp)
      rw [List.foldl_append, ih fun k g' hk => hC k g' (by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1, hk]),
        s3CircuitEval_concat hg]
      simp only [List.foldl_cons, List.foldl_nil, evalStep, gateOut_eq i j _ hg]
  rw [values, h]

/-! ### Checking a witness -/

/-- Whether the assignment `p.2` satisfies literal `l.2` of clause `l.1` of the formula described
by `p.1`: some variable `q` has the bits of the output of the descriptor and the right value. -/
private def litCheck (p : (ℕ × List S3Gate) × List Bool) (l : ℕ × ℕ) : Bool :=
  (List.range p.2.length).any fun q => ((List.range p.2.length).all fun k =>
    q.testBit k == (decide (k < p.1.1) &&
      (values ((p.1.1, l.1), l.2) p.1.2).getD (p.1.2.length - (p.1.1 + 1) + k) false)) &&
    (p.2.getD q false == (values ((p.1.1, l.1), l.2) p.1.2).getD (p.1.2.length - 1) false)

/-- Whether `p.1` is a well-formed descriptor and the assignment `p.2` satisfies the formula. -/
private def check (p : (ℕ × List S3Gate) × List Bool) : Bool :=
  (decide (p.1.1 < p.1.2.length) && p.1.2.zipIdx.all (gateCheck p.1.1)) &&
    (List.range p.2.length).all fun i => (List.range 3).any fun j => litCheck p (i, j)

private theorem succLiteral_lt (C : List S3Gate) (n i j : ℕ) : (succLiteral C n i j).1 < 2 ^ n := by
  refine Nat.lt_pow_two_of_testBit _ fun k hk => ?_
  rw [succLiteral, testBit_s3BitsToNum, List.getD_eq_getElem?_getD, List.getElem?_take]
  simp [Nat.not_lt.mpr hk]

private theorem litCheck_iff {C : List S3Gate} {n : ℕ} {w : List Bool} (hC : OkFrom n 0 C)
    (hn : n < C.length) (hw : 2 ^ n ≤ w.length) (i j : ℕ) :
    litCheck ((n, C), w) (i, j) = true ↔
      w.getD (succLiteral C n i j).1 false = (succLiteral C n i j).2 := by
  simp only [litCheck, values_eq hC]
  set vs := s3CircuitEval C (s3BitsOf i n ++ s3BitsOf j 2) n with hvs
  have hl : vs.length = C.length := length_s3CircuitEval _ _ _
  have hout (k : ℕ) : (vs.drop (vs.length - (n + 1))).getD k false =
      vs.getD (C.length - (n + 1) + k) false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, hl, ← List.getD_eq_getElem?_getD]
  have hv (k : ℕ) : (succLiteral C n i j).1.testBit k =
      (decide (k < n) && vs.getD (C.length - (n + 1) + k) false) := by
    rw [succLiteral, testBit_s3BitsToNum, s3CircuitOutputs, ← hvs, ← hout,
      List.getD_eq_getElem?_getD, List.getElem?_take]
    by_cases hk : k < n <;> simp [hk]
  have hp : (succLiteral C n i j).2 = vs.getD (C.length - 1) false := by
    rw [succLiteral, s3CircuitOutputs, ← hvs, hout,
      show C.length - (n + 1) + n = C.length - 1 by omega]
  have hlt := succLiteral_lt C n i j
  have hbig {q k : ℕ} (hq : q < w.length) (hk : w.length ≤ k) : q.testBit k = false :=
    Nat.testBit_lt_two_pow (hq.trans (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right two_pos hk)))
  simp only [← hv, ← hp, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨q, hq, hbits, h⟩
    have hqv : q = (succLiteral C n i j).1 := Nat.eq_of_testBit_eq fun k => by
      by_cases hk : k < w.length
      · exact hbits k hk
      · rw [hbig hq (Nat.not_lt.mp hk), hbig (hlt.trans_le hw) (Nat.not_lt.mp hk)]
    rwa [← hqv]
  · exact fun h => ⟨_, hlt.trans_le hw, fun _ _ => rfl, h⟩

private theorem check_iff {C : List S3Gate} {n : ℕ} {w : List Bool}
    (hw : n < C.length → 2 ^ n ≤ w.length) : check ((n, C), w) = true ↔
      s3WellFormed C n ∧ ∀ i < w.length, succClauseSat C n (fun v => w.getD v false) i := by
  have hwf : (decide (n < C.length) && C.zipIdx.all (gateCheck n)) = true ↔ s3WellFormed C n := by
    rw [s3WellFormed_iff, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
    refine and_congr Iff.rfl ⟨fun h j g hg => ?_, fun h => ?_⟩
    · rw [Nat.zero_add]
      exact (gateCheck_iff n j g).mp (h (g, j) (List.mem_zipIdx_iff_getElem?.mpr hg))
    · rintro ⟨g, j⟩ hg
      have := h j g (List.mem_zipIdx_iff_getElem?.mp hg)
      rw [Nat.zero_add] at this
      exact (gateCheck_iff n j g).mpr this
  rw [check, Bool.and_eq_true, hwf]
  refine and_congr_right fun h => ?_
  obtain ⟨hn, hC⟩ := s3WellFormed_iff.mp h
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range, litCheck_iff hC hn (hw hn)]
  rfl

/-! ### The check takes polynomial time -/

private theorem polyRaw_gateCheck : PolyRaw fun p : ℕ × (S3Gate × ℕ) => gateCheck p.1 p.2 := by
  have hk : PolyRaw fun p : ℕ × (S3Gate × ℕ) => p.2.1.1 := polyRaw_snd (polyRaw_fst PolyRaw.fst)
  have hr : PolyRaw fun p : ℕ × (S3Gate × ℕ) => p.2.1.2 := polyRaw_snd (polyRaw_fst PolyRaw.snd)
  have hbound : PolyRaw fun p : ℕ × (S3Gate × ℕ) =>
      if p.2.1.1 = 0 then p.1 + 2 else if p.2.1.1 = 1 then 2 else p.2.2 :=
    polyRaw_ite (polyRaw_eq hk (PolyRaw.const 0)) (PolyRaw.natAdd PolyRaw.fst (PolyRaw.const 2))
      (polyRaw_ite (polyRaw_eq hk (PolyRaw.const 1)) (PolyRaw.const 2)
        (polyRaw_snd PolyRaw.snd))
  exact PolyRaw.boolOp and (PolyRaw.boolOp and (polyRaw_lt hk (PolyRaw.const 5))
    (PolyRaw.boolOp or (polyRaw_lt (PolyRaw.const 2) hk)
      (polyRaw_eq (PolyRaw.comp hr PolyRaw.length) (PolyRaw.const 1))))
    (polyRaw_all hr (polyRaw_lt PolyRaw.snd (polyRaw_fst hbound)))

private theorem polyRaw_inputBit : PolyRaw fun p : ((ℕ × ℕ) × ℕ) × ℕ => inputBit p.1 p.2 := by
  have hn : PolyRaw fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1 :=
    polyRaw_fst (polyRaw_fst PolyRaw.fst)
  exact polyRaw_ite (polyRaw_lt PolyRaw.snd hn)
    (polyRaw_testBit (polyRaw_fst (polyRaw_fst PolyRaw.snd)) PolyRaw.snd)
    (PolyRaw.boolOp and (polyRaw_lt PolyRaw.snd (PolyRaw.natAdd hn (PolyRaw.const 2)))
      (polyRaw_testBit (polyRaw_fst PolyRaw.snd) (PolyRaw.natSub PolyRaw.snd hn)))

private theorem polyRaw_evalStep : PolyRaw evalStep := by
  have hv : PolyRaw fun p : (((ℕ × ℕ) × ℕ) × List Bool) × S3Gate => p.1.2 :=
    polyRaw_fst PolyRaw.snd
  have hk : PolyRaw fun p : (((ℕ × ℕ) × ℕ) × List Bool) × S3Gate => p.2.1 :=
    polyRaw_snd PolyRaw.fst
  have hr : PolyRaw fun p : (((ℕ × ℕ) × ℕ) × List Bool) × S3Gate => p.2.2 :=
    polyRaw_snd PolyRaw.snd
  have hval : PolyRaw fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × S3Gate) × ℕ =>
      q.1.1.2.getD q.2 false := polyRaw_getD (polyRaw_fst hv) PolyRaw.snd
  have hin : PolyRaw fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × S3Gate) × ℕ =>
      inputBit q.1.1.1 q.2 :=
    PolyRaw.comp (PolyRaw.pair (polyRaw_fst (polyRaw_fst PolyRaw.fst)) PolyRaw.snd)
      polyRaw_inputBit
  have hany := polyRaw_any (p := fun a r => a.1.2.getD r false) hr hval
  have hg : PolyRaw fun p : (((ℕ × ℕ) × ℕ) × List Bool) × S3Gate => gateOut p.1.1 p.1.2 p.2 :=
    polyRaw_ite (polyRaw_eq hk (PolyRaw.const 0)) (polyRaw_any hr hin) <|
    polyRaw_ite (polyRaw_eq hk (PolyRaw.const 1))
      (polyRaw_any hr (polyRaw_eq PolyRaw.snd (PolyRaw.const 1))) <|
    polyRaw_ite (polyRaw_eq hk (PolyRaw.const 2)) (PolyRaw.boolOp (fun b _ => !b) hany hany) <|
    polyRaw_ite (polyRaw_eq hk (PolyRaw.const 3)) (polyRaw_all hr hval) hany
  exact PolyRaw.pair (polyRaw_fst PolyRaw.fst) (PolyRaw.append hv (PolyRaw.singleton hg))

private theorem polyRaw_values :
    PolyRaw fun p : ((ℕ × ℕ) × ℕ) × List S3Gate => values p.1 p.2 := by
  have hlen (c : ((ℕ × ℕ) × ℕ) × List Bool) (l : List S3Gate) :
      (bitEncode (l.foldl (fun s g => evalStep (s, g)) c)).length =
        (bitEncode c).length + 3 * l.length := by
    induction l generalizing c with
    | nil => rfl
    | cons g l ih =>
      rw [List.foldl_cons, ih, evalStep, PolyRaw.encode_prod, PolyRaw.encode_prod c,
        PolyRaw.encode_append, PolyRaw.encode_cons, PolyRaw.encode_bool, PolyRaw.encode_nil]
      simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
      omega
  have hfold := PolyRaw.foldl polyRaw_evalStep (Polynomial.C 3 * Polynomial.X) fun c l => by
    have h := PolyRaw.length_le_encode_list l
    rw [hlen, PolyRaw.encode_pair c l, List.length_append, length_delimit, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact PolyRaw.comp (PolyRaw.comp (PolyRaw.pair (PolyRaw.pair PolyRaw.fst PolyRaw.nil)
    PolyRaw.snd) hfold) PolyRaw.snd

private theorem polyRaw_litCheck :
    PolyRaw fun p : ((ℕ × List S3Gate) × List Bool) × (ℕ × ℕ) => litCheck p.1 p.2 := by
  have hw : PolyRaw fun p : ((ℕ × List S3Gate) × List Bool) × (ℕ × ℕ) => p.1.2 :=
    polyRaw_fst PolyRaw.snd
  have hn : PolyRaw fun p : ((ℕ × List S3Gate) × List Bool) × (ℕ × ℕ) => p.1.1.1 :=
    polyRaw_fst (polyRaw_fst PolyRaw.fst)
  have hC : PolyRaw fun p : ((ℕ × List S3Gate) × List Bool) × (ℕ × ℕ) => p.1.1.2 :=
    polyRaw_fst (polyRaw_fst PolyRaw.snd)
  have hrange := PolyRaw.comp (g := fun l : List Bool => List.range l.length) hw
    PolyRaw.rangeLength
  have hvs := PolyRaw.comp (g := fun p : ((ℕ × ℕ) × ℕ) × List S3Gate => values p.1 p.2)
    (PolyRaw.pair (PolyRaw.pair (PolyRaw.pair hn (polyRaw_snd PolyRaw.fst))
      (polyRaw_snd PolyRaw.snd)) hC) polyRaw_values
  have hlen := PolyRaw.comp hC PolyRaw.length
  refine polyRaw_any hrange (PolyRaw.boolOp and (polyRaw_all (polyRaw_fst hrange) ?_)
    (PolyRaw.boolOp (· == ·) (polyRaw_getD (polyRaw_fst hw) PolyRaw.snd)
      (polyRaw_fst (polyRaw_getD hvs (PolyRaw.natSub hlen (PolyRaw.const 1))))))
  exact PolyRaw.boolOp (· == ·) (polyRaw_testBit (polyRaw_fst PolyRaw.snd) PolyRaw.snd)
    (PolyRaw.boolOp and (polyRaw_lt PolyRaw.snd (polyRaw_fst (polyRaw_fst hn)))
      (polyRaw_getD (polyRaw_fst (polyRaw_fst hvs)) (PolyRaw.natAdd
        (polyRaw_fst (polyRaw_fst (PolyRaw.natSub hlen (PolyRaw.natAdd hn (PolyRaw.const 1)))))
        PolyRaw.snd)))

private theorem polyRaw_check : PolyRaw check := by
  have hn : PolyRaw fun p : (ℕ × List S3Gate) × List Bool => p.1.1 := polyRaw_fst PolyRaw.fst
  have hC : PolyRaw fun p : (ℕ × List S3Gate) × List Bool => p.1.2 := polyRaw_fst PolyRaw.snd
  refine PolyRaw.boolOp and (PolyRaw.boolOp and (polyRaw_lt hn (PolyRaw.comp hC PolyRaw.length))
    (polyRaw_all (PolyRaw.comp hC PolyRaw.zipIdx) (PolyRaw.comp
      (PolyRaw.pair (polyRaw_fst hn) PolyRaw.snd) polyRaw_gateCheck)))
    (polyRaw_all (polyRaw_snd PolyRaw.rangeLength) (polyRaw_any (PolyRaw.const (List.range 3)) ?_))
  exact PolyRaw.comp (PolyRaw.pair (polyRaw_fst PolyRaw.fst)
    (PolyRaw.pair (polyRaw_fst PolyRaw.snd) PolyRaw.snd)) polyRaw_litCheck

/-- The predicate that verifies a witness, on the word `delimit x ++ w` of an instance and a
witness. -/
private def verifier (z : List Bool) : Bool :=
  (bitDecode (α := (ℕ × List S3Gate) × List Bool)
    (delimit (firstFrame z) ++ bitEncode (afterFrame z))).elim false check

private theorem verifier_mem_P : verifier ∈ P := by
  have hcan := polyCanonical_prod
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat (polyCanonical_list polyCanonical_nat))))
    (polyCanonical_list polyCanonical_bool)
  have hdec := polyDecodable_prod
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))))
    (polyDecodable_list polyDecodable_bool)
  exact (polyPack polyFirstFrame (polyAfterFrame.comp PHCollapse.polyEncode)).comp
    (PolyRaw.decodeElim hcan hdec polyRaw_check false)

private theorem verifier_delimit (x w : List Bool) : verifier (delimit x ++ w) =
    (bitDecode (α := ℕ × List S3Gate) x).elim false fun a => check (a, w) := by
  rw [verifier, firstFrame_delimit, afterFrame_delimit]
  cases h : bitDecode (α := (ℕ × List S3Gate) × List Bool) (delimit x ++ bitEncode w) with
  | none =>
    have h' := decode_pair_isSome (α := ℕ × List S3Gate) (β := List Bool)
      (delimit x ++ bitEncode w)
    rw [h, undelimit_delimit, firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode] at h'
    cases hx : bitDecode (α := ℕ × List S3Gate) x with
    | none => rfl
    | some a => simp [hx] at h'
  | some p =>
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := p.1) (b := p.2) h
    rw [firstFrame_delimit] at h₁
    rw [afterFrame_delimit, bitDecode_bitEncode] at h₂
    rw [h₁, Option.some.inj h₂]
    rfl

/-! ### Membership -/

-- A literal depends only on the `n` lowest bits of the index of the clause.
private theorem succLiteral_mod (C : List S3Gate) (n i j : ℕ) :
    succLiteral C n (i % 2 ^ n) j = succLiteral C n i j := by
  have h : s3BitsOf (i % 2 ^ n) n = s3BitsOf i n := List.map_congr_left fun k hk => by
    have hk := List.mem_range.mp hk
    rw [← Nat.testBit_eq_decide_div_mod_eq, ← Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
  rw [succLiteral, succLiteral, h]

-- Succinct 3SAT is in `NEXP`.
public theorem succinctThreeSatDec_mem_NEXP : succinctThreeSatDec ∈ NEXP := by
  refine mem_NEXP_of_verifier verifier_mem_P fun x => ?_
  simp only [verifier_delimit, succinctThreeSatDec]
  cases hx : bitDecode (α := ℕ × List S3Gate) x with
  | none => simp
  | some a =>
    obtain ⟨n, C⟩ := a
    have hlen : n < C.length → 2 ^ n ≤ witnessLength x.length := fun h => by
      have := decoded_snd_list_length_le hx
      exact (Nat.pow_le_pow_right two_pos (by omega)).trans
        (two_pow_le_witnessLength (by omega))
    simp only [decide_eq_true_eq, Option.elim_some]
    constructor
    · rintro ⟨hC, σ, hσ⟩
      have hn := hlen (Nat.lt_of_succ_le hC.1)
      refine ⟨(List.range (witnessLength x.length)).map σ, by simp, (check_iff fun _ => ?_).mpr
        ⟨hC, fun i _ => ?_⟩⟩
      · simpa using hn
      · obtain ⟨j, hj, h⟩ := hσ (i % 2 ^ n) (Nat.mod_lt _ (Nat.two_pow_pos n))
        rw [succLiteral_mod] at h
        have hv := (succLiteral_lt C n i j).trans_le hn
        refine ⟨j, hj, ?_⟩
        simpa [List.getD_eq_getElem?_getD, hv] using h
    · rintro ⟨w, hw, h⟩
      have hw' : n < C.length → 2 ^ n ≤ w.length := fun h => hw ▸ hlen h
      obtain ⟨hC, h⟩ := (check_iff hw').mp h
      exact ⟨hC, _, fun i hi => h i (hi.trans_le (hw' (Nat.lt_of_succ_le hC.1)))⟩

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal
