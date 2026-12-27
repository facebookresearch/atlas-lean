/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.FinCases
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.ClampedUnary

/-!
# CUT COVER belongs to NP

This module defines CUT COVER and proves membership in NP. A feasible well-formed
instance has a cover using at most one cut per listed edge. A bounded exponent transducer
reduces verification to the existing sparse GRAPH COLORING verifier, preserving raw
framing checks and accepting successfully decoded noncanonical natural-number payloads.

Source:
R. Motwani and J. Naor, "On exact and approximate cut covers of graphs", Technical Note
STAN-CS-TN-94-11, Department of Computer Science, Stanford University (1994), Theorem 2.1;
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000),
MINIMUM CUT COVER (citing Motwani and Naor);
R. Loulou, "Minimal cut cover of a graph with an application to the testing of electronic
boards", Operations Research Letters 12 (1992), 301-305, doi:10.1016/0167-6377(92)90089-L
(introduces the problem).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CutCover

open GraphColoring (GraphColoringInstance Graph WellFormed)

/-- Some collection of at most `K` vertex subsets `V₀, ..., Vₘ₋₁` cuts every edge: for each edge
`uv`, some `Vⱼ` contains exactly one of `u` and `v`. -/
def CutCoverFeasible (i : GraphColoringInstance) : Prop :=
  ∃ m ≤ i.2.2, ∃ V : Fin m → Finset (Fin i.1), ∀ u v, (Graph i).Adj u v →
    ∃ j, (u ∈ V j ∧ v ∉ V j) ∨ (u ∉ V j ∧ v ∈ V j)

open Classical in
/-- CUT COVER as a decision problem over bitstrings. -/
noncomputable def cutCoverDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ CutCoverFeasible i)
  | none => false

private theorem feasible_iff_colorable (i : GraphColoringInstance) :
    CutCoverFeasible i ↔ (Graph i).Colorable (2 ^ i.2.2) := by
  classical
  constructor
  · rintro ⟨m, hm, V, hV⟩
    let c : (Graph i).Coloring (Fin m → Bool) := SimpleGraph.Coloring.mk
      (fun u j => decide (u ∈ V j)) (by
        intro u v huv he
        obtain ⟨j, hj⟩ := hV u v huv
        have he' := congrFun he j
        rcases hj with hj | hj <;> simp [hj.1, hj.2] at he')
    have hc := c.colorable
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
    exact hc.mono (Nat.pow_le_pow_right (by decide) hm)
  · rintro ⟨c⟩
    have hcard : Fintype.card (Fin i.2.2 → Bool) = 2 ^ i.2.2 := by simp
    let e : (Fin i.2.2 → Bool) ≃ Fin (2 ^ i.2.2) :=
      (Fintype.equivFin (Fin i.2.2 → Bool)).trans (finCongr hcard)
    let V : Fin i.2.2 → Finset (Fin i.1) :=
      fun j => Finset.univ.filter fun u => e.symm (c u) j = true
    refine ⟨i.2.2, le_rfl, V, fun u v huv => ?_⟩
    have hne : e.symm (c u) ≠ e.symm (c v) := fun h => c.valid huv (e.symm.injective h)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    refine ⟨j, ?_⟩
    cases hu : e.symm (c u) j <;> cases hv : e.symm (c v) j <;>
      simp_all [V]

private theorem feasible_sparse (i : GraphColoringInstance) (hw : WellFormed i)
    (h : CutCoverFeasible i) :
    ∃ m ≤ i.2.2, m ≤ i.2.1.length ∧
      ∃ V : Fin m → Finset (Fin i.1), ∀ u v, (Graph i).Adj u v →
        ∃ j, (u ∈ V j ∧ v ∉ V j) ∨ (u ∉ V j ∧ v ∈ V j) := by
  classical
  obtain ⟨m, hm, V, hV⟩ := h
  let edges := i.2.1.toFinset
  have sep (e : ↥edges) : ∃ j,
      (⟨e.val.1, (hw.2 e.val (List.mem_toFinset.mp e.property)).1⟩ ∈ V j ∧
        ⟨e.val.2, (hw.2 e.val (List.mem_toFinset.mp e.property)).2.1⟩ ∉ V j) ∨
      (⟨e.val.1, (hw.2 e.val (List.mem_toFinset.mp e.property)).1⟩ ∉ V j ∧
        ⟨e.val.2, (hw.2 e.val (List.mem_toFinset.mp e.property)).2.1⟩ ∈ V j) := by
    apply hV
    change _ ≠ _ ∧ (_ ∈ i.2.1 ∨ _ ∈ i.2.1)
    exact ⟨fun h => (hw.2 e.val (List.mem_toFinset.mp e.property)).2.2.1
      (congrArg Fin.val h), Or.inl (List.mem_toFinset.mp e.property)⟩
  let choose : ↥edges → Fin m := fun e => Classical.choose (sep e)
  let used : Finset (Fin m) := Finset.univ.image choose
  have hused : used.card ≤ edges.card := by
    exact (Finset.card_image_le).trans (by simp)
  let V' : Fin used.card → Finset (Fin i.1) :=
    fun j => V ((used.equivFin.symm j).val)
  refine ⟨used.card, (Finset.card_le_univ used).trans (by simpa using hm),
    hused.trans (List.toFinset_card_le i.2.1), V', fun u v huv => ?_⟩
  change u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) at huv
  rcases huv.2 with he | he
  · let e : ↥edges := ⟨(u.val, v.val), List.mem_toFinset.mpr he⟩
    have hc := Classical.choose_spec (sep e)
    have hj : choose e ∈ used := Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩
    refine ⟨used.equivFin ⟨choose e, hj⟩, ?_⟩
    simpa [V', choose, e] using hc
  · let e : ↥edges := ⟨(v.val, u.val), List.mem_toFinset.mpr he⟩
    have hc := Classical.choose_spec (sep e)
    have hj : choose e ∈ used := Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩
    refine ⟨used.equivFin ⟨choose e, hj⟩, ?_⟩
    have hc' : (v ∈ V' (used.equivFin ⟨choose e, hj⟩) ∧
        u ∉ V' (used.equivFin ⟨choose e, hj⟩)) ∨
        (v ∉ V' (used.equivFin ⟨choose e, hj⟩) ∧
          u ∈ V' (used.equivFin ⟨choose e, hj⟩)) := by
      simpa [V', choose, e] using hc
    rcases hc' with hc' | hc'
    · exact Or.inr ⟨hc'.2, hc'.1⟩
    · exact Or.inl ⟨hc'.2, hc'.1⟩

private theorem feasible_clamp (i : GraphColoringInstance) (hw : WellFormed i)
    (t : ℕ) (ht : i.2.1.length ≤ t) :
    CutCoverFeasible i ↔ CutCoverFeasible (i.1, i.2.1, min i.2.2 t) := by
  constructor
  · intro h
    obtain ⟨m, hm, he, V, hV⟩ := feasible_sparse i hw h
    exact ⟨m, le_min hm (he.trans ht), V, hV⟩
  · rintro ⟨m, hm, V, hV⟩
    exact ⟨m, hm.trans (min_le_left _ _), V, hV⟩

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory Cslib.Complexity

private def reduce (x : List Bool) : List Bool :=
  (delimit (field true false x) ++ delimit (field true false (field false true x))) ++
    PolynomialEncoding.clampedUnary (delimit (field false true (field false true x)) ++ x)

private def valid (x : List Bool) : Bool :=
  (undelimit x).isSome && (undelimit (field false true x)).isSome

private theorem polyReduce : IsPolyTime reduce := by
  have hid : IsPolyTime (fun x : List Bool => x) :=
    isPolyTime_dup.comp isPolyTime_fst
  exact polyAppend
    (polyAppend ((polyField true false).comp polyDelimit)
      (((polyField false true).comp (polyField true false)).comp polyDelimit))
    ((polyAppend (((polyField false true).comp (polyField false true)).comp polyDelimit)
      hid).comp PolynomialEncoding.isPolyTime_clampedUnary)

private theorem polyValid : IsPolyTime valid :=
  IsPolyTime.combine Bool.and polyUndelimitIsSome
    ((polyField false true).comp polyUndelimitIsSome)

private theorem encode_power (n : ℕ) :
    Computability.encodeNat (2 ^ n) = List.replicate n false ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (by positivity)]
    simp [ih, List.replicate_succ]

private theorem decode_pair {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] (x : List Bool) :
    bitDecode (α := α × β) x = (match undelimit x with
      | none => none
      | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
        | some a, some b => some (a, b)
        | _, _ => none) := rfl

private theorem decode_fields (p q r : List Bool) :
    bitDecode (α := GraphColoringInstance) (delimit p ++ delimit q ++ r) =
      (bitDecode (α := List (ℕ × ℕ)) q).map
        (fun es => (Computability.decodeNat p, es, Computability.decodeNat r)) := by
  rw [decode_pair, List.append_assoc, undelimit_delimit]
  dsimp only
  rw [decode_pair, undelimit_delimit]
  dsimp only
  have hp : bitDecode (α := ℕ) p = some (Computability.decodeNat p) := rfl
  have hr : bitDecode (α := ℕ) r = some (Computability.decodeNat r) := rfl
  rw [hp, hr]
  cases bitDecode (α := List (ℕ × ℕ)) q <;> rfl

private theorem reduce_fields (p q r : List Bool) :
    reduce (delimit p ++ delimit q ++ r) =
      delimit p ++ delimit q ++
        Computability.encodeNat (2 ^ min (Computability.decodeNat r)
          (delimit p ++ delimit q ++ r).length) := by
  simp [reduce, field_delimit, List.append_assoc, PolynomialEncoding.clampedUnary,
    undelimit_delimit, encode_power]

private theorem reduction_correct (x : List Bool) :
    cutCoverDec x = true ↔ valid x = true ∧ GraphColoring.graphColoringDec (reduce x) = true := by
  classical
  cases hp : undelimit x with
  | none =>
    have hd : bitDecode (α := GraphColoringInstance) x = none := by
      rw [decode_pair, hp]
    simp [cutCoverDec, hd, valid, hp]
  | some pr =>
    obtain ⟨p, s⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff x p s).mp hp
    subst x
    cases hq : undelimit s with
    | none =>
      have hd : bitDecode (α := GraphColoringInstance) (delimit p ++ s) = none := by
        rw [decode_pair, undelimit_delimit]
        dsimp only
        rw [decode_pair, hq]
        dsimp only
        cases bitDecode (α := ℕ) p <;> rfl
      simp [cutCoverDec, hd, valid, field_delimit, undelimit_delimit, hq]
    | some qr =>
      obtain ⟨q, r⟩ := qr
      have hs := (Cslib.CookLevin.undelimit_eq_some_iff s q r).mp hq
      subst s
      rw [← List.append_assoc]
      cases hd : bitDecode (α := List (ℕ × ℕ)) q with
      | none =>
        simp only [cutCoverDec, GraphColoring.graphColoringDec, reduce_fields, decode_fields,
          hd, Option.map_none, Bool.false_eq_true, and_false]
      | some es =>
        let i : GraphColoringInstance :=
          (Computability.decodeNat p, es, Computability.decodeNat r)
        have hi :
            bitDecode (α := GraphColoringInstance) (delimit p ++ delimit q ++ r) = some i := by
          rw [decode_fields, hd]
          rfl
        have ht : es.length ≤ (delimit p ++ delimit q ++ r).length :=
          Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hi
        simp only [cutCoverDec, GraphColoring.graphColoringDec, reduce_fields, decode_fields,
          hd, Option.map_some, Computability.decode_encodeNat, decide_eq_true_eq]
        have hv : valid (delimit p ++ delimit q ++ r) = true := by
          simp [valid, field_delimit, undelimit_delimit, List.append_assoc]
        rw [hv]
        simp only [true_and]
        change (WellFormed i ∧ CutCoverFeasible i) ↔
          WellFormed i ∧ (Graph i).Colorable
            (2 ^ min i.2.2 (delimit p ++ delimit q ++ r).length)
        constructor
        · rintro ⟨hw, hf⟩
          refine ⟨hw, ?_⟩
          exact (feasible_iff_colorable _).mp ((feasible_clamp i hw _ ht).mp hf)
        · rintro ⟨hw, hc⟩
          exact ⟨hw, (feasible_clamp i hw _ ht).mpr ((feasible_iff_colorable _).mpr hc)⟩

private def verify (q : List Bool × List Bool) : Bool :=
  valid q.1 && GraphColoring.Verification.gcCheck (reduce q.1) q.2

private theorem polyVerify : IsPolyTime verify :=
  polyCombinePair (isPolyTime_fst.comp polyValid)
    (polyReduce.map_fst.comp GraphColoring.Verification.isPolyTime_gcCheck)

/-- **CUT COVER belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem cutCover_mem_NP :
    cutCoverDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨q, hq⟩ := polyReduce.length_bound
  refine ⟨Polynomial.C 15 * (q + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨hv, hc⟩ := (reduction_correct x).mp hx
    obtain ⟨w, hw, ha⟩ := (GraphColoring.Verification.graphColoringDec_iff (reduce x)).mp hc
    refine ⟨w, ?_, ?_⟩
    · rw [GraphColoring.Verification.eval_witnessBound] at hw
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one]
      nlinarith [hq x]
    · simpa [verify, hv] using ha
  · rintro ⟨w, -, ha⟩
    have ha' : valid x = true ∧ GraphColoring.Verification.gcCheck (reduce x) w = true := by
      simpa only [verify, Bool.and_eq_true] using ha
    apply (reduction_correct x).mpr
    refine ⟨ha'.1, ?_⟩
    cases hd : bitDecode (α := GraphColoringInstance) (reduce x) with
    | none => simp [GraphColoring.Verification.gcCheck, hd] at ha'
    | some i =>
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => simp [GraphColoring.Verification.gcCheck, hw] at ha'
      | some cs =>
        obtain ⟨n, es, k⟩ := i
        have hok : GraphColoring.Verification.ok n k es cs = true := by
          simpa [GraphColoring.Verification.gcCheck, hd, hw] using ha'.2
        have hs := GraphColoring.Verification.sound hok
        simpa [GraphColoring.graphColoringDec, hd] using hs

end MetaMathlibExt.Complexity.NPComplete.CutCover
