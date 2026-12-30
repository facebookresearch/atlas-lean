/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumSatisfyingLinearSubsystemDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MAXIMUM SATISFYING LINEAR SUBSYSTEM belongs to NP

Given an instance `(n, eqs, K)` with `0 < K`, any yes-instance has at least `K` equations
satisfied by some `x : Fin n → ℚ`. Splitting each variable into its positive and negative parts
turns the satisfied subsystem into a standard-form integer equality system with a nonnegative
solution, so `MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_abs_le` gives a
nonnegative rational solution with polynomially bounded numerators and denominators. Taking the
product `D` of those `2 n` denominators produces a positive common denominator and an integer
vector `y = D x` whose entries and partial dot products all have polynomial bit length in the
input size.

A certificate `(D, y, (finalCount, rows))` supplies `D`, the scaled vector `y`, the claimed count
`finalCount ≥ K`, and one record per equation carrying a selection flag, the running count before
and after the equation, the final dot product, and the sequence of partial sums for selected
equations. The verifier checks the decoded instance and certificate directly on raw bit strings
using `Cslib.Complexity.PolynomialEncoding.FrameLoop` and
`Cslib.Complexity.PolynomialEncoding.BinaryArithmetic`, comparing signed integers by cross-addition
so no subtraction is needed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumSatisfyingLinearSubsystem

open MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
  (MinimumWeightSolutionToLinearEquationsInstance intOf)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MinimumEquivalentDigraph (list_frames length_encode_list_le size_decodeNat_le)
open scoped Matrix

private abbrev Instance := MinimumWeightSolutionToLinearEquationsInstance
private abbrev ZPair := ℕ × ℕ
private abbrev EqRow := List ZPair × ZPair
private abbrev Step := ZPair × (ZPair × ZPair)
private abbrev RowCert := Bool × (ℕ × ℕ) × (ZPair × List Step)
private abbrev Cert := ℕ × List ZPair × (ℕ × List RowCert)
private abbrev Bits := List Bool

/-! ### Decoded check and soundness -/

private def initStep : Step := ((0, 0), ((0, 0), (0, 0)))

private def endStep (f : ZPair) : Step := ((0, 0), (f, (0, 0)))

private def initRow : RowCert := (false, (0, 0), ((0, 0), []))

private def endRow (fc : ℕ) : RowCert := (false, (fc, 0), ((0, 0), []))

private def stepChainOk (f : ZPair) (steps : List Step) : Bool :=
  ((initStep :: steps).zip (steps ++ [endStep f])).all
    fun p => decide (intOf p.1.2.2 = intOf p.2.2.1)

private def rowCheck (D : ℕ) (y : List ZPair) (e : EqRow) (r : RowCert) : Bool :=
  (if r.1 then decide (r.2.1.1 + 1 = r.2.1.2) else decide (r.2.1.1 = r.2.1.2)) &&
  (if r.1 then
    decide (y.length = r.2.2.2.length) &&
    ((y.zip r.2.2.2).all fun p => decide (intOf p.1 = intOf p.2.1)) &&
    decide (e.1.length = r.2.2.2.length) &&
    ((e.1.zip r.2.2.2).all fun p =>
      decide (intOf p.2.2.2 = intOf p.2.2.1 + intOf p.1 * intOf p.2.1)) &&
    stepChainOk r.2.2.1 r.2.2.2 &&
    decide (intOf r.2.2.1 = intOf e.2 * (D : ℤ))
  else true)

private def rowChainOk (fc : ℕ) (rows : List RowCert) : Bool :=
  ((initRow :: rows).zip (rows ++ [endRow fc])).all
    fun p => decide (p.1.2.1.2 = p.2.2.1.1)

private def checkCert (i : Instance) (c : Cert) : Bool :=
  decide (0 < i.2.2) &&
  decide (0 < c.1) &&
  decide (i.2.2 ≤ c.2.2.1) &&
  decide (c.2.1.length = i.1) &&
  i.2.1.all (fun e => decide (e.1.length = i.1)) &&
  rowChainOk c.2.2.1 c.2.2.2 &&
  decide (i.2.1.length = c.2.2.2.length) &&
  ((i.2.1.zip c.2.2.2).all fun p => rowCheck c.1 c.2.1 p.1 p.2)

private theorem stepChain_sum (f : ZPair) :
    ∀ (steps : List Step) (u : Step) (a y : List ZPair),
      y.length = steps.length →
      ((y.zip steps).all fun p => decide (intOf p.1 = intOf p.2.1)) = true →
      a.length = steps.length →
      ((a.zip steps).all fun p =>
        decide (intOf p.2.2.2 = intOf p.2.2.1 + intOf p.1 * intOf p.2.1)) = true →
      (((u :: steps).zip (steps ++ [endStep f])).all
        fun p => decide (intOf p.1.2.2 = intOf p.2.2.1)) = true →
      intOf f = intOf u.2.2 +
        ∑ j : Fin steps.length, intOf (a.getD j (0, 0)) * intOf (y.getD j (0, 0))
  | [], u, a, y, hy, _, ha, _, hc => by
    simp only [List.length_nil] at hy ha
    simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.all_cons,
      List.all_nil, Bool.and_true, decide_eq_true_eq, endStep] at hc
    simp [hc]
  | s :: steps, u, a, y, hy, hyEq, ha, haEq, hc => by
    cases a with
    | nil => simp at ha
    | cons a₀ a' =>
      cases y with
      | nil => simp at hy
      | cons y₀ y' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hy ha
        simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
          decide_eq_true_eq] at hyEq haEq hc
        have ih := stepChain_sum f steps s a' y' hy hyEq.2 ha haEq.2 hc.2
        rw [List.length_cons, Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        have hmul : intOf a₀ * intOf s.1 = intOf a₀ * intOf y₀ := by rw [hyEq.1]
        linarith [haEq.1, hc.1, ih, hmul]

private theorem rowChain_count (fc : ℕ) :
    ∀ (rows : List RowCert) (u : RowCert),
      (∀ r ∈ rows,
        (if r.1 then decide (r.2.1.1 + 1 = r.2.1.2) else decide (r.2.1.1 = r.2.1.2)) = true) →
      (((u :: rows).zip (rows ++ [endRow fc])).all
        fun p => decide (p.1.2.1.2 = p.2.2.1.1)) = true →
      fc = u.2.1.2 + rows.countP fun r => r.1
  | [], u, _, hc => by
    simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.all_cons,
      List.all_nil, Bool.and_true, decide_eq_true_eq, endRow] at hc
    simp [hc]
  | r :: rows, u, hr, hc => by
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq] at hc
    have hr₀ := hr r List.mem_cons_self
    have ih := rowChain_count fc rows r (fun q hq => hr q (List.mem_cons_of_mem _ hq)) hc.2
    rw [List.countP_cons]
    cases hflag : r.1 with
    | false =>
      simp only [hflag, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hr₀ ⊢
      omega
    | true =>
      simp only [hflag, ↓reduceIte, decide_eq_true_eq] at hr₀ ⊢
      omega

private theorem countP_rows_le (P : EqRow → Bool) :
    ∀ (eqs : List EqRow) (rows : List RowCert),
      eqs.length = rows.length →
      (∀ p ∈ eqs.zip rows, p.2.1 = true → P p.1 = true) →
      rows.countP (fun r => r.1) ≤ eqs.countP P
  | [], [], _, _ => le_rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | e :: eqs, r :: rows, hlen, himp => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ih := countP_rows_le P eqs rows hlen
      (fun p hp => himp p (List.mem_cons_of_mem _ hp))
    rw [List.countP_cons, List.countP_cons]
    cases hr : r.1 with
    | false => simp; omega
    | true =>
      have hPe : P e = true := himp (e, r) List.mem_cons_self hr
      simp [hPe]
      omega

private theorem sound {i : Instance} {c : Cert} (h : checkCert i c = true) :
    WellFormed i ∧ MaximumSatisfyingLinearSubsystemFeasible i := by
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hK, hD⟩, hKfc⟩, hyLen⟩, hrowsLen⟩, hrowChain⟩, heqLen⟩, hrowsCheck⟩ := h
  refine ⟨⟨fun e he => hrowsLen e he, hK⟩, ?_⟩
  let x : Fin i.1 → ℚ := fun j => (intOf (c.2.1.getD j (0, 0)) : ℚ) / (c.1 : ℚ)
  refine ⟨x, ?_⟩
  have hD0 : (c.1 : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hstepCnt : ∀ r ∈ c.2.2.2,
      (if r.1 then decide (r.2.1.1 + 1 = r.2.1.2) else decide (r.2.1.1 = r.2.1.2)) = true := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    have hk' : k < i.2.1.length := heqLen.symm ▸ hk
    have hmem : (i.2.1[k], c.2.2.2[k]) ∈ i.2.1.zip c.2.2.2 := by
      rw [List.mem_iff_getElem]
      exact ⟨k, by simp [heqLen, hk], by simp⟩
    have hrc := hrowsCheck _ hmem
    simp only [rowCheck, Bool.and_eq_true] at hrc
    exact hrc.1
  have hfc : c.2.2.1 = c.2.2.2.countP fun r => r.1 := by
    have := rowChain_count c.2.2.1 c.2.2.2 initRow hstepCnt hrowChain
    simpa [initRow] using this
  have hle : c.2.2.2.countP (fun r => r.1) ≤ i.2.1.countP fun e =>
      decide (∑ j : Fin i.1, (intOf (e.1.getD j (0, 0)) : ℚ) * x j = intOf e.2) := by
    refine countP_rows_le _ i.2.1 c.2.2.2 heqLen ?_
    rintro ⟨e, r⟩ hmem hr
    have hrc := hrowsCheck (e, r) hmem
    rw [rowCheck, hr] at hrc
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrc
    obtain ⟨_, ⟨⟨⟨⟨⟨hyStep, hyEq⟩, haStep⟩, haEq⟩, hsc⟩, hfinal⟩⟩ := hrc
    have hsum := stepChain_sum r.2.2.1 r.2.2.2 initStep e.1 c.2.1 hyStep hyEq haStep haEq hsc
    have hinit0 : intOf initStep.2.2 = 0 := rfl
    rw [hinit0, zero_add] at hsum
    have hlen : r.2.2.2.length = i.1 := hyStep.symm.trans hyLen
    have hsum' : ∑ j : Fin i.1, intOf (e.1.getD j (0, 0)) * intOf (c.2.1.getD j (0, 0)) =
        intOf e.2 * (c.1 : ℤ) := by
      have hcast :
          ∑ j : Fin r.2.2.2.length, intOf (e.1.getD j (0, 0)) * intOf (c.2.1.getD j (0, 0)) =
          ∑ j : Fin i.1, intOf (e.1.getD j (0, 0)) * intOf (c.2.1.getD j (0, 0)) :=
        Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl
      rw [← hcast, ← hsum, hfinal]
    rw [decide_eq_true_eq]
    have hq : ∑ j : Fin i.1, (intOf (e.1.getD j (0, 0)) : ℚ) *
        (intOf (c.2.1.getD j (0, 0)) : ℚ) = (intOf e.2 : ℚ) * (c.1 : ℚ) := by
      exact_mod_cast hsum'
    have hdiv : ∑ j : Fin i.1, (intOf (e.1.getD j (0, 0)) : ℚ) * x j =
        (∑ j : Fin i.1, (intOf (e.1.getD j (0, 0)) : ℚ) *
          (intOf (c.2.1.getD j (0, 0)) : ℚ)) / (c.1 : ℚ) := by
      simp only [x, ← mul_div_assoc, ← Finset.sum_div]
    rw [hdiv, hq, mul_div_cancel_right₀ _ hD0]
  omega

/-! ### Completeness and polynomial certificate size -/

private def ofInt (z : ℤ) : ZPair :=
  if 0 ≤ z then (z.natAbs, 0) else (0, z.natAbs)

private theorem intOf_ofInt (z : ℤ) : intOf (ofInt z) = z := by
  unfold ofInt intOf
  split_ifs with h
  · simp [Int.natAbs_of_nonneg h]
  · have hn : z ≤ 0 := le_of_not_ge h
    have ha : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hn
    simp [ha]

private def sumZip : List ZPair → List ZPair → ℤ
  | a :: as, b :: bs => intOf a * intOf b + sumZip as bs
  | _, _ => 0

private theorem sumZip_eq_finSum : ∀ (a y : List ZPair), a.length = y.length →
    sumZip a y = ∑ j : Fin a.length, intOf (a.getD j (0, 0)) * intOf (y.getD j (0, 0))
  | [], [], _ => by simp [sumZip]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a₀ :: a', y₀ :: y', h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [sumZip, List.length_cons, Fin.sum_univ_succ, sumZip_eq_finSum a' y' h]
    simp

private def buildSteps : List ZPair → List ZPair → ℤ → List Step
  | a :: as, b :: bs, acc =>
    let acc' := acc + intOf a * intOf b
    (b, (ofInt acc, ofInt acc')) :: buildSteps as bs acc'
  | _, _, _ => []

private theorem buildSteps_length : ∀ (a y : List ZPair) (acc : ℤ),
    a.length = y.length → (buildSteps a y acc).length = a.length
  | [], [], _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | _ :: a', _ :: y', acc, h => by
    simp only [buildSteps, List.length_cons, Nat.add_right_cancel_iff] at h ⊢
    exact buildSteps_length a' y' _ h

private theorem buildSteps_yEq : ∀ (a y : List ZPair) (acc : ℤ),
    a.length = y.length →
    ((y.zip (buildSteps a y acc)).all fun p => decide (intOf p.1 = intOf p.2.1)) = true
  | [], [], _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | a₀ :: a', y₀ :: y', acc, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [buildSteps, buildSteps_yEq a' y' _ h]

private theorem buildSteps_aEq : ∀ (a y : List ZPair) (acc : ℤ),
    a.length = y.length →
    ((a.zip (buildSteps a y acc)).all fun p =>
      decide (intOf p.2.2.2 = intOf p.2.2.1 + intOf p.1 * intOf p.2.1)) = true
  | [], [], _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | a₀ :: a', y₀ :: y', acc, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [buildSteps, intOf_ofInt, buildSteps_aEq a' y' _ h]

private theorem buildSteps_chain : ∀ (a y : List ZPair) (acc : ℤ) (u : Step),
    a.length = y.length → intOf u.2.2 = acc →
    (((u :: buildSteps a y acc).zip
      (buildSteps a y acc ++ [endStep (ofInt (acc + sumZip a y))])).all
      fun p => decide (intOf p.1.2.2 = intOf p.2.2.1)) = true
  | [], [], acc, u, _, hu => by
    simp [buildSteps, sumZip, endStep, intOf_ofInt, hu]
  | _ :: _, [], _, _, h, _ => by simp at h
  | [], _ :: _, _, _, h, _ => by simp at h
  | a₀ :: a', y₀ :: y', acc, u, h, hu => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have hacc : acc + sumZip (a₀ :: a') (y₀ :: y') =
        (acc + intOf a₀ * intOf y₀) + sumZip a' y' := by
      simp [sumZip]; ring
    simp only [buildSteps, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by rw [hu, intOf_ofInt], ?_⟩
    rw [hacc]
    exact buildSteps_chain a' y' (acc + intOf a₀ * intOf y₀)
      (y₀, (ofInt acc, ofInt (acc + intOf a₀ * intOf y₀))) h (intOf_ofInt _)

private theorem buildSteps_bound (M N : ℕ) :
    ∀ (a y : List ZPair) (acc : ℤ),
      a.length = y.length →
      (∀ p ∈ a, |intOf p| ≤ (M : ℤ)) →
      (∀ p ∈ y, p.1 ≤ N ∧ p.2 ≤ N) →
      ∀ s ∈ buildSteps a y acc,
        s.1.1 ≤ N ∧ s.1.2 ≤ N ∧
        s.2.1.1 ≤ acc.natAbs + a.length * (M * N) ∧
        s.2.1.2 ≤ acc.natAbs + a.length * (M * N) ∧
        s.2.2.1 ≤ acc.natAbs + a.length * (M * N) ∧
        s.2.2.2 ≤ acc.natAbs + a.length * (M * N)
  | [], [], _, _, _, _, _, hs => by simp [buildSteps] at hs
  | _ :: _, [], _, h, _, _, _, _ => by simp at h
  | [], _ :: _, _, h, _, _, _, _ => by simp at h
  | a₀ :: a', y₀ :: y', acc, h, ha, hy, s, hs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ha₀ : |intOf a₀| ≤ (M : ℤ) := ha a₀ List.mem_cons_self
    have hy₀ := hy y₀ List.mem_cons_self
    have hy₀abs : |intOf y₀| ≤ (N : ℤ) := by
      rw [abs_le]; unfold intOf; omega
    have hprod : |intOf a₀ * intOf y₀| ≤ ((M * N : ℕ) : ℤ) := by
      rw [abs_mul, Nat.cast_mul]
      exact mul_le_mul ha₀ hy₀abs (abs_nonneg _) (Nat.cast_nonneg _)
    have hacc' : (acc + intOf a₀ * intOf y₀).natAbs ≤ acc.natAbs + M * N := by
      have h1 : |acc + intOf a₀ * intOf y₀| ≤ |acc| + |intOf a₀ * intOf y₀| := abs_add_le _ _
      have h2 : |acc| = (acc.natAbs : ℤ) := Int.abs_eq_natAbs acc
      have h3 : |acc + intOf a₀ * intOf y₀| = ((acc + intOf a₀ * intOf y₀).natAbs : ℤ) :=
        Int.abs_eq_natAbs _
      omega
    simp only [buildSteps, List.mem_cons] at hs
    rcases hs with rfl | hmem
    · have hof (z : ℤ) : (ofInt z).1 ≤ z.natAbs ∧ (ofInt z).2 ≤ z.natAbs := by
        unfold ofInt; split_ifs <;> simp
      refine ⟨hy₀.1, hy₀.2, ?_, ?_, ?_, ?_⟩
      · exact (hof acc).1.trans (by simp only [List.length_cons]; omega)
      · exact (hof acc).2.trans (by simp only [List.length_cons]; omega)
      · exact (hof _).1.trans (by simp only [List.length_cons, Nat.succ_mul]; omega)
      · exact (hof _).2.trans (by simp only [List.length_cons, Nat.succ_mul]; omega)
    · have ih := buildSteps_bound M N a' y' (acc + intOf a₀ * intOf y₀) h
        (fun p hp => ha p (List.mem_cons_of_mem _ hp))
        (fun p hp => hy p (List.mem_cons_of_mem _ hp)) s hmem
      simp only [List.length_cons, Nat.succ_mul]
      omega

private def buildRows (flag : EqRow → Bool) (y : List ZPair) : List EqRow → ℕ → List RowCert
  | [], _ => []
  | e :: es, k =>
    if flag e then
      (true, (k, k + 1), (ofInt (sumZip e.1 y), buildSteps e.1 y 0)) ::
        buildRows flag y es (k + 1)
    else
      (false, (k, k), ((0, 0), [])) :: buildRows flag y es k

private theorem buildRows_length (flag : EqRow → Bool) (y : List ZPair) :
    ∀ (es : List EqRow) (k : ℕ), (buildRows flag y es k).length = es.length
  | [], _ => rfl
  | e :: es, k => by
    unfold buildRows
    split_ifs <;> simp [buildRows_length flag y es]

private theorem buildRows_chain (flag : EqRow → Bool) (y : List ZPair) :
    ∀ (es : List EqRow) (k : ℕ) (u : RowCert), u.2.1.2 = k →
      (((u :: buildRows flag y es k).zip
        (buildRows flag y es k ++ [endRow (k + es.countP flag)])).all
        fun p => decide (p.1.2.1.2 = p.2.2.1.1)) = true
  | [], k, u, hu => by simp [buildRows, endRow, hu]
  | e :: es, k, u, hu => by
    unfold buildRows
    rw [List.countP_cons]
    cases hf : flag e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true, decide_eq_true_eq, Nat.add_zero]
      exact ⟨hu, buildRows_chain flag y es k _ rfl⟩
    | true =>
      simp only [↓reduceIte, List.cons_append, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hu, ?_⟩
      have he : k + (es.countP flag + 1) = (k + 1) + es.countP flag := by omega
      rw [he]
      exact buildRows_chain flag y es (k + 1) _ rfl

private theorem buildRows_check (D : ℕ) (flag : EqRow → Bool) (y : List ZPair) :
    ∀ (es : List EqRow) (k : ℕ),
      (∀ e ∈ es, e.1.length = y.length) →
      (∀ e ∈ es, flag e = true → sumZip e.1 y = intOf e.2 * (D : ℤ)) →
      ((es.zip (buildRows flag y es k)).all fun p => rowCheck D y p.1 p.2) = true
  | [], _, _, _ => rfl
  | e :: es, k, hlen, hsat => by
    unfold buildRows
    have heLen : e.1.length = y.length := hlen e List.mem_cons_self
    have ih := fun k' => buildRows_check D flag y es k'
      (fun e' he' => hlen e' (List.mem_cons_of_mem _ he'))
      (fun e' he' => hsat e' (List.mem_cons_of_mem _ he'))
    cases hf : flag e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true]
      exact ⟨by simp [rowCheck], ih k⟩
    | true =>
      simp only [↓reduceIte, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
      refine ⟨?_, ih (k + 1)⟩
      simp only [rowCheck, ↓reduceIte, decide_true, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact (buildSteps_length e.1 y 0 heLen).trans heLen |>.symm
      · exact buildSteps_yEq e.1 y 0 heLen
      · exact (buildSteps_length e.1 y 0 heLen).symm
      · exact buildSteps_aEq e.1 y 0 heLen
      · have hch := buildSteps_chain e.1 y 0 initStep heLen (by simp [initStep, intOf])
        simpa [stepChainOk] using hch
      · rw [intOf_ofInt]
        exact hsat e List.mem_cons_self hf

private theorem nat_lt_two_pow_decode {s : Bits} {m : ℕ} (h : bitDecode s = some m) :
    m < 2 ^ (s.length + 1) := by
  have hm : decodeNat s = m := Option.some.inj h
  exact (Nat.lt_size_self m).trans_le (Nat.pow_le_pow_right (by decide) (hm ▸ size_decodeNat_le s))

private theorem zpair_abs_le_decode {s : Bits} {p : ZPair} (h : bitDecode s = some p) :
    |intOf p| ≤ (2 : ℤ) ^ (s.length + 1) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  have hfr := length_frames s
  have hp₁ := (nat_lt_two_pow_decode h₁).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : (firstFrame s).length + 1 ≤ s.length + 1))
  have hp₂ := (nat_lt_two_pow_decode h₂).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : (afterFrame s).length + 1 ≤ s.length + 1))
  rw [abs_le]
  unfold intOf
  have : ((p.1 : ℤ)) < (2 : ℤ) ^ (s.length + 1) := by exact_mod_cast hp₁
  have : ((p.2 : ℤ)) < (2 : ℤ) ^ (s.length + 1) := by exact_mod_cast hp₂
  omega

private theorem mem_list_decode_subframe {α : Type} [BitstringEncoding α] {s : Bits} {as : List α}
    (h : bitDecode (α := List α) s = some as) {a : α} (ha : a ∈ as) :
    ∃ t : Bits, t.length ≤ s.length ∧ bitDecode t = some a := by
  obtain ⟨bs, rfl, hf⟩ := list_frames h
  have hmem : ∃ t ∈ bs, bitDecode t = some a := by
    clear h
    induction hf with
    | nil => cases ha
    | cons hba _ ih =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨_, List.mem_cons_self, hba⟩
      · obtain ⟨t, ht, hta⟩ := ih ha'
        exact ⟨t, List.mem_cons_of_mem _ ht, hta⟩
  obtain ⟨t, ht, hta⟩ := hmem
  refine ⟨t, ?_, hta⟩
  have hdl : (delimit t).length ≤ (bs.map delimit).flatten.length :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := List.length)
      (List.mem_map_of_mem (f := delimit) ht)) |>.trans (by simp [List.length_flatten])
  rw [length_delimit] at hdl
  omega

private theorem zpair_encode_len_le (p : ZPair) {W : ℕ} (h₁ : p.1.size ≤ W) (h₂ : p.2.size ≤ W) :
    (bitEncode p).length ≤ 3 * W + 1 := by
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

private theorem step_encode_len (s : Step) :
    (bitEncode s).length =
      2 * (bitEncode s.1).length + 2 * (bitEncode s.2.1).length + (bitEncode s.2.2).length + 2 := by
  change (delimit (bitEncode s.1) ++ (delimit (bitEncode s.2.1) ++ bitEncode s.2.2)).length = _
  simp only [List.length_append, length_delimit]
  omega

private theorem rowCert_encode_len (r : RowCert) :
    (bitEncode r).length =
      2 * (bitEncode r.2.1).length + 2 * (bitEncode r.2.2.1).length +
        (bitEncode r.2.2.2).length + 5 := by
  change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
    (delimit (bitEncode r.2.2.1) ++ bitEncode r.2.2.2))).length = _
  have hb : (bitEncode r.1).length = 1 := rfl
  simp only [List.length_append, length_delimit, hb]
  omega

private theorem cert_encode_len (c : Cert) :
    (bitEncode c).length =
      2 * c.1.size + 2 * (bitEncode c.2.1).length + 2 * c.2.2.1.size +
        (bitEncode c.2.2.2).length + 3 := by
  change (delimit (bitEncode c.1) ++ (delimit (bitEncode c.2.1) ++
    (delimit (bitEncode c.2.2.1) ++ bitEncode c.2.2.2))).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem cert_poly_bound (L W : ℕ) (hW : W ≤ 20 * (L + 1) ^ 3) :
    2 * W + 2 * (L * (6 * W + 3)) + 2 * W +
      L * (2 * ((L + 1) * (30 * W + 15)) + 1) + 3 ≤ 2000 * (L + 1) ^ 5 := by
  have hL1 : 1 ≤ L + 1 := by omega
  have hL2 : 1 ≤ (L + 1) ^ 2 := by nlinarith
  have hL3 : 1 ≤ (L + 1) ^ 3 := by nlinarith
  have hL4 : 1 ≤ (L + 1) ^ 4 := by nlinarith
  have hW1 : 30 * W + 15 ≤ 615 * (L + 1) ^ 3 := by nlinarith
  have hR1 : 2 * ((L + 1) * (30 * W + 15)) + 1 ≤ 1231 * (L + 1) ^ 4 := by nlinarith
  have hR2 : L * (2 * ((L + 1) * (30 * W + 15)) + 1) ≤ 1231 * (L + 1) ^ 5 := by nlinarith
  have hY2 : L * (6 * W + 3) ≤ 123 * (L + 1) ^ 4 := by nlinarith
  nlinarith

private theorem complete {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : MaximumSatisfyingLinearSubsystemFeasible i) :
    ∃ c : Cert, checkCert i c = true ∧ (bitEncode c).length ≤ 2000 * (x.length + 1) ^ 5 := by
  classical
  rcases i with ⟨n, eqs, K⟩
  obtain ⟨hrowLen, hKpos⟩ := hw
  obtain ⟨xsol, hKcnt⟩ := hf
  dsimp only at hrowLen hKpos hKcnt
  set L := x.length with hL
  -- Bounds extracted from the input encoding.
  have hm_le : eqs.length ≤ L := decoded_middle_list_length_le hx
  have heqs_bits : ∃ s : Bits, s.length ≤ L ∧ bitDecode s = some eqs := by
    have h₁ := (decode_pair_fields (decode_pair_fields hx).2).1
    have hf₁ := length_frames x
    have hf₂ := length_frames (afterFrame x)
    exact ⟨firstFrame (afterFrame x), by omega, h₁⟩
  obtain ⟨seq, hseq_len, hseq_dec⟩ := heqs_bits
  have heq_bounds : ∀ e ∈ eqs, e.1.length ≤ L ∧
      (∀ a ∈ e.1, |intOf a| ≤ (2 : ℤ) ^ (L + 1)) ∧ |intOf e.2| ≤ (2 : ℤ) ^ (L + 1) := by
    intro e he
    obtain ⟨te, hte_len, hte_dec⟩ := mem_list_decode_subframe hseq_dec he
    obtain ⟨hrow_dec, hb_dec⟩ := decode_pair_fields hte_dec
    have hfr := length_frames te
    have hrl : e.1.length ≤ L := (decoded_list_length_le hrow_dec).trans (by omega)
    have hbl : |intOf e.2| ≤ (2 : ℤ) ^ (L + 1) :=
      (zpair_abs_le_decode hb_dec).trans
        (pow_le_pow_right₀ (by decide) (by omega : (afterFrame te).length + 1 ≤ L + 1))
    refine ⟨hrl, ?_, hbl⟩
    intro a ha
    obtain ⟨ta, hta_len, hta_dec⟩ := mem_list_decode_subframe hrow_dec ha
    exact (zpair_abs_le_decode hta_dec).trans
      (pow_le_pow_right₀ (by decide) (by omega : ta.length + 1 ≤ L + 1))
  have heqs_ne : eqs ≠ [] := by
    intro hnil
    subst hnil
    simp at hKcnt
    omega
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil eqs heqs_ne
  have hn_le : n ≤ L := by
    have := (heq_bounds e₀ he₀).1
    rw [hrowLen e₀ he₀] at this
    exact this
  -- Filter to the satisfied equations and solve with a short rational vector.
  let satP : EqRow → Bool := fun e =>
    decide (∑ j : Fin n, (intOf (e.1.getD j (0, 0)) : ℚ) * xsol j = intOf e.2)
  let satEqs : List EqRow := eqs.filter satP
  have hsat_len : K ≤ satEqs.length := by
    rw [List.countP_eq_length_filter] at hKcnt
    exact hKcnt
  have hsat_le : satEqs.length ≤ L := (List.length_filter_le _ _).trans hm_le
  let A : Matrix (Fin satEqs.length) (Fin n ⊕ Fin n) ℤ := fun k t =>
    match t with
    | Sum.inl j => intOf ((satEqs[k]).1.getD j (0, 0))
    | Sum.inr j => -intOf ((satEqs[k]).1.getD j (0, 0))
  let b : Fin satEqs.length → ℤ := fun k => intOf (satEqs[k]).2
  have hA_bound : ∀ k t, |A k t| ≤ (2 : ℤ) ^ (L + 1) := by
    intro k t
    have hmem : satEqs[k] ∈ eqs := (List.mem_filter.mp (List.getElem_mem k.isLt)).1
    have hget : ∀ j : Fin n, |intOf ((satEqs[k]).1.getD j (0, 0))| ≤ (2 : ℤ) ^ (L + 1) := by
      intro j
      by_cases hj : (j : ℕ) < (satEqs[k]).1.length
      · rw [List.getD_eq_getElem _ _ hj]
        exact (heq_bounds _ hmem).2.1 _ (List.getElem_mem hj)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
        simp [intOf]
    cases t with
    | inl j => exact hget j
    | inr j => simpa [A, abs_neg] using hget j
  have hb_bound : ∀ k, |b k| ≤ (2 : ℤ) ^ (L + 1) := fun k =>
    (heq_bounds _ (List.mem_filter.mp (List.getElem_mem k.isLt)).1).2.2
  let u : Fin n ⊕ Fin n → ℝ := fun t =>
    match t with
    | Sum.inl j => max ((xsol j : ℚ) : ℝ) 0
    | Sum.inr j => max (-((xsol j : ℚ) : ℝ)) 0
  have hu_nonneg : 0 ≤ u := fun t => by cases t <;> simp [u]
  have hAu : (A.map (Int.cast : ℤ → ℝ)) *ᵥ u = fun k => (b k : ℝ) := by
    funext k
    have hsatk : satP satEqs[k] = true := (List.mem_filter.mp (List.getElem_mem k.isLt)).2
    simp only [satP, decide_eq_true_eq] at hsatk
    have hsplit : ∀ r : ℝ, max r 0 - max (-r) 0 = r := by
      intro r
      rcases le_total r 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type]
    simp only [A, u, b]
    have hcomb :
        (∑ j : Fin n, ((intOf ((satEqs[k]).1.getD j (0, 0)) : ℤ) : ℝ) *
          max ((xsol j : ℚ) : ℝ) 0) +
        (∑ j : Fin n, ((-intOf ((satEqs[k]).1.getD j (0, 0)) : ℤ) : ℝ) *
          max (-((xsol j : ℚ) : ℝ)) 0) =
        ∑ j : Fin n, ((intOf ((satEqs[k]).1.getD j (0, 0)) : ℤ) : ℝ) * ((xsol j : ℚ) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      have := hsplit ((xsol j : ℚ) : ℝ)
      linear_combination ((intOf ((satEqs[k]).1.getD j (0, 0)) : ℤ) : ℝ) * this
    rw [hcomb]
    have hcast := congrArg (Rat.cast : ℚ → ℝ) hsatk
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using hcast
  obtain ⟨q, hq0, hAq, hqbound⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_abs_le
      A b (L + 1) hA_bound hb_bound hu_nonneg hAu
  -- Bound numerators, denominators, and common denominator `D`.
  set E := 2 * L * (5 * L + 2) with hE
  have hF_le : ∀ t, (q t).num.natAbs ≤ 2 ^ E ∧ (q t).den ≤ 2 ^ E := by
    have hcard_i : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; omega
    have hcard_k : Fintype.card (Fin satEqs.length) = satEqs.length := by simp
    have hpow : (2 * n).factorial * (satEqs.length * 4 ^ (L + 1) + 1) ^ (2 * n) ≤ 2 ^ E := by
      refine (MathlibExt.Analysis.Convex.LPBasic.factorial_mul_pow_le_two_pow
        (2 * n) satEqs.length (L + 1)).trans (Nat.pow_le_pow_right (by decide) ?_)
      have : 2 * n + satEqs.length + 2 * (L + 1) ≤ 5 * L + 2 := by omega
      exact Nat.mul_le_mul (by omega) this
    intro t
    have ht := hqbound t
    rw [hcard_i, hcard_k] at ht
    exact ⟨ht.1.trans hpow, ht.2.trans hpow⟩
  let D : ℕ := ∏ t : Fin n ⊕ Fin n, (q t).den
  have hD_pos : 0 < D := Finset.prod_pos fun t _ => (q t).den_pos
  have hD_le : D ≤ 2 ^ (2 * L * E) := by
    calc D = ∏ t : Fin n ⊕ Fin n, (q t).den := rfl
      _ ≤ ∏ _t : Fin n ⊕ Fin n, 2 ^ E := Finset.prod_le_prod fun t _ => (hF_le t).2
      _ = (2 ^ E) ^ (2 * n) := by simp; ring
      _ = 2 ^ (2 * n * E) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 2 ^ (2 * L * E) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  let yPos : Fin n → ℕ := fun j => (D / (q (Sum.inl j)).den) * (q (Sum.inl j)).num.natAbs
  let yNeg : Fin n → ℕ := fun j => (D / (q (Sum.inr j)).den) * (q (Sum.inr j)).num.natAbs
  let y : List ZPair := List.ofFn fun j : Fin n => (yPos j, yNeg j)
  have hy_len : y.length = n := by simp [y]
  have hy_bound : ∀ p ∈ y, p.1 ≤ 2 ^ ((2 * L + 1) * E) ∧ p.2 ≤ 2 ^ ((2 * L + 1) * E) := by
    intro p hp
    simp only [y, List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    have hmul : ∀ t : Fin n ⊕ Fin n,
        (D / (q t).den) * (q t).num.natAbs ≤ 2 ^ ((2 * L + 1) * E) := by
      intro t
      calc (D / (q t).den) * (q t).num.natAbs
          ≤ D * (q t).num.natAbs := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
        _ ≤ 2 ^ (2 * L * E) * 2 ^ E := Nat.mul_le_mul hD_le (hF_le t).1
        _ = 2 ^ ((2 * L + 1) * E) := by rw [← pow_add]; congr 1; ring
    exact ⟨hmul (Sum.inl j), hmul (Sum.inr j)⟩
  have hq_scale : ∀ t : Fin n ⊕ Fin n,
      (((D / (q t).den) * (q t).num.natAbs : ℕ) : ℚ) = (D : ℚ) * q t := by
    intro t
    have hdvd : (q t).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
    have hdm : (D / (q t).den) * (q t).den = D := Nat.div_mul_cancel hdvd
    have hdmQ : ((D / (q t).den : ℕ) : ℚ) * ((q t).den : ℚ) = (D : ℚ) := by exact_mod_cast hdm
    have hnumZ : ((q t).num.natAbs : ℤ) = (q t).num :=
      Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hq0 t))
    have hnum : ((q t).num.natAbs : ℚ) = ((q t).num : ℚ) := by rw [← Int.cast_natCast, hnumZ]
    have hqmul : ((q t).den : ℚ) * q t = ((q t).num : ℚ) := by
      rw [mul_comm]
      exact Rat.mul_den_eq_num (q t)
    calc (((D / (q t).den) * (q t).num.natAbs : ℕ) : ℚ)
        = ((D / (q t).den : ℕ) : ℚ) * ((q t).num : ℚ) := by push_cast; rw [hnum]
      _ = ((D / (q t).den : ℕ) : ℚ) * (((q t).den : ℚ) * q t) := by rw [hqmul]
      _ = (((D / (q t).den : ℕ) : ℚ) * ((q t).den : ℚ)) * q t := by ring
      _ = (D : ℚ) * q t := by rw [hdmQ]
  have hsat_int : ∀ e ∈ eqs, satP e = true → sumZip e.1 y = intOf e.2 * (D : ℤ) := by
    intro e he hfe
    have hmem : e ∈ satEqs := List.mem_filter.mpr ⟨he, hfe⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hrowk : (satEqs[k]).1.length = n := hrowLen _ he
    have heq := congrFun hAq ⟨k, hk⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type] at heq
    simp only [A, b, Fin.getElem_fin] at heq
    have hsumQ :
        (∑ j : Fin n, (intOf ((satEqs[k]).1.getD j (0, 0)) : ℚ) *
          (intOf (y.getD j (0, 0)) : ℚ)) = (intOf (satEqs[k]).2 : ℚ) * (D : ℚ) := by
      have hterm : ∀ j : Fin n,
          (intOf (y.getD j (0, 0)) : ℚ) = (D : ℚ) * (q (Sum.inl j) - q (Sum.inr j)) := by
        intro j
        have hget : y.getD j (0, 0) = (yPos j, yNeg j) := by
          simp [y, j.isLt]
        rw [hget, intOf]
        push_cast
        rw [hq_scale (Sum.inl j), hq_scale (Sum.inr j)]
        ring
      have hlhs :
          (∑ j : Fin n, (intOf ((satEqs[k]).1.getD j (0, 0)) : ℚ) *
            (intOf (y.getD j (0, 0)) : ℚ)) =
          (D : ℚ) * ((∑ j : Fin n, (intOf ((satEqs[k]).1.getD j (0, 0)) : ℚ) * q (Sum.inl j)) +
            (∑ j : Fin n, (-intOf ((satEqs[k]).1.getD j (0, 0)) : ℚ) * q (Sum.inr j))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hterm j]
        ring
      rw [hlhs]
      have heq' : (∑ j : Fin n, (intOf ((satEqs[k]).1.getD j (0, 0)) : ℚ) * q (Sum.inl j)) +
          (∑ j : Fin n, (-intOf ((satEqs[k]).1.getD j (0, 0)) : ℚ) * q (Sum.inr j)) =
          (intOf (satEqs[k]).2 : ℚ) := by
        simpa only [Int.cast_neg] using heq
      rw [heq', mul_comm]
    have hsumZ :
        ∑ j : Fin n, intOf ((satEqs[k]).1.getD j (0, 0)) * intOf (y.getD j (0, 0)) =
          intOf (satEqs[k]).2 * (D : ℤ) := by
      exact_mod_cast hsumQ
    rw [sumZip_eq_finSum _ _ (hrowk.trans hy_len.symm)]
    have hcast :
        ∑ j : Fin (satEqs[k]).1.length,
          intOf ((satEqs[k]).1.getD j (0, 0)) * intOf (y.getD j (0, 0)) =
        ∑ j : Fin n, intOf ((satEqs[k]).1.getD j (0, 0)) * intOf (y.getD j (0, 0)) :=
      Fintype.sum_equiv (finCongr hrowk) _ _ fun _ => rfl
    rw [hcast, hsumZ]
  -- Assemble the certificate and verify `checkCert`.
  let fc := eqs.countP satP
  let rows := buildRows satP y eqs 0
  let c : Cert := (D, y, (fc, rows))
  refine ⟨c, ?_, ?_⟩
  · simp only [checkCert, c, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨hKpos, hD_pos⟩, hKcnt⟩, hy_len⟩, fun e he => hrowLen e he⟩, ?_⟩, ?_⟩, ?_⟩
    · have hch := buildRows_chain satP y eqs 0 initRow rfl
      simpa [rowChainOk, fc, rows] using hch
    · exact (buildRows_length satP y eqs 0).symm
    · exact List.all_eq_true.mp (buildRows_check D satP y eqs 0
        (fun e he => (hrowLen e he).trans hy_len.symm) hsat_int)
  -- Bound the encoding length of `c`.
  · set W := L + (L + 1) + (2 * L + 1) * E + 1 with hW
    have hW_le : W ≤ 20 * (L + 1) ^ 3 := by
      simp only [hW, hE]
      nlinarith
    have hsize_of_lt : ∀ m : ℕ, m < 2 ^ W → m.size ≤ W := fun _ hm => Nat.size_le.mpr hm
    have hpow_strict : ∀ k : ℕ, k < W → 2 ^ k < 2 ^ W := fun _ hk =>
      Nat.pow_lt_pow_right (by decide) hk
    have hD_size : D.size ≤ W :=
      hsize_of_lt D (hD_le.trans_lt (hpow_strict (2 * L * E) (by simp only [hW]; nlinarith)))
    have hfc_size : fc.size ≤ W := by
      have h1 : fc ≤ L := (List.countP_le_length).trans hm_le
      have h2 : L < 2 ^ L := Nat.lt_two_pow_self
      exact hsize_of_lt fc ((h1.trans_lt h2).trans_le
        (Nat.pow_le_pow_right (by decide) (by simp only [hW]; omega)))
    have hy_size : ∀ p ∈ y, p.1.size ≤ W ∧ p.2.size ≤ W := by
      intro p hp
      have hpb := hy_bound p hp
      have hlt : 2 ^ ((2 * L + 1) * E) < 2 ^ W := hpow_strict _ (by simp only [hW]; omega)
      exact ⟨hsize_of_lt _ (hpb.1.trans_lt hlt), hsize_of_lt _ (hpb.2.trans_lt hlt)⟩
    have hy_enc : (bitEncode y).length ≤ L * (6 * W + 3) := by
      have h1 := length_encode_list_le y (3 * W + 1) fun p hp =>
        zpair_encode_len_le p (hy_size p hp).1 (hy_size p hp).2
      have h2 : y.length ≤ L := hy_len.le.trans hn_le
      have h3 : 2 * (3 * W + 1) + 1 = 6 * W + 3 := by omega
      rw [h3] at h1
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    have hrows_enc : (bitEncode rows).length ≤ L * (2 * ((L + 1) * (30 * W + 15)) + 1) := by
      have hrow_elem : ∀ (es : List EqRow) (k : ℕ),
          k + es.length ≤ L →
          (∀ e ∈ es, e.1.length = y.length) →
          (∀ e ∈ es, ∀ a ∈ e.1, |intOf a| ≤ (2 : ℤ) ^ (L + 1)) →
          ∀ r ∈ buildRows satP y es k, (bitEncode r).length ≤ (L + 1) * (30 * W + 15) := by
        intro es
        induction es with
        | nil => intro _ _ _ _ _ hr; simp [buildRows] at hr
        | cons e es ih =>
          intro k hk hlen hab r hr
          unfold buildRows at hr
          have hkL : k + 1 ≤ L := by simp at hk; omega
          have hcnt_size : ∀ m ≤ L, m.size ≤ W := fun m hm =>
            hsize_of_lt m ((hm.trans_lt Nat.lt_two_pow_self).trans_le
              (Nat.pow_le_pow_right (by decide) (by simp only [hW]; omega)))
          split_ifs at hr with hfe
          · rcases List.mem_cons.mp hr with rfl | hmem
            · have heLen : e.1.length = y.length := hlen e List.mem_cons_self
              have hstep_le : ∀ s ∈ buildSteps e.1 y 0, (bitEncode s).length ≤ 15 * W + 7 := by
                intro s hs
                have hsb := buildSteps_bound (2 ^ (L + 1)) (2 ^ ((2 * L + 1) * E)) e.1 y 0
                  heLen (fun a ha => by exact_mod_cast hab e List.mem_cons_self a ha) hy_bound s hs
                have hprod_lt :
                    0 + e.1.length * (2 ^ (L + 1) * 2 ^ ((2 * L + 1) * E)) < 2 ^ W := by
                  have hel : e.1.length ≤ L := by omega
                  calc 0 + e.1.length * (2 ^ (L + 1) * 2 ^ ((2 * L + 1) * E))
                      ≤ L * (2 ^ (L + 1) * 2 ^ ((2 * L + 1) * E)) := by
                        rw [Nat.zero_add]; exact Nat.mul_le_mul_right _ hel
                    _ < 2 ^ L * (2 ^ (L + 1) * 2 ^ ((2 * L + 1) * E)) :=
                        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
                    _ = 2 ^ (L + (L + 1) + (2 * L + 1) * E) := by
                        rw [← pow_add, ← pow_add]; congr 1; ring
                    _ < 2 ^ W := hpow_strict _ (by simp only [hW]; omega)
                have hy_lt : 2 ^ ((2 * L + 1) * E) < 2 ^ W :=
                  hpow_strict _ (by simp only [hW]; omega)
                have hs1 := zpair_encode_len_le s.1
                  (hsize_of_lt _ (hsb.1.trans_lt hy_lt)) (hsize_of_lt _ (hsb.2.1.trans_lt hy_lt))
                have hs2 := zpair_encode_len_le s.2.1
                  (hsize_of_lt _ (hsb.2.2.1.trans_lt hprod_lt))
                  (hsize_of_lt _ (hsb.2.2.2.1.trans_lt hprod_lt))
                have hs3 := zpair_encode_len_le s.2.2
                  (hsize_of_lt _ (hsb.2.2.2.2.1.trans_lt hprod_lt))
                  (hsize_of_lt _ (hsb.2.2.2.2.2.trans_lt hprod_lt))
                rw [step_encode_len]
                omega
              have hsteps_enc : (bitEncode (buildSteps e.1 y 0)).length ≤ L * (30 * W + 15) := by
                have h1 := length_encode_list_le (buildSteps e.1 y 0) (15 * W + 7) hstep_le
                have h2 : (buildSteps e.1 y 0).length ≤ L := by
                  rw [buildSteps_length _ _ _ heLen, heLen, hy_len]; exact hn_le
                have h3 : 2 * (15 * W + 7) + 1 = 30 * W + 15 := by omega
                rw [h3] at h1
                exact h1.trans (Nat.mul_le_mul_right _ h2)
              have htot_lt : (sumZip e.1 y).natAbs < 2 ^ W := by
                have habs : |sumZip e.1 y| ≤
                    ((e.1.length * (2 ^ (L + 1) * 2 ^ ((2 * L + 1) * E)) : ℕ) : ℤ) := by
                  rw [sumZip_eq_finSum _ _ heLen]
                  calc |∑ j : Fin e.1.length,
                          intOf (e.1.getD j (0, 0)) * intOf (y.getD j (0, 0))|
                      ≤ ∑ j : Fin e.1.length,
                          |intOf (e.1.getD j (0, 0)) * intOf (y.getD j (0, 0))| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _j : Fin e.1.length,
                          (((2 ^ (L + 1) * 2 ^ ((2 * L + 1) * E) : ℕ) : ℤ)) := by
                        refine Finset.sum_le_sum fun j _ => ?_
                        have ha1 : |intOf (e.1.getD j (0, 0))| ≤ ((2 ^ (L + 1) : ℕ) : ℤ) := by
                          rw [List.getD_eq_getElem _ _ j.isLt]
                          exact_mod_cast hab e List.mem_cons_self _ (List.getElem_mem j.isLt)
                        have hy1 : |intOf (y.getD j (0, 0))| ≤
                            ((2 ^ ((2 * L + 1) * E) : ℕ) : ℤ) := by
                          have hjy : (j : ℕ) < y.length := heLen ▸ j.isLt
                          rw [List.getD_eq_getElem _ _ hjy]
                          have := hy_bound _ (List.getElem_mem hjy)
                          rw [abs_le]; unfold intOf; omega
                        rw [abs_mul, Nat.cast_mul]
                        exact mul_le_mul ha1 hy1 (abs_nonneg _) (Nat.cast_nonneg _)
                    _ = ((e.1.length * (2 ^ (L + 1) * 2 ^ ((2 * L + 1) * E)) : ℕ) : ℤ) := by
                        simp
                have hna : (sumZip e.1 y).natAbs ≤
                    e.1.length * (2 ^ (L + 1) * 2 ^ ((2 * L + 1) * E)) := by
                  rw [Int.abs_eq_natAbs] at habs
                  exact_mod_cast habs
                have hel : e.1.length ≤ L := by omega
                calc (sumZip e.1 y).natAbs
                    ≤ L * (2 ^ (L + 1) * 2 ^ ((2 * L + 1) * E)) :=
                      hna.trans (Nat.mul_le_mul_right _ hel)
                  _ < 2 ^ L * (2 ^ (L + 1) * 2 ^ ((2 * L + 1) * E)) :=
                      Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
                  _ = 2 ^ (L + (L + 1) + (2 * L + 1) * E) := by
                      rw [← pow_add, ← pow_add]; congr 1; ring
                  _ < 2 ^ W := hpow_strict _ (by simp only [hW]; omega)
              have hof_enc : (bitEncode (ofInt (sumZip e.1 y))).length ≤ 3 * W + 1 := by
                have hof : (ofInt (sumZip e.1 y)).1 ≤ (sumZip e.1 y).natAbs ∧
                    (ofInt (sumZip e.1 y)).2 ≤ (sumZip e.1 y).natAbs := by
                  unfold ofInt; split_ifs <;> simp
                exact zpair_encode_len_le _
                  (hsize_of_lt _ (hof.1.trans_lt htot_lt)) (hsize_of_lt _ (hof.2.trans_lt htot_lt))
              have hcnt_enc : (bitEncode (k, k + 1)).length ≤ 3 * W + 1 :=
                zpair_encode_len_le _ (hcnt_size k (by omega)) (hcnt_size (k + 1) hkL)
              rw [rowCert_encode_len]
              have h1 : 2 * (bitEncode (k, k + 1)).length +
                  2 * (bitEncode (ofInt (sumZip e.1 y))).length +
                  (bitEncode (buildSteps e.1 y 0)).length + 5 ≤
                  (L + 1) * (30 * W + 15) := by
                rw [Nat.add_mul, Nat.one_mul]
                omega
              exact h1
            · exact ih (k + 1) (by simp at hk; omega)
                (fun e' he' => hlen e' (List.mem_cons_of_mem _ he'))
                (fun e' he' => hab e' (List.mem_cons_of_mem _ he')) r hmem
          · rcases List.mem_cons.mp hr with rfl | hmem
            · have hcnt_enc : (bitEncode (k, k)).length ≤ 3 * W + 1 :=
                zpair_encode_len_le _ (hcnt_size k (by omega)) (hcnt_size k (by omega))
              rw [rowCert_encode_len]
              have hz1 : (bitEncode ((0, 0) : ZPair)).length = 1 := rfl
              have hn1 : (bitEncode ([] : List Step)).length = 0 := rfl
              dsimp only
              rw [hz1, hn1, Nat.add_mul, Nat.one_mul]
              omega
            · exact ih k (by simp at hk; omega)
                (fun e' he' => hlen e' (List.mem_cons_of_mem _ he'))
                (fun e' he' => hab e' (List.mem_cons_of_mem _ he')) r hmem
      have h1 := length_encode_list_le rows ((L + 1) * (30 * W + 15))
        (hrow_elem eqs 0 (by omega)
          (fun e he => (hrowLen e he).trans hy_len.symm)
          (fun e he => (heq_bounds e he).2.1))
      have h2 : rows.length ≤ L := by rw [buildRows_length]; exact hm_le
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    rw [cert_encode_len]
    exact (by omega : 2 * D.size + 2 * (bitEncode y).length + 2 * fc.size +
        (bitEncode rows).length + 3 ≤
      2 * W + 2 * (L * (6 * W + 3)) + 2 * W +
        L * (2 * ((L + 1) * (30 * W + 15)) + 1) + 3).trans (cert_poly_bound L W hW_le)

/-! ### Raw verifier and polynomial-time proof -/

private def zEqRaw (u v : Bits) : Bool :=
  decide (decodeNat (firstFrame u) + decodeNat (afterFrame v) =
    decodeNat (afterFrame u) + decodeNat (firstFrame v))

private theorem polyZEq {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => zEqRaw (u s) (v s) := by
  have h := polyNatEq
    (polyEncodeAdd (hu.comp polyFirstFrame) (hv.comp polyAfterFrame))
    (polyEncodeAdd (hu.comp polyAfterFrame) (hv.comp polyFirstFrame))
  convert h using 2 with s
  simp [zEqRaw]

private theorem zEqRaw_decode {u v : Bits} {p q : ZPair}
    (hu : bitDecode u = some p) (hv : bitDecode v = some q) :
    zEqRaw u v = decide (intOf p = intOf q) := by
  obtain ⟨h1, h2⟩ := decode_pair_fields hu
  obtain ⟨h3, h4⟩ := decode_pair_fields hv
  rw [Bool.eq_iff_iff, zEqRaw, decide_eq_true_eq, decide_eq_true_eq,
    Option.some.inj h1, Option.some.inj h2, Option.some.inj h3, Option.some.inj h4]
  unfold intOf
  omega

private def zMulNatEqRaw (f b d : Bits) : Bool :=
  decide (decodeNat (firstFrame f) + decodeNat (afterFrame b) * decodeNat d =
    decodeNat (afterFrame f) + decodeNat (firstFrame b) * decodeNat d)

private theorem polyZMulNatEq {f b d : Bits → Bits} (hf : IsPolyTime f) (hb : IsPolyTime b)
    (hd : IsPolyTime d) : IsPolyTime fun s => zMulNatEqRaw (f s) (b s) (d s) := by
  have h := polyNatEq
    (polyEncodeAdd (hf.comp polyFirstFrame) (polyEncodeMul (hb.comp polyAfterFrame) hd))
    (polyEncodeAdd (hf.comp polyAfterFrame) (polyEncodeMul (hb.comp polyFirstFrame) hd))
  convert h using 2 with s
  simp [zMulNatEqRaw]

private theorem zMulNatEqRaw_decode {f b d : Bits} {fv bv : ZPair} {dv : ℕ}
    (hf : bitDecode f = some fv) (hb : bitDecode b = some bv) (hd : bitDecode d = some dv) :
    zMulNatEqRaw f b d = decide (intOf fv = intOf bv * (dv : ℤ)) := by
  obtain ⟨h1, h2⟩ := decode_pair_fields hf
  obtain ⟨h3, h4⟩ := decode_pair_fields hb
  rw [Bool.eq_iff_iff, zMulNatEqRaw, decide_eq_true_eq, decide_eq_true_eq,
    Option.some.inj h1, Option.some.inj h2, Option.some.inj h3, Option.some.inj h4,
    Option.some.inj hd]
  unfold intOf
  constructor <;> intro h
  · have h' : ((fv.1 + bv.2 * dv : ℕ) : ℤ) = ((fv.2 + bv.1 * dv : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h'
    linarith
  · have h' : ((fv.1 + bv.2 * dv : ℕ) : ℤ) = ((fv.2 + bv.1 * dv : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast h'

private def stepEqRaw (_c a s : Bits) : Bool :=
  let a₁ := decodeNat (firstFrame a)
  let a₂ := decodeNat (afterFrame a)
  let y := firstFrame s
  let y₁ := decodeNat (firstFrame y)
  let y₂ := decodeNat (afterFrame y)
  let pre := firstFrame (afterFrame s)
  let p₁ := decodeNat (firstFrame pre)
  let p₂ := decodeNat (afterFrame pre)
  let post := afterFrame (afterFrame s)
  let q₁ := decodeNat (firstFrame post)
  let q₂ := decodeNat (afterFrame post)
  decide ((q₁ + p₂) + (a₁ * y₂ + a₂ * y₁) = (q₂ + p₁) + (a₁ * y₁ + a₂ * y₂))

private theorem polyStepEqRaw :
    IsPolyTime fun t => stepEqRaw (firstFrame t) (firstFrame (afterFrame t))
      (afterFrame (afterFrame t)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hA.comp hF
  have hs := hA.comp hA
  have ha₁ := ha.comp hF
  have ha₂ := ha.comp hA
  have hy := hs.comp hF
  have hy₁ := hy.comp hF
  have hy₂ := hy.comp hA
  have hpre := (hs.comp hA).comp hF
  have hp₁ := hpre.comp hF
  have hp₂ := hpre.comp hA
  have hpost := (hs.comp hA).comp hA
  have hq₁ := hpost.comp hF
  have hq₂ := hpost.comp hA
  have h := polyNatEq
    (polyEncodeAdd (polyEncodeAdd hq₁ hp₂)
      (polyEncodeAdd (polyEncodeMul ha₁ hy₂) (polyEncodeMul ha₂ hy₁)))
    (polyEncodeAdd (polyEncodeAdd hq₂ hp₁)
      (polyEncodeAdd (polyEncodeMul ha₁ hy₁) (polyEncodeMul ha₂ hy₂)))
  convert h using 2 with t
  simp [stepEqRaw]

private theorem stepEqRaw_decode (c : Bits) {a s : Bits} {av : ZPair} {sv : Step}
    (ha : bitDecode a = some av) (hs : bitDecode s = some sv) :
    stepEqRaw c a s = decide (intOf sv.2.2 = intOf sv.2.1 + intOf av * intOf sv.1) := by
  obtain ⟨ha1, ha2⟩ := decode_pair_fields ha
  obtain ⟨hy, hpp⟩ := decode_pair_fields hs
  obtain ⟨hy1, hy2⟩ := decode_pair_fields hy
  obtain ⟨hpre, hpost⟩ := decode_pair_fields hpp
  obtain ⟨hp1, hp2⟩ := decode_pair_fields hpre
  obtain ⟨hq1, hq2⟩ := decode_pair_fields hpost
  rw [Bool.eq_iff_iff, stepEqRaw, decide_eq_true_eq, decide_eq_true_eq,
    Option.some.inj ha1, Option.some.inj ha2, Option.some.inj hy1, Option.some.inj hy2,
    Option.some.inj hp1, Option.some.inj hp2, Option.some.inj hq1, Option.some.inj hq2]
  unfold intOf
  constructor <;> intro h
  · have h' : (((sv.2.2.1 + sv.2.1.2) + (av.1 * sv.1.2 + av.2 * sv.1.1) : ℕ) : ℤ) =
        (((sv.2.2.2 + sv.2.1.1) + (av.1 * sv.1.1 + av.2 * sv.1.2) : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  · have h' : (((sv.2.2.1 + sv.2.1.2) + (av.1 * sv.1.2 + av.2 * sv.1.1) : ℕ) : ℤ) =
        (((sv.2.2.2 + sv.2.1.1) + (av.1 * sv.1.1 + av.2 * sv.1.2) : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast h'

private def stepYRaw (_c yj s : Bits) : Bool := zEqRaw yj (firstFrame s)

private def stepChainRaw (_c u v : Bits) : Bool :=
  zEqRaw (afterFrame (afterFrame u)) (firstFrame (afterFrame v))

private def endStepRaw (f : Bits) : Bits :=
  delimit (bitEncode ((0, 0) : ZPair)) ++ (delimit f ++ bitEncode ((0, 0) : ZPair))

private def endRowRaw (fc : Bits) : Bits :=
  delimit (bitEncode false) ++
    (delimit (delimit fc ++ bitEncode (0 : ℕ)) ++ bitEncode (((0, 0), []) : ZPair × List Step))

private theorem decode_pair_mk {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p q : Bits} {a : α} {b : β} (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    bitDecode (α := α × β) (delimit p ++ q) = some (a, b) := by
  change (match undelimit (delimit p ++ q) with
    | none => none
    | some (u, v) => match bitDecode (α := α) u, bitDecode (α := β) v with
      | some a', some b' => some (a', b')
      | _, _ => none) = some (a, b)
  simp [undelimit_delimit, hp, hq]

private theorem decode_snoc_frame {α : Type} [BitstringEncoding α] {xs q : Bits} {as : List α}
    {b : α} (hxs : bitDecode (α := List α) xs = some as) (hq : bitDecode q = some b) :
    bitDecode (α := List α) (xs ++ delimit q) = some (as ++ [b]) := by
  obtain ⟨bs, rfl, hf⟩ := list_frames hxs
  change (undelimitBlocks ((bs.map delimit).flatten ++ delimit q)).bind (List.mapM bitDecode) = _
  have he : (bs.map delimit).flatten ++ delimit q = ((bs ++ [q]).map delimit).flatten := by simp
  rw [he, undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr
    (List.rel_append hf (List.Forall₂.cons hq List.Forall₂.nil))

private theorem decode_endStepRaw {f : Bits} {fv : ZPair} (hf : bitDecode f = some fv) :
    bitDecode (α := Step) (endStepRaw f) = some (endStep fv) :=
  decode_pair_mk (bitDecode_bitEncode _) (decode_pair_mk hf (bitDecode_bitEncode _))

private theorem decode_endRowRaw {fc : Bits} {k : ℕ} (hfc : bitDecode fc = some k) :
    bitDecode (α := RowCert) (endRowRaw fc) = some (endRow k) :=
  decode_pair_mk (bitDecode_bitEncode _)
    (decode_pair_mk (decode_pair_mk hfc (bitDecode_bitEncode _)) (bitDecode_bitEncode _))

private def rowCheckRaw (dy e r : Bits) : Bool :=
  let D := firstFrame dy
  let y := afterFrame dy
  let row := firstFrame e
  let b := afterFrame e
  let flag := (firstFrame r).headD false
  let cnt := firstFrame (afterFrame r)
  let rest := afterFrame (afterFrame r)
  let f := firstFrame rest
  let steps := afterFrame rest
  (if flag then decide (decodeNat (firstFrame cnt) + 1 = decodeNat (afterFrame cnt))
   else decide (decodeNat (firstFrame cnt) = decodeNat (afterFrame cnt))) &&
  (if flag then
    all2 stepYRaw [] y steps &&
    all2 stepEqRaw [] row steps &&
    all2 stepChainRaw [] (delimit (bitEncode initStep) ++ steps)
      (steps ++ delimit (endStepRaw f)) &&
    zMulNatEqRaw f b D
  else true)

private theorem polyRowCheckRaw :
    IsPolyTime fun t => rowCheckRaw (firstFrame t) (firstFrame (afterFrame t))
      (afterFrame (afterFrame t)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := hF.comp hF
  have hy := hF.comp hA
  have he := hA.comp hF
  have hrow := he.comp hF
  have hb := he.comp hA
  have hr := hA.comp hA
  have hflag := polyHead (hr.comp hF)
  have hcnt := (hr.comp hA).comp hF
  have hrest := (hr.comp hA).comp hA
  have hf := hrest.comp hF
  have hsteps := hrest.comp hA
  have hcntPlus : IsPolyTime fun t =>
      decide (decodeNat (firstFrame (firstFrame (afterFrame (afterFrame (afterFrame t))))) + 1 =
        decodeNat (afterFrame (firstFrame (afterFrame (afterFrame (afterFrame t)))))) := by
    have h := polyNatEq (polyEncodeAdd (hcnt.comp hF) (polyConst (encodeNat 1))) (hcnt.comp hA)
    convert h using 2 with t
    simp
  have hcntCheck := polyIteB hflag hcntPlus (polyNatEq (hcnt.comp hF) (hcnt.comp hA))
  have hstepY : IsPolyTime fun s =>
      stepYRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyZEq (hA.comp hF) ((hA.comp hA).comp hF)
  have hstepChain : IsPolyTime fun s =>
      stepChainRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyZEq (((hA.comp hF).comp hA).comp hA) (((hA.comp hA).comp hA).comp hF)
  have hendStep : IsPolyTime fun t =>
      endStepRaw (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame t))))) :=
    polyPack (polyConst (bitEncode ((0, 0) : ZPair)))
      (polyPack hf (polyConst (bitEncode ((0, 0) : ZPair))))
  have hAllY := polyAll2 hstepY (polyConst []) hy hsteps
  have hAllEq := polyAll2 polyStepEqRaw (polyConst []) hrow hsteps
  have hAllCh := polyAll2 hstepChain (polyConst [])
    (polyAppend (polyConst (delimit (bitEncode initStep))) hsteps)
    (polyAppend hsteps (hendStep.comp polyDelimit))
  have hFinal := polyZMulNatEq hf hb hD
  have hbody := polyIteB hflag
    (combine Bool.and (combine Bool.and (combine Bool.and hAllY hAllEq) hAllCh) hFinal)
    (polyHead (polyConst [true]))
  exact combine Bool.and hcntCheck hbody

private theorem rowCheckRaw_decode {D_b y_b e_b r_b : Bits} {D : ℕ} {y : List ZPair} {e : EqRow}
    {r : RowCert} (hD : bitDecode D_b = some D) (hy : bitDecode y_b = some y)
    (he : bitDecode e_b = some e) (hr : bitDecode r_b = some r) :
    rowCheckRaw (delimit D_b ++ y_b) e_b r_b = rowCheck D y e r := by
  obtain ⟨hrow, hb⟩ := decode_pair_fields he
  obtain ⟨hflag, hrc1⟩ := decode_pair_fields hr
  obtain ⟨hcnt, hrest⟩ := decode_pair_fields hrc1
  obtain ⟨hc1, hc2⟩ := decode_pair_fields hcnt
  obtain ⟨hf, hsteps⟩ := decode_pair_fields hrest
  have hflagEq : (firstFrame r_b).headD false = r.1 := by
    rw [bool_eq_of_decode hflag]; rfl
  have hAllY : all2 stepYRaw [] y_b (afterFrame (afterFrame (afterFrame r_b))) =
      (decide (y.length = r.2.2.2.length) &&
        (y.zip r.2.2.2).all fun p => decide (intOf p.1 = intOf p.2.1)) :=
    all2_decode (P := stepYRaw) (Q := fun p q => decide (intOf p = intOf q.1)) hy hsteps
      fun _ _ _ _ h1 h2 => zEqRaw_decode h1 (decode_pair_fields h2).1
  have hAllEq : all2 stepEqRaw [] (firstFrame e_b) (afterFrame (afterFrame (afterFrame r_b))) =
      (decide (e.1.length = r.2.2.2.length) &&
        (e.1.zip r.2.2.2).all fun p =>
          decide (intOf p.2.2.2 = intOf p.2.2.1 + intOf p.1 * intOf p.2.1)) :=
    all2_decode hrow hsteps fun _ _ _ _ h1 h2 => stepEqRaw_decode [] h1 h2
  have hAllCh : all2 stepChainRaw []
      (delimit (bitEncode initStep) ++ afterFrame (afterFrame (afterFrame r_b)))
      (afterFrame (afterFrame (afterFrame r_b)) ++
        delimit (endStepRaw (firstFrame (afterFrame (afterFrame r_b))))) =
      stepChainOk r.2.2.1 r.2.2.2 := by
    have hl : bitDecode (α := List Step)
        (delimit (bitEncode initStep) ++ afterFrame (afterFrame (afterFrame r_b))) =
        some (initStep :: r.2.2.2) := by
      rw [decode_list_delimit, bitDecode_bitEncode, hsteps]; rfl
    have hr' := decode_snoc_frame hsteps (decode_endStepRaw hf)
    rw [all2_decode (Q := fun u v => decide (intOf u.2.2 = intOf v.2.1)) hl hr'
      (fun _ _ _ _ h1 h2 => zEqRaw_decode
        (decode_pair_fields (decode_pair_fields h1).2).2
        (decode_pair_fields (decode_pair_fields h2).2).1)]
    simp [stepChainOk]
  have hFin : zMulNatEqRaw (firstFrame (afterFrame (afterFrame r_b))) (afterFrame e_b) D_b =
      decide (intOf r.2.2.1 = intOf e.2 * (D : ℤ)) :=
    zMulNatEqRaw_decode hf hb hD
  simp only [rowCheckRaw, rowCheck, firstFrame_delimit, afterFrame_delimit, hflagEq,
    Option.some.inj hc1, Option.some.inj hc2, hAllY, hAllEq, hAllCh, hFin, Bool.and_assoc]

private def rowChainRaw (_c u v : Bits) : Bool :=
  decide (decodeNat (afterFrame (firstFrame (afterFrame u))) =
    decodeNat (firstFrame (firstFrame (afterFrame v))))

private def verify (p : Bits × Bits) : Bool :=
  let x := p.1
  let w := p.2
  let n := firstFrame x
  let eqs := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  let D := firstFrame w
  let y := firstFrame (afterFrame w)
  let fc := firstFrame (afterFrame (afterFrame w))
  let rows := afterFrame (afterFrame (afterFrame w))
  (bitDecode (α := Instance) x).isSome &&
  (bitDecode (α := Cert) w).isSome &&
  !K.isEmpty &&
  !D.isEmpty &&
  !decide (decodeNat fc < decodeNat K) &&
  frameCountEq n y &&
  allF (fun nb eb => frameCountEq nb (firstFrame eb)) n eqs &&
  all2 rowChainRaw [] (delimit (bitEncode initRow) ++ rows) (rows ++ delimit (endRowRaw fc)) &&
  all2 rowCheckRaw (delimit D ++ y) eqs rows

private theorem polyVerify : IsPolyTime verify := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hnat := polyDecodable_nat
  have hzp := polyDecodable_prod hnat hnat
  have heq := polyDecodable_prod (polyDecodable_list hzp) hzp
  have hi : PolyDecodable Instance :=
    polyDecodable_prod hnat (polyDecodable_prod (polyDecodable_list heq) hnat)
  have hstep : PolyDecodable Step := polyDecodable_prod hzp (polyDecodable_prod hzp hzp)
  have hrowc : PolyDecodable RowCert :=
    polyDecodable_prod polyDecodable_bool
      (polyDecodable_prod hzp (polyDecodable_prod hzp (polyDecodable_list hstep)))
  have hc : PolyDecodable Cert :=
    polyDecodable_prod hnat (polyDecodable_prod (polyDecodable_list hzp)
      (polyDecodable_prod hnat (polyDecodable_list hrowc)))
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hx := hF.comp hu
  have hw := hA.comp hu
  have hn := hx.comp hF
  have heqs := (hx.comp hA).comp hF
  have hK := (hx.comp hA).comp hA
  have hD := hw.comp hF
  have hy := (hw.comp hA).comp hF
  have hfc := ((hw.comp hA).comp hA).comp hF
  have hrows := ((hw.comp hA).comp hA).comp hA
  have hwfRows := polyAllF (P := fun nb eb => frameCountEq nb (firstFrame eb))
    (polyFrameCountEq hF (hA.comp hF)) hn heqs
  have hrcStep : IsPolyTime fun s =>
      rowChainRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq ((((hA.comp hF).comp hA).comp hF).comp hA)
      ((((hA.comp hA).comp hA).comp hF).comp hF)
  have hendRow : IsPolyTime fun s =>
      endRowRaw (firstFrame (afterFrame (afterFrame (unframeBits (afterFrame s))))) :=
    polyPack (polyConst (bitEncode false))
      (polyPack (polyPack hfc (polyConst (bitEncode (0 : ℕ))))
        (polyConst (bitEncode (((0, 0), []) : ZPair × List Step))))
  have hrowCh := polyAll2 hrcStep (polyConst [])
    (polyAppend (polyConst (delimit (bitEncode initRow))) hrows)
    (polyAppend hrows (hendRow.comp polyDelimit))
  have hrowChk := polyAll2 polyRowCheckRaw (polyPack hD hy) heqs hrows
  have h := combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and
                (combine Bool.and (hi _ hx) (hc _ hw))
                (polyNotB (hK.comp polyIsEmpty)))
              (polyNotB (hD.comp polyIsEmpty)))
            (polyNotB (polyNatLt hfc hK)))
          (polyFrameCountEq hn hy))
        hwfRows)
      hrowCh)
    hrowChk
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have hpw : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hpw, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem verify_decode {x w : Bits} {i : Instance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = checkCert i c := by
  obtain ⟨hn, hx1⟩ := decode_pair_fields hx
  obtain ⟨heqs, hK⟩ := decode_pair_fields hx1
  obtain ⟨hD, hw1⟩ := decode_pair_fields hw
  obtain ⟨hy, hw2⟩ := decode_pair_fields hw1
  obtain ⟨hfc, hrows⟩ := decode_pair_fields hw2
  have hKpos : (!(afterFrame (afterFrame x)).isEmpty) = decide (0 < i.2.2) := by
    rw [Bool.eq_iff_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ← Option.some.inj hK]
    exact (not_congr (decodeNat_eq_zero_iff _)).symm
  have hDpos : (!(firstFrame w).isEmpty) = decide (0 < c.1) := by
    rw [Bool.eq_iff_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ← Option.some.inj hD]
    exact (not_congr (decodeNat_eq_zero_iff _)).symm
  have hKle : (!decide (decodeNat (firstFrame (afterFrame (afterFrame w))) <
      decodeNat (afterFrame (afterFrame x)))) = decide (i.2.2 ≤ c.2.2.1) := by
    rw [Option.some.inj hfc, Option.some.inj hK, Bool.eq_iff_iff]
    simp
  have hyLen : frameCountEq (firstFrame x) (firstFrame (afterFrame w)) =
      decide (c.2.1.length = i.1) := by
    rw [frameCountEq_decode hy, Option.some.inj hn]
  have hwfRows : allF (fun nb eb => frameCountEq nb (firstFrame eb))
      (firstFrame x) (firstFrame (afterFrame x)) =
      i.2.1.all (fun e => decide (e.1.length = i.1)) := by
    refine allF_decode heqs fun _ _ he => ?_
    rw [frameCountEq_decode (decode_pair_fields he).1, Option.some.inj hn]
  have hrowCh : all2 rowChainRaw []
      (delimit (bitEncode initRow) ++ afterFrame (afterFrame (afterFrame w)))
      (afterFrame (afterFrame (afterFrame w)) ++
        delimit (endRowRaw (firstFrame (afterFrame (afterFrame w))))) =
      rowChainOk c.2.2.1 c.2.2.2 := by
    have hl : bitDecode (α := List RowCert)
        (delimit (bitEncode initRow) ++ afterFrame (afterFrame (afterFrame w))) =
        some (initRow :: c.2.2.2) := by
      rw [decode_list_delimit, bitDecode_bitEncode, hrows]; rfl
    have hr := decode_snoc_frame hrows (decode_endRowRaw hfc)
    rw [all2_decode (Q := fun u v => decide (u.2.1.2 = v.2.1.1)) hl hr fun _ _ _ _ h1 h2 => by
      have h1' := (decode_pair_fields (decode_pair_fields (decode_pair_fields h1).2).1).2
      have h2' := (decode_pair_fields (decode_pair_fields (decode_pair_fields h2).2).1).1
      rw [rowChainRaw, Option.some.inj h1', Option.some.inj h2']]
    simp [rowChainOk]
  have hrowChk : all2 rowCheckRaw (delimit (firstFrame w) ++ firstFrame (afterFrame w))
      (firstFrame (afterFrame x)) (afterFrame (afterFrame (afterFrame w))) =
      (decide (i.2.1.length = c.2.2.2.length) &&
        (i.2.1.zip c.2.2.2).all fun p => rowCheck c.1 c.2.1 p.1 p.2) :=
    all2_decode heqs hrows fun _ _ _ _ h1 h2 => rowCheckRaw_decode hD hy h1 h2
  simp only [verify, checkCert, hx, hw, Option.isSome_some, Bool.true_and,
    hKpos, hDpos, hKle, hyLen, hwfRows, hrowCh, hrowChk, Bool.and_assoc]

/-- **MAXIMUM SATISFYING LINEAR SUBSYSTEM belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumSatisfyingLinearSubsystem_mem_NP :
    maximumSatisfyingLinearSubsystemDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 2000 * (Polynomial.X + 1) ^ 5, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [maximumSatisfyingLinearSubsystemDec, hx, verify]
  | some i =>
    simp only [maximumSatisfyingLinearSubsystemDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl,
        (verify_decode hx (bitDecode_bitEncode c)).trans hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_decode hx hw] at hv
        exact sound hv

end MetaMathlibExt.Complexity.NPComplete.MaximumSatisfyingLinearSubsystem
