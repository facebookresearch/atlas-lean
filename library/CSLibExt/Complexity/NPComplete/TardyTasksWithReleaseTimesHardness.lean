/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TardyTasksWithReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValuesHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Hardness of minimizing the number of tardy tasks with release times

Use the reduction from PARTITION to scheduling with at most two release times and two deadlines.
As in `TardyTasksWithReleaseTimesDefs`, prepend a task that is always late and allow one late
completion. The original jobs must then all meet their deadlines. The target has no restriction
on the number of distinct times, so the map checks that part of the source format explicitly.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TardyTasksWithReleaseTimes

open BitstringEncoding ReleaseDeadlinesScheduling
open SequencingWithReleaseTimesAndDeadlinesTwoValues
  (sequencingWithReleaseTimesAndDeadlinesTwoValuesDec
    partitionDec_polyManyOneRed_sequencingWithReleaseTimesAndDeadlinesTwoValues)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private abbrev withDummy (js : ReleaseDeadlinesSchedulingInstance) :
    TardyTasksWithReleaseTimesInstance :=
  ((2, 0, 1) :: js, 1)

private theorem withDummy_feasible (js : ReleaseDeadlinesSchedulingInstance)
    (hp : ∀ j ∈ js, 0 < j.1) :
    TardyTasksWithReleaseTimesFeasible (withDummy js) ↔ ReleaseDeadlinesSchedulingFeasible js := by
  constructor
  · rintro ⟨σ, hs, hr, hlate⟩
    -- Task zero already accounts for the entire allowance.
    have onTime (j : Fin js.length) : σ j.succ + (js.get j).1 ≤ (js.get j).2.2 := by
      by_contra! h
      apply j.succ_ne_zero
      refine Finset.card_le_one_iff.mp hlate (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      change 1 < σ (0 : Fin (js.length + 1)) + 2
      omega
    let s : Fin js.length → ℕ := fun j => σ j.succ
    refine ⟨List.ofFn s, List.length_ofFn, ?_, ?_⟩
    · intro j hj
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simpa using hj),
        List.getElem_ofFn]
      exact ⟨hr (Fin.succ ⟨j, hj⟩), onTime ⟨j, hj⟩⟩
    · intro a ha b hb hab
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb,
        List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_ofFn,
        List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_ofFn]
      have hne : σ (Fin.succ ⟨a, ha⟩) ≠ σ (Fin.succ ⟨b, hb⟩) :=
        hs.1.ne (fun h => hab.ne (congrArg Fin.val (Fin.succ_inj.mp h)))
      exact (lt_or_gt_of_ne hne).imp (hs.2 _ _) (hs.2 _ _)
  · rintro ⟨start, _, hw, hsep⟩
    -- Start the dummy at the largest deadline, or at zero if there are no original jobs.
    let s : Fin js.length → ℕ := fun j => start.getD j 0
    let D := Finset.univ.sup fun j : Fin js.length => (js.get j).2.2
    have pos (j : Fin js.length) : 0 < (js.get j).1 := hp _ (js.get_mem j)
    have window (j : Fin js.length) :
        (js.get j).2.1 ≤ s j ∧ s j + (js.get j).1 ≤ (js.get j).2.2 := by
      simpa only [List.getD_eq_get js _ j] using hw j j.isLt
    have finish (j : Fin js.length) : s j + (js.get j).1 ≤ D :=
      (window j).2.trans (Finset.le_sup (f := fun i => (js.get i).2.2) (Finset.mem_univ j))
    have sep (a b : Fin js.length) (hne : a ≠ b) :
        s a + (js.get a).1 ≤ s b ∨ s b + (js.get b).1 ≤ s a := by
      rcases lt_or_gt_of_ne hne with h | h
      · simpa only [List.getD_eq_get js _ a, List.getD_eq_get js _ b] using
          hsep a a.isLt b b.isLt h
      · simpa only [List.getD_eq_get js _ a, List.getD_eq_get js _ b] using
          (hsep b b.isLt a a.isLt h).symm
    refine ⟨(Fin.cons D s : Fin (js.length + 1) → ℕ), ⟨?_, ?_⟩, ?_, ?_⟩
    · refine Fin.cons_injective_iff.mpr ⟨?_, ?_⟩
      · rintro ⟨j, hj⟩
        have := finish j
        have := pos j
        omega
      · intro a b he
        by_contra hne
        have := sep a b hne
        have := pos a
        have := pos b
        omega
    · intro a b
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact fun h => (lt_irrefl _ h).elim
        | succ j => exact fun _ => finish j
      | succ i =>
        cases b using Fin.cases with
        | zero =>
          change D < s i → _
          have := finish i
          omega
        | succ j =>
          change s j < s i → s j + (js.get j).1 ≤ s i
          intro h
          have := sep j i (ne_of_apply_ne s h.ne)
          omega
    · intro t
      cases t using Fin.cases with
      | zero => exact Nat.zero_le _
      | succ j => exact (window j).1
    · refine (Finset.card_le_card (t := {(0 : Fin (js.length + 1))}) ?_).trans_eq
        (Finset.card_singleton _)
      intro t ht
      rw [Finset.mem_filter] at ht
      cases t using Fin.cases with
      | zero => exact Finset.mem_singleton_self _
      | succ j => exact (not_lt_of_ge (window j).2 ht.2).elim

-- Enumerate triples, emitting one bit precisely for triples with three distinct values.
private theorem polyTwoValues : PolyRaw (fun xs : List ℕ => decide (xs.toFinset.card ≤ 2)) := by
  let flag (a b c : ℕ) : List Bool :=
    if decide (a = b) || decide (a = c) || decide (b = c) then [] else [true]
  have h : PolyRaw (fun xs : List ℕ => xs.flatMap fun a => xs.flatMap fun b =>
      xs.flatMap (flag a b)) := by
    refine PolyRaw.listFlatMap PolyRaw.id ?_
    refine PolyRaw.listFlatMap PolyRaw.fst ?_
    refine PolyRaw.listFlatMap (PolyRaw.fst.comp PolyRaw.fst) ?_
    have ha : PolyRaw (fun p : ((List ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) :=
      (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd
    have hb : PolyRaw (fun p : ((List ℕ × ℕ) × ℕ) × ℕ => p.1.2) :=
      PolyRaw.fst.comp PolyRaw.snd
    have hc : PolyRaw (fun p : ((List ℕ × ℕ) × ℕ) × ℕ => p.2) := PolyRaw.snd
    exact PolyRaw.ite (PolyRaw.boolOp Bool.or
      (PolyRaw.boolOp Bool.or ((ha.pair hb).comp PolyRaw.natEq) ((ha.pair hc).comp PolyRaw.natEq))
      ((hb.pair hc).comp PolyRaw.natEq)) PolyRaw.nil (PolyRaw.const [true])
  refine (((h.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr fun xs => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff,
    ← Nat.not_lt, Finset.two_lt_card, List.mem_toFinset]
  simp [flag]

private def transform (js : ReleaseDeadlinesSchedulingInstance) :
    TardyTasksWithReleaseTimesInstance :=
  if decide ((js.map fun j => j.2.1).toFinset.card ≤ 2) &&
      decide ((js.map fun j => j.2.2).toFinset.card ≤ 2) then withDummy js else ([], 0)

private theorem polyTransform : PolyRaw transform := by
  have hr : PolyRaw (fun js : ReleaseDeadlinesSchedulingInstance => js.map fun j => j.2.1) :=
    PolyRaw.listMap (f := fun _ (j : ℕ × ℕ × ℕ) => j.2.1) PolyRaw.id
      ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst)
  have hd : PolyRaw (fun js : ReleaseDeadlinesSchedulingInstance => js.map fun j => j.2.2) :=
    PolyRaw.listMap (f := fun _ (j : ℕ × ℕ × ℕ) => j.2.2) PolyRaw.id
      ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd)
  exact PolyRaw.ite (PolyRaw.boolOp Bool.and (hr.comp polyTwoValues) (hd.comp polyTwoValues))
    (((PolyRaw.const (2, 0, 1)).cons PolyRaw.id).pair (PolyRaw.const 1)) (PolyRaw.const ([], 0))

private theorem twoValues_reduction : Cslib.Complexity.PolyManyOneRed
    sequencingWithReleaseTimesAndDeadlinesTwoValuesDec tardyTasksWithReleaseTimesDec := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  refine ⟨_, (PolyRaw.decodeElim hc hd polyTransform ([], 0)).comp polyEncode, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, sequencingWithReleaseTimesAndDeadlinesTwoValuesDec,
    tardyTasksWithReleaseTimesDec, bitDecode_bitEncode]
  cases bitDecode (α := ReleaseDeadlinesSchedulingInstance) x with
  | none => simp [WellFormed]
  | some js =>
    simp only [decide_eq_true_eq]
    simp only [Option.elim_some, transform, Bool.and_eq_true, decide_eq_true_eq,
      SequencingWithReleaseTimesAndDeadlinesTwoValues.WellFormed]
    split
    · rename_i ht
      have hw : WellFormed (withDummy js) ↔ ∀ j ∈ js, 0 < j.1 ∧ 0 < j.2.2 := by
        simp [WellFormed]
      rw [hw, and_assoc, and_iff_right ht]
      exact and_congr_right fun h => (withDummy_feasible js (fun j hj => (h j hj).1)).symm
    · rename_i ht
      simp [WellFormed, ht]

/-- **SAT reduces to SEQUENCING TO MINIMIZE TARDY TASKS WITH RELEASE TIMES.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS2], comment, and [SS1];
Lenstra, Rinnooy Kan, and Brucker (1977), Theorem 4(f). -/
public theorem satDec_polyManyOneRed_tardyTasksWithReleaseTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec tardyTasksWithReleaseTimesDec := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    (partitionDec_polyManyOneRed_sequencingWithReleaseTimesAndDeadlinesTwoValues.trans
      twoValues_reduction)

end MetaMathlibExt.Complexity.NPComplete.TardyTasksWithReleaseTimes
