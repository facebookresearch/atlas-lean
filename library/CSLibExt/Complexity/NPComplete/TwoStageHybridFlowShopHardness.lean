/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoStageHybridFlowShopDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.Partition
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.PartitionReductions
import CSLibExt.Computability.Complexity.Karp.SubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# SAT reduces to TWO-STAGE HYBRID FLOW SHOP

This module proves `satDec_polyManyOneRed_twoStageHybridFlowShop`: there is a polynomial-time
many-one reduction (`Cslib.Complexity.PolyManyOneRed`) from `Cslib.CookLevin.satDec` to
`twoStageHybridFlowShopDec`, factoring through `MetaMathlibExt.Complexity.NPComplete.Partition`.
In contrast to the `M = 2n + 1` scaling sketched in the `TwoStageHybridFlowShopDefs` docstring, the
reduction implemented here uses a constant stage-1 scaling factor of `8` and makespan bound
`4 * S + 2`, derived here.

## Sources

* J. N. D. Gupta, "Two-stage, hybrid flowshop scheduling problem", Journal of the Operational
  Research Society 39 (1988), 359-364, doi:10.1057/jors.1988.63 (the model) (not read; unverified).
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [SP12] PARTITION (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoStageHybridFlowShop

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.Partition
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### Numerical reduction from PARTITION -/

private def posEntries (as : List ℕ) : List ℕ :=
  as.filter fun a => decide (0 < a)

private def toJobs (xs : List ℕ) : List (ℕ × ℕ) :=
  xs.map fun x => (8 * x, 1)

private def toInst (as : List ℕ) : TwoStageHybridFlowShopInstance :=
  (toJobs (posEntries as), 4 * as.sum + 2)

private theorem posEntries_sum (as : List ℕ) : (posEntries as).sum = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    unfold posEntries at ih ⊢
    rw [List.filter_cons]
    by_cases ha : 0 < a
    · simp [ha, ih]
    · have ha0 : a = 0 := by omega
      subst ha0
      simp [ih]

private theorem toInst_wellFormed (as : List ℕ) : WellFormed (toInst as) := by
  intro job hjob
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hjob
  have hpos : 0 < x := of_decide_eq_true (List.mem_filter.mp hx).2
  exact ⟨by omega, by omega⟩

private theorem partitionFeasible_posEntries (as : List ℕ) :
    PartitionFeasible (posEntries as) ↔ PartitionFeasible as := by
  constructor
  · rintro ⟨s, hs, hsum⟩
    exact ⟨s, hs.trans List.filter_sublist, by rwa [posEntries_sum] at hsum⟩
  · rintro ⟨s, hs, hsum⟩
    exact ⟨posEntries s, hs.filter _, by rw [posEntries_sum, posEntries_sum, hsum]⟩

private theorem exists_assign_of_sublist :
    ∀ {s xs : List ℕ}, s.Sublist xs →
      ∃ μ : Fin xs.length → Fin 2,
        (∑ j ∈ Finset.univ.filter (fun j => μ j = 0), xs.get j) = s.sum
  | _, _, .slnil => ⟨Fin.elim0, by simp⟩
  | _, a :: l₂, .cons _ h => by
    obtain ⟨μ, hμ⟩ := exists_assign_of_sublist h
    refine ⟨Fin.cons 1 μ, ?_⟩
    rw [Finset.sum_filter]
    change (∑ j : Fin (l₂.length + 1),
      if (Fin.cons 1 μ : Fin (l₂.length + 1) → Fin 2) j = 0 then (a :: l₂).get j else 0) = _
    rw [Fin.sum_univ_succ]
    simpa [Finset.sum_filter] using hμ
  | _, a :: l₂, .cons_cons _ h => by
    obtain ⟨μ, hμ⟩ := exists_assign_of_sublist h
    refine ⟨Fin.cons 0 μ, ?_⟩
    rw [Finset.sum_filter]
    change (∑ j : Fin (l₂.length + 1),
      if (Fin.cons 0 μ : Fin (l₂.length + 1) → Fin 2) j = 0 then (a :: l₂).get j else 0) = _
    rw [Fin.sum_univ_succ]
    simpa [Finset.sum_filter] using hμ

private theorem exists_sublist_of_assign :
    ∀ (xs : List ℕ) (μ : Fin xs.length → Fin 2),
      ∃ s : List ℕ, s.Sublist xs ∧
        s.sum = ∑ j ∈ Finset.univ.filter (fun j => μ j = 0), xs.get j
  | [], _ => ⟨[], .slnil, by simp⟩
  | a :: xs, μ => by
    obtain ⟨s, hs, hsum⟩ := exists_sublist_of_assign xs (fun j => μ j.succ)
    by_cases h0 : μ 0 = 0
    · refine ⟨a :: s, hs.cons_cons a, ?_⟩
      rw [Finset.sum_filter]
      change (a :: s).sum = ∑ j : Fin (xs.length + 1),
        if μ j = 0 then (a :: xs).get j else 0
      rw [Fin.sum_univ_succ]
      simp only [h0, ↓reduceIte, List.get_eq_getElem, Fin.val_zero,
        List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, List.sum_cons]
      simpa [Finset.sum_filter] using congrArg (a + ·) hsum
    · refine ⟨s, hs.cons a, ?_⟩
      rw [Finset.sum_filter]
      change s.sum = ∑ j : Fin (xs.length + 1),
        if μ j = 0 then (a :: xs).get j else 0
      rw [Fin.sum_univ_succ]
      simp only [h0, ↓reduceIte, zero_add, List.get_eq_getElem, Fin.val_succ,
        List.getElem_cons_succ]
      simpa [Finset.sum_filter] using hsum

private theorem load_zero_add_load_one (xs : List ℕ) (μ : Fin xs.length → Fin 2) :
    (∑ j ∈ Finset.univ.filter (fun j => μ j = 0), xs.get j) +
      (∑ j ∈ Finset.univ.filter (fun j => μ j = 1), xs.get j) = xs.sum := by
  have hne : ∀ x : Fin 2, (x = 1) ↔ ¬ (x = 0) := by decide
  have hf : Finset.univ.filter (fun j => μ j = 1) =
      Finset.univ.filter (fun j => ¬ (μ j = 0)) := by
    ext j
    simp [hne]
  rw [hf, Finset.sum_filter_add_sum_filter_not]
  rw [← List.sum_ofFn, List.ofFn_get]

private theorem feasible_of_partition {xs : List ℕ} (hpos : ∀ x ∈ xs, 0 < x)
    (hpart : PartitionFeasible xs) :
    TwoStageHybridFlowShopFeasible (toJobs xs, 4 * xs.sum + 2) := by
  obtain ⟨s, hs, hsum⟩ := hpart
  obtain ⟨μ0, hμ0⟩ := exists_assign_of_sublist hs
  have htot := load_zero_add_load_one xs μ0
  have hload : ∀ m : Fin 2,
      2 * (∑ j ∈ Finset.univ.filter (fun j => μ0 j = m), xs.get j) = xs.sum := by
    intro m
    rcases (by omega : m.val = 0 ∨ m.val = 1) with hm | hm
    · have : m = 0 := Fin.ext hm
      subst this
      omega
    · have : m = 1 := Fin.ext hm
      subst this
      omega
  let e : Fin (toJobs xs).length ≃ Fin xs.length := finCongr (List.length_map ..)
  let μ : Fin (toJobs xs).length → Fin 2 := fun j => μ0 (e j)
  let pref : Fin (toJobs xs).length → ℕ := fun j =>
    ∑ i ∈ Finset.univ.filter (fun i => μ i = μ j ∧ i < j), xs.get (e i)
  let comp : Fin (toJobs xs).length → ℕ := fun j =>
    ∑ i ∈ Finset.univ.filter (fun i => μ i = μ j ∧ i ≤ j), xs.get (e i)
  have hcomp_eq : ∀ j, pref j + xs.get (e j) = comp j := by
    intro j
    have hmem : j ∉ Finset.univ.filter (fun i => μ i = μ j ∧ i < j) := by simp
    have hins : insert j (Finset.univ.filter (fun i => μ i = μ j ∧ i < j)) =
        Finset.univ.filter (fun i => μ i = μ j ∧ i ≤ j) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨hm, hlt⟩)
        · exact ⟨rfl, le_rfl⟩
        · exact ⟨hm, le_of_lt hlt⟩
      · rintro ⟨hm, hle⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hm, hlt⟩
    dsimp only [pref, comp]
    rw [add_comm, ← Finset.sum_insert (f := fun i => xs.get (e i)) hmem, hins]
  have hcomp_le_pref : ∀ {j k}, μ j = μ k → j < k → comp j ≤ pref k := by
    intro j k hm hlt
    apply Finset.sum_le_sum_of_subset
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1.trans hm, lt_of_le_of_lt hi.2 hlt⟩
  have hcomp_le_load : ∀ j, 2 * comp j ≤ xs.sum := by
    intro j
    have hsub : comp j ≤ ∑ i ∈ Finset.univ.filter (fun i => μ i = μ j), xs.get (e i) :=
      Finset.sum_le_sum_of_subset fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.1
    have hbij : (∑ i ∈ Finset.univ.filter (fun i => μ i = μ j), xs.get (e i)) =
        ∑ i ∈ Finset.univ.filter (fun i => μ0 i = μ j), xs.get i := by
      refine Finset.sum_bij (fun i _ => e i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h
        exact e.injective h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨e.symm i, by simp [μ, hi], e.apply_symm_apply i⟩
      · intro _ _
        rfl
    have := hload (μ j)
    omega
  have hget : ∀ j : Fin (toJobs xs).length, ((toJobs xs).get j) = (8 * xs.get (e j), 1) := by
    intro j
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp [toJobs, e]
    rfl
  refine ⟨μ, fun j => 8 * pref j, fun j => 8 * comp j + (μ j).val, ?_, ?_, ?_, ?_⟩
  · intro j k hne hm
    dsimp only
    rw [hget j, hget k]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      have := hcomp_eq j
      have := hcomp_le_pref hm hlt
      omega
    · right
      have := hcomp_eq k
      have := hcomp_le_pref hm.symm hgt
      omega
  · intro j k hne
    dsimp only
    rw [hget j, hget k]
    by_cases hm : μ j = μ k
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · left
        have h1 := hcomp_le_pref hm hlt
        have h2 := hcomp_eq k
        have h3 : 0 < xs.get (e k) := hpos _ (List.get_mem _ _)
        have h4 : (μ j).val < 2 := (μ j).isLt
        omega
      · right
        have h1 := hcomp_le_pref hm.symm hgt
        have h2 := hcomp_eq j
        have h3 : 0 < xs.get (e j) := hpos _ (List.get_mem _ _)
        have h4 : (μ k).val < 2 := (μ k).isLt
        omega
    · have hmj : (μ j).val < 2 := (μ j).isLt
      have hmk : (μ k).val < 2 := (μ k).isLt
      have hval : (μ j).val ≠ (μ k).val := fun h => hm (Fin.ext h)
      omega
  · intro j
    dsimp only
    rw [hget j]
    have := hcomp_eq j
    omega
  · intro j
    dsimp only
    rw [hget j]
    have := hcomp_le_load j
    have : (μ j).val < 2 := (μ j).isLt
    omega

private theorem partition_of_feasible (xs : List ℕ)
    (hfeas : TwoStageHybridFlowShopFeasible (toJobs xs, 4 * xs.sum + 2)) :
    PartitionFeasible xs := by
  obtain ⟨μ, s₁, s₂, h₁, _, hflow, hK⟩ := hfeas
  let e : Fin (toJobs xs).length ≃ Fin xs.length := finCongr (List.length_map ..)
  have hget : ∀ j : Fin (toJobs xs).length, ((toJobs xs).get j) = (8 * xs.get (e j), 1) := by
    intro j
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp [toJobs, e]
    rfl
  have hbound : ∀ m : Fin 2,
      8 * (∑ j ∈ Finset.univ.filter (fun j => μ j = m), xs.get (e j)) ≤ 4 * xs.sum + 1 := by
    intro m
    let A := Finset.univ.filter fun j : Fin (toJobs xs).length => μ j = m
    let slots : Fin (toJobs xs).length → Finset ℕ := fun j =>
      Finset.Ico (s₁ j) (s₁ j + ((toJobs xs).get j).1)
    have hdisj : (A : Set (Fin (toJobs xs).length)).PairwiseDisjoint slots := by
      intro j hj k hk hne
      simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
      have hsep := h₁ j k hne (hj.trans hk.symm)
      dsimp only at hsep
      refine Finset.disjoint_left.mpr fun t htj htk => ?_
      simp only [slots, Finset.mem_Ico] at htj htk
      omega
    have hsub : A.biUnion slots ⊆ Finset.range (4 * xs.sum + 1) := by
      intro t ht
      obtain ⟨j, _, htj⟩ := Finset.mem_biUnion.mp ht
      simp only [slots, Finset.mem_Ico] at htj
      have hf := hflow j
      have hk := hK j
      dsimp only at hf hk
      rw [hget j] at hf hk htj
      simp only [Finset.mem_range]
      omega
    have hcard : ∑ j ∈ A, ((toJobs xs).get j).1 ≤ 4 * xs.sum + 1 := by
      calc ∑ j ∈ A, ((toJobs xs).get j).1
          = ∑ j ∈ A, (slots j).card := by simp [slots]
        _ = (A.biUnion slots).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.range (4 * xs.sum + 1)).card := Finset.card_le_card hsub
        _ = 4 * xs.sum + 1 := Finset.card_range _
    have hsum : ∑ j ∈ A, ((toJobs xs).get j).1 = 8 * ∑ j ∈ A, xs.get (e j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hget j]
    exact hsum ▸ hcard
  let μ0 : Fin xs.length → Fin 2 := fun i => μ (e.symm i)
  have hbij : ∀ m : Fin 2,
      (∑ j ∈ Finset.univ.filter (fun j => μ j = m), xs.get (e j)) =
        ∑ i ∈ Finset.univ.filter (fun i => μ0 i = m), xs.get i := by
    intro m
    refine Finset.sum_bij (fun j _ => e j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [μ0] using hj
    · intro j₁ _ j₂ _ h
      exact e.injective h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨e.symm i, by simp [μ0] at hi; simp [hi], e.apply_symm_apply i⟩
    · intro _ _
      rfl
  have h0 := hbound 0
  have h1 := hbound 1
  rw [hbij 0] at h0
  rw [hbij 1] at h1
  have htot := load_zero_add_load_one xs μ0
  obtain ⟨s, hs, hsum⟩ := exists_sublist_of_assign xs μ0
  exact ⟨s, hs, by omega⟩

private theorem partitionFeasible_iff_toInst (as : List ℕ) :
    PartitionFeasible as ↔ TwoStageHybridFlowShopFeasible (toInst as) := by
  rw [← partitionFeasible_posEntries as, toInst, ← posEntries_sum as]
  exact ⟨feasible_of_partition fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2,
    partition_of_feasible (posEntries as)⟩

/-! ### Bit-level reduction -/

private def jobOpen : List Bool := [true, true, true, false, true, true, true, false]
private def jobClose : List Bool := [true, false, true, true, false]

private def jobStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, false => (0, [])
  | 0, true => (1, jobOpen)
  | 1, b => (2, [true, true, true, b])
  | 2, true => (1, [])
  | 2, false => (0, jobClose)

private def jobsScan : List Bool → List Bool :=
  scan jobStep (fun _ => []) 0

private def prependFT : List Bool → List Bool :=
  scan (fun q b => (true, if q then [b] else [false, true, b]))
    (fun q => if q then [] else [false, true]) false

private def toFlowShop (x : List Bool) : List Bool :=
  delimit (jobsScan (field false true (reduceToSubsetSum x)) ++ listRejectSuffix x) ++
    prependFT (field true false (reduceToSubsetSum x))

private theorem isPolyTime_toFlowShop : IsPolyTime toFlowShop := by
  have hr := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum
  have hjobs : IsPolyTime fun x => jobsScan (field false true (reduceToSubsetSum x)) :=
    (hr.comp (polyField false true)).comp (polyScan jobStep (fun _ => []) 0)
  have hfirst : IsPolyTime fun x =>
      delimit (jobsScan (field false true (reduceToSubsetSum x)) ++ listRejectSuffix x) :=
    (polyAppend hjobs polyListRejectSuffix).comp polyDelimit
  have hbound : IsPolyTime fun x => prependFT (field true false (reduceToSubsetSum x)) :=
    (hr.comp (polyField true false)).comp (polyScan _ _ false)
  exact polyAppend hfirst hbound

private theorem prependFT_eq (l : List Bool) : prependFT l = false :: true :: l := by
  have htrue : ∀ r : List Bool,
      scan (fun q b => (true, if q then [b] else [false, true, b]))
        (fun q => if q then [] else [false, true]) true r = r := by
    intro r
    induction r with
    | nil => rfl
    | cons b r ih => simp [scan, ih]
  cases l with
  | nil => rfl
  | cons b l => simpa [prependFT, scan] using htrue l

private theorem encodeNat_four_mul_add_two (s : ℕ) :
    Computability.encodeNat (4 * s + 2) = false :: true :: Computability.encodeNat s := by
  rw [TM2Recursive.encodeNat_eq_cons (by omega : 4 * s + 2 ≠ 0)]
  have h1 : (4 * s + 2) % 2 = 0 := by omega
  have h2 : (4 * s + 2) / 2 = 2 * s + 1 := by omega
  rw [h1, h2]
  rw [TM2Recursive.encodeNat_eq_cons (by omega : 2 * s + 1 ≠ 0)]
  have h3 : (2 * s + 1) % 2 = 1 := by omega
  have h4 : (2 * s + 1) / 2 = s := by omega
  simp [h3, h4]

private theorem encodeNat_eight_mul {a : ℕ} (ha : 0 < a) :
    Computability.encodeNat (8 * a) = false :: false :: Computability.encodeNat (a * 2) := by
  rw [TM2Recursive.encodeNat_eq_cons (by omega : 8 * a ≠ 0)]
  have h1 : (8 * a) % 2 = 0 := by omega
  have h2 : (8 * a) / 2 = 4 * a := by omega
  rw [h1, h2]
  rw [TM2Recursive.encodeNat_eq_cons (by omega : 4 * a ≠ 0)]
  have h3 : (4 * a) % 2 = 0 := by omega
  have h4 : (4 * a) / 2 = a * 2 := by omega
  simp [h3, h4]

private theorem delimit_delimit_append_true (p : List Bool) :
    delimit (delimit (false :: false :: p) ++ [true]) =
      jobOpen ++ (p.flatMap fun b => [true, true, true, b]) ++ jobClose := by
  have haux : ∀ q : List Bool,
      delimit (delimit q ++ [true]) = (q.flatMap fun b => [true, true, true, b]) ++ jobClose := by
    intro q
    induction q with
    | nil => rfl
    | cons b q ih =>
      simp only [delimit, List.cons_append, List.flatMap_cons, List.append_assoc, ih]
      rfl
  simpa [jobOpen, List.append_assoc] using haux (false :: false :: p)

private theorem jobsScan_marker (p r : List Bool) :
    scan jobStep (fun _ => []) 2 (delimit p ++ r) =
      (p.flatMap fun b => [true, true, true, b]) ++ jobClose ++ jobsScan r := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    simp only [delimit, List.cons_append, scan, jobStep, List.nil_append, List.flatMap_cons,
      List.append_assoc, ih]

private theorem jobsScan_frame (p r : List Bool) :
    jobsScan (delimit p ++ r) =
      (if p = [] then [] else delimit (delimit (false :: false :: p) ++ [true])) ++ jobsScan r := by
  cases p with
  | nil => rfl
  | cons b p =>
    rw [delimit_delimit_append_true]
    simp only [delimit, List.cons_append, jobsScan, scan, jobStep, reduceCtorEq, ↓reduceIte,
      jobsScan_marker, List.flatMap_cons, List.append_assoc]

private theorem jobsScan_list (as : List ℕ) :
    jobsScan ((as.map (· * 2)).flatMap fun n => delimit (Computability.encodeNat n)) =
      bitEncode (toJobs (posEntries as)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.flatMap_cons, jobsScan_frame, ih]
    by_cases ha : 0 < a
    · have hne : Computability.encodeNat (a * 2) ≠ [] := by
        rw [TM2Recursive.encodeNat_eq_cons (by omega)]
        simp
      have h1 : bitEncode (1 : ℕ) = [true] := by decide
      have hjob : delimit (delimit (false :: false :: Computability.encodeNat (a * 2)) ++ [true]) =
          delimit (bitEncode ((8 * a, 1) : ℕ × ℕ)) := by
        rw [← encodeNat_eight_mul ha]
        have hpair : bitEncode ((8 * a, 1) : ℕ × ℕ) =
            delimit (bitEncode (8 * a)) ++ bitEncode (1 : ℕ) := rfl
        rw [hpair, BinaryNatEncoding.bitEncode_nat, h1]
      have hpos : posEntries (a :: as) = a :: posEntries as := by
        simp [posEntries, ha]
      rw [ite_eq_right hne, hjob, hpos]
      rfl
    · have ha0 : a = 0 := by omega
      subst ha0
      have hpos : posEntries (0 :: as) = posEntries as := by
        simp [posEntries]
      rw [hpos]
      rfl

private theorem toFlowShop_of_bitDecode_some {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) :
    toFlowShop x = bitEncode (toInst as) := by
  have hblocks : (undelimitBlocks x).isSome = true := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
    cases hb : undelimitBlocks x with
    | none => simp [hb] at h
    | some _ => rfl
  have hrej : listRejectSuffix x = [] := by
    simp [listRejectSuffix, hblocks]
  have hred : reduceToSubsetSum x = Cslib.Complexity.Karp.encodeSS (as.map (· * 2)) as.sum := by
    simp [reduceToSubsetSum, h]
  rw [toFlowShop, hrej, List.append_nil, hred, Cslib.Complexity.Karp.encodeSS,
    field_delimit, field_delimit]
  simp only [↓reduceIte, Bool.false_eq_true, List.nil_append, List.append_nil,
    jobsScan_list, prependFT_eq, ← encodeNat_four_mul_add_two]
  rfl

private theorem toFlowShop_of_bitDecode_none {x : List Bool}
    (h : bitDecode (α := List ℕ) x = none) :
    bitDecode (α := TwoStageHybridFlowShopInstance) (toFlowShop x) = none := by
  have hblocks : undelimitBlocks x = none := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
    cases hb : undelimitBlocks x with
    | none => rfl
    | some _ => simp [hb] at h
  have hrej : listRejectSuffix x = [true] := by
    simp [listRejectSuffix, hblocks]
  have hred : reduceToSubsetSum x = Cslib.Complexity.Karp.noSS := by
    simp [reduceToSubsetSum, h]
  have hfield : field false true Cslib.Complexity.Karp.noSS = [] := by
    have hno : Cslib.Complexity.Karp.noSS = delimit (Computability.encodeNat 1) ++ [] := rfl
    rw [hno, field_delimit]
    rfl
  rw [toFlowShop, hrej, hred, hfield]
  change bitDecode (α := TwoStageHybridFlowShopInstance)
    (delimit [true] ++ prependFT (field true false Cslib.Complexity.Karp.noSS)) = none
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  rfl

private theorem toFlowShop_correct (x : List Bool) :
    partitionDec x = twoStageHybridFlowShopDec (toFlowShop x) := by
  classical
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    simp [partitionDec, twoStageHybridFlowShopDec, h, toFlowShop_of_bitDecode_none h]
  | some as =>
    rw [toFlowShop_of_bitDecode_some h]
    simp only [partitionDec, twoStageHybridFlowShopDec, h, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
      and_iff_right (toInst_wellFormed as)]
    exact partitionFeasible_iff_toInst as

/-- **SAT reduces to TWO-STAGE HYBRID FLOW SHOP.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Gupta (1988) (model); Garey and Johnson (1979), [SP12]
(reduction in the module docstring). -/
public theorem satDec_polyManyOneRed_twoStageHybridFlowShop :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoStageHybridFlowShopDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 Cslib.CookLevin.satDec
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨toFlowShop, isPolyTime_toFlowShop, toFlowShop_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoStageHybridFlowShop
