/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Enum

/-!
# Two-processor multiprocessor-task open shop with maximum lateness

`multiprocessorTaskOpenShopTwoMachinesMaximumLateness_mem_NP` proves that `OMPT2||L_max` belongs
to NP. For each job the verifier reads a proposed upper bound on its completion time and a table
of start times, finish times and required processors, one entry per stage. It checks the bound
against the due date and the allowed lateness, and checks each entry against the stage and the
job's processing times. It uses list positions to distinguish tasks, even when their entries
agree. Tasks in the same job or sharing a processor must occupy disjoint intervals.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLateness

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeOpenShopTwoMachinesMaximumLateness
  (MultipurposeOpenShopTwoMachinesMaximumLatenessInstance Job Stage processingTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)

section Helpers

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

variable {A B : Type}

private abbrev Align (xs : List A) (ys : List B) (R : A → B → Prop) : Prop :=
  xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, R p.1 p.2

private abbrev Shop := MultipurposeOpenShopTwoMachinesMaximumLatenessInstance

/-- Start time, finish time and required processors. -/
private abbrev Task := ℕ × ℕ × List ℕ

/-- An upper bound on the job's completion time and its task table. -/
private abbrev Row := ℕ × List Task

private abbrev Table := List Row

private abbrev apart (t u : Task) : Prop :=
  t.2.1 ≤ t.1 ∨ u.2.1 ≤ u.1 ∨ t.2.1 ≤ u.1 ∨ u.2.1 ≤ t.1

private abbrev rowRule (μ : List (List ℕ)) (ps : List ℕ) (r : Row) : Prop :=
  Align μ r.2 (fun m t => m.toFinset = t.2.2.toFinset) ∧
  Align ps r.2 (fun p t => t.1 + p = t.2.1) ∧
  ∀ t ∈ r.2.zipIdx, t.1.2.1 ≤ r.1 ∧ ∀ u ∈ r.2.zipIdx, t.2 ≠ u.2 →
    t.1.2.2.toFinset ≠ u.1.2.2.toFinset ∧ apart t.1 u.1

private abbrev accepts (i : Shop) (rs : Table) : Prop :=
  0 < i.1.length ∧ (∀ m ∈ i.1, ∀ k ∈ m, k < 2) ∧ 0 < i.2.1.length ∧
  Align i.2.1 rs (rowRule i.1) ∧
  Align i.2.2.1 rs (fun d r => r.1 + i.2.2.2.2 ≤ d + i.2.2.2.1) ∧
  ∀ r ∈ rs.zipIdx, ∀ s ∈ rs.zipIdx, r.2 ≠ s.2 → ∀ t ∈ r.1.2, ∀ u ∈ s.1.2,
    (∃ k ∈ t.2.2, k ∈ u.2.2) → apart t u

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyAccepts : PolyRaw (fun p : Shop × Table => decide (accepts p.1 p.2)) := by
  have imp (p q : Prop) [dp : Decidable p] [dq : Decidable q] :
      decide (p → q) = (!decide p || decide q) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      imp_iff_not_or]
  have sets (xs ys : List ℕ) : decide (xs.toFinset = ys.toFinset) =
      (xs.all (fun k => decide (k ∈ ys)) && ys.all (fun k => decide (k ∈ xs))) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, Finset.Subset.antisymm_iff,
      Finset.subset_iff, List.mem_toFinset]
  simp only [accepts, rowRule, Align, apart, ne_eq,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_or, Bool.decide_and,
    decide_not, imp, sets]
  fun_prop

private theorem alignOfFn {n : ℕ} {xs : List A} {ys : Fin n → B} {R : A → B → Prop}
    (h : xs.length = n) :
    Align xs (List.ofFn ys) R ↔ ∀ j : Fin n, R (xs.get ⟨j, by omega⟩) (ys j) := by
  subst n
  simp only [Align, List.length_ofFn, true_and, List.forall_mem_iff_getElem, List.getElem_zip,
    List.getElem_ofFn, List.length_zip, min_self, Fin.forall_iff, List.get_eq_getElem]

private theorem expand {n : ℕ} {xs : List A} (h : xs.length = n) :
    ∃ f : Fin n → A, xs = List.ofFn f := by
  subst n
  exact ⟨xs.get, (List.ofFn_get xs).symm⟩

private theorem apartIff {a b c d : ℕ} :
    (b ≤ a ∨ d ≤ c ∨ b ≤ c ∨ d ≤ a) ↔ Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
  simp only [Finset.disjoint_left, Finset.mem_Ico]
  constructor
  · intro h x hx hy
    omega
  · intro h
    have := @h (max a c)
    omega

private theorem stageUnique (μ : List (List ℕ)) :
    (μ.map List.toFinset).Nodup ↔ Function.Injective (fun j => (μ.get j).toFinset) := by
  rw [← List.ofFn_getElem_eq_map, List.nodup_ofFn]
  rfl

private theorem jobAlign {i : Shop} {j : Job i} {t : Stage i → Task}
    (hl : (i.2.1.get j).length = i.1.length) :
    Align (i.2.1.get j) (List.ofFn t) (fun p u => u.1 + p = u.2.1) ↔
      ∀ s, (t s).1 + processingTime i j s = (t s).2.1 := by
  rw [alignOfFn hl]
  apply forall_congr'
  intro s
  rw [← List.getD_eq_get _ 0]
  rfl

private theorem sound {i : Shop} {rs : Table} (h : accepts i rs) :
    WellFormed i ∧ MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessFeasible i := by
  obtain ⟨hμ, hk, hn, ha, hd, hc⟩ := h
  obtain ⟨r, rfl⟩ := expand ha.1.symm
  have hr : ∀ j : Job i, rowRule i.1 (i.2.1.get j) (r j) := (alignOfFn rfl).mp ha
  have hdl : i.2.2.1.length = i.2.1.length := hd.1.trans (List.length_ofFn)
  have hdue := (alignOfFn hdl).mp hd
  have hlen (j : Job i) : (i.2.1.get j).length = i.1.length :=
    (hr j).2.1.1.trans (hr j).1.1.symm
  choose t ht using fun j : Job i => expand (hr j).1.1.symm
  have rows (j : Job i) :
      (∀ s, (i.1.get s).toFinset = (t j s).2.2.toFinset) ∧
      (∀ s, (t j s).1 + processingTime i j s = (t j s).2.1) ∧
      ∀ s, (t j s).2.1 ≤ (r j).1 ∧ ∀ u, s ≠ u →
        (t j s).2.2.toFinset ≠ (t j u).2.2.toFinset ∧ apart (t j s) (t j u) := by
    have hh := hr j
    unfold rowRule at hh
    rw [ht j] at hh
    refine ⟨(alignOfFn rfl).mp hh.1, (jobAlign (hlen j)).mp hh.2.1, ?_⟩
    simpa only [List.forall_mem_zipIdx', List.getElem_ofFn, List.length_ofFn, Fin.forall_iff,
      ne_eq, Fin.mk.injEq] using hh.2.2
  have localOk (j : Job i) (s u : Stage i) (hne : s ≠ u) := ((rows j).2.2 s).2 u hne
  refine ⟨⟨⟨List.ne_nil_of_length_pos hμ, hk, (stageUnique _).mpr ?_⟩,
    List.ne_nil_of_length_pos hn, ?_, hdl⟩, fun j s => (t j s).1, ⟨?_, ?_⟩, ?_⟩
  · intro s u he
    by_contra hne
    let j : Job i := ⟨0, hn⟩
    apply (localOk j s u hne).1
    exact ((rows j).1 s).symm.trans (he.trans ((rows j).1 u))
  · intro ps hp
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    exact hlen j
  · intro j s u hne
    rw [(rows j).2.1 s, (rows j).2.1 u]
    exact apartIff.mp (localOk j s u hne).2
  · rintro j s l u hne ⟨k, hks, hku⟩
    rw [(rows j).2.1 s, (rows l).2.1 u]
    apply apartIff.mp
    by_cases he : j = l
    · subst l
      exact (localOk j s u (fun h => hne (by rw [h]))).2
    simp only [List.forall_mem_zipIdx', List.getElem_ofFn, List.length_ofFn] at hc
    have hcross := hc j j.isLt l l.isLt (fun h => he (Fin.ext h))
    rw [ht j, ht l] at hcross
    apply hcross _ (List.mem_ofFn.mpr ⟨s, rfl⟩) _ (List.mem_ofFn.mpr ⟨u, rfl⟩)
    refine ⟨k, ?_, ?_⟩
    · simpa only [← List.mem_toFinset, ← (rows j).1 s] using hks
    · simpa only [← List.mem_toFinset, ← (rows l).1 u] using hku
  · intro j
    have hC : completionTime (processingTime i) (fun j s => (t j s).1) j ≤ (r j).1 := by
      apply Finset.sup_le
      intro s _
      exact ((rows j).2.1 s).le.trans ((rows j).2.2 s).1
    have hj := hdue j
    rw [← List.getD_eq_get _ 0] at hj
    exact (Nat.add_le_add_right hC _).trans hj

/-- The task table entry of job `j` in stage `s` under start times `σ`. -/
private def taskOf (i : Shop) (σ : Job i → Stage i → ℕ) (j : Job i) (s : Stage i) : Task :=
  (σ j s, σ j s + processingTime i j s, i.1.get s)

/-- For an instance and a start time for each task, record each job's completion time and tasks. -/
private def cert (i : Shop) (σ : Job i → Stage i → ℕ) : Table :=
  List.ofFn fun j : Job i => (completionTime (processingTime i) σ j, List.ofFn (taskOf i σ j))

private theorem complete {i : Shop} (hw : WellFormed i) {σ : Job i → Stage i → ℕ}
    (hσ : IsMPTOpenShopSchedule i.1 (processingTime i) σ)
    (hL : ∀ j, completionTime (processingTime i) σ j + i.2.2.2.2 ≤
      i.2.2.1.getD j 0 + i.2.2.2.1) : accepts i (cert i σ) := by
  obtain ⟨⟨hne, hk, hnd⟩, hn, hlen, hd⟩ := hw
  have hC (j : Job i) (s : Stage i) :
      σ j s + processingTime i j s ≤ completionTime (processingTime i) σ j :=
    Finset.le_sup (f := fun s => σ j s + processingTime i j s) (Finset.mem_univ s)
  refine ⟨List.length_pos_of_ne_nil hne, hk, List.length_pos_of_ne_nil hn, ?_, ?_, ?_⟩
  · rw [cert, alignOfFn rfl]
    intro j
    refine ⟨(alignOfFn rfl).mpr fun s => rfl,
      (jobAlign (hlen _ (List.get_mem _ _))).mpr fun s => rfl, ?_⟩
    simp only [List.forall_mem_zipIdx', List.getElem_ofFn, List.length_ofFn]
    intro s hs
    refine ⟨hC j ⟨s, hs⟩, fun u hu hne => ?_⟩
    have hsu : (⟨s, hs⟩ : Stage i) ≠ ⟨u, hu⟩ := fun h => hne (congrArg Fin.val h)
    exact ⟨fun he => hsu ((stageUnique _).mp hnd he), apartIff.mpr (hσ.1 j _ _ hsu)⟩
  · rw [cert, alignOfFn hd]
    intro j
    rw [← List.getD_eq_get _ 0]
    exact hL j
  · simp only [cert, List.forall_mem_zipIdx', List.getElem_ofFn, List.length_ofFn]
    intro j hj l hl hne t ht u hu
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ht
    obtain ⟨s', rfl⟩ := List.mem_ofFn.mp hu
    rintro ⟨k, hk₁, hk₂⟩
    exact apartIff.mpr (hσ.2 ⟨j, hj⟩ s ⟨l, hl⟩ s'
      (fun h => hne (congrArg Fin.val (Prod.mk.inj h).1)) ⟨k, hk₁, hk₂⟩)

private theorem certLen {i : Shop} (σ : Job i → Stage i → ℕ)
    (hL : ∀ j, completionTime (processingTime i) σ j + i.2.2.2.2 ≤
      i.2.2.1.getD j 0 + i.2.2.2.1) :
    (bitEncode (cert i σ)).length ≤
      (let N := (bitEncode i).length; N * (2 * (2 * N + 1 + N * (10 * N + 5)) + 1)) := by
  set N := (bitEncode i).length with hN
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hN
  have hn : i.2.1.length ≤ N := (length_le_length_bitEncode i.2.1).trans (by omega)
  have hr : i.1.length ≤ N := (length_le_length_bitEncode i.1).trans (by omega)
  -- The lateness inequality bounds every time in the constructed row by dⱼ + y⁺.
  have hC (j : Job i) : (completionTime (processingTime i) σ j).size ≤ N := by
    have hd := PolyRaw.length_encode_getD_le i.2.2.1 j 0
    have ha := PolyRaw.length_encode_add_le (i.2.2.1.getD j 0) i.2.2.2.1
    simp only [BinaryNatEncoding.length_bitEncode, Nat.size_zero] at hd ha
    exact (Nat.size_le_size ((Nat.le_add_right _ _).trans (hL j))).trans (by omega)
  have htask (j : Job i) (s : Stage i) : (bitEncode (taskOf i σ j s)).length ≤ 5 * N + 2 := by
    have hfinish : σ j s + processingTime i j s ≤ completionTime (processingTime i) σ j :=
      Finset.le_sup (f := fun s => σ j s + processingTime i j s) (Finset.mem_univ s)
    have hf := (Nat.size_le_size hfinish).trans (hC j)
    have hs := (Nat.size_le_size (Nat.le_add_right _ _)).trans hf
    have hμ := PolyRaw.length_encode_mem_le (List.get_mem i.1 s)
    simp only [taskOf, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  apply le_trans (length_bitEncode_list_le (m := 2 * N + 1 + N * (10 * N + 5)) ?_)
  · rw [cert, List.length_ofFn]
    exact Nat.mul_le_mul_right _ hn
  intro r hr'
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr'
  have hts := length_bitEncode_list_le (l := List.ofFn (taskOf i σ j)) (m := 5 * N + 2) (by
    intro t ht
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ht
    exact htask j s)
  rw [List.length_ofFn] at hts
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hC j)) 1)
    (hts.trans (Nat.mul_le_mul hr (by omega)))

open Polynomial in
private theorem memNP :
    multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (α := Shop) (β := Table)
    (P := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessFeasible i)
    ?_ ?_ ?_ ?_ (fun x => ?_) polyAccepts (fun _ _ h => sound (of_decide_eq_true h))
    (X * (C 2 * (C 2 * X + 1 + X * (C 10 * X + C 5)) + 1)) ?_
  · repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  · repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  · repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  · repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  · cases hx : bitDecode (α := Shop) x <;>
      simp [multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec, hx]
  · rintro i ⟨hw, σ, hσ, hL⟩
    exact ⟨cert i σ, decide_eq_true (complete hw hσ hL), by simpa using certLen σ hL⟩

end Helpers

/-- **`OMPT2||L_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopTwoMachinesMaximumLateness_mem_NP :
    multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec ∈ Cslib.Complexity.NP
    := memNP

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLateness
