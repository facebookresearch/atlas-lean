/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCostsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to sequencing with deadlines and changeover costs

`satDec_polyManyOneRed_sequencingWithDeadlinesAndChangeoverCosts` uses a separator
job to turn a partition constraint into a deadline and a changeover budget.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts

open BitstringEncoding ComplexityTheory Computability Finset
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap bitEncode_cons)
open PolynomialEncoding.FrameLoop PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyDecode polyEncode)
open SequencingWithDeadlinesAndSetUpTimes (Task taskLength deadline compiler IsOneProcessorSchedule)

section Helpers

private abbrev Job (n : ℕ) := Fin 2 ⊕ (Fin n ⊕ Fin n)
private abbrev Instance := SequencingWithDeadlinesAndChangeoverCostsInstance
private abbrev Row := ℕ × ℕ × ℕ

private def initialJob {n : ℕ} : Job n := .inl 0
private def gate {n : ℕ} : Job n := .inl 1
private def early {n : ℕ} (i : Fin n) : Job n := .inr (.inl i)
private def late {n : ℕ} (i : Fin n) : Job n := .inr (.inr i)

private def cut (n s : ℕ) := 1 + 2 * n + (n + 1) * s

private def lateLength (n a : ℕ) := (n + 1) * a + 1

private def earlyRow (n s i : ℕ) : Row := (1, cut n s, i + 2)

private def lateRow (n s i a : ℕ) : Row := (lateLength n a, 4 * cut n s, i + 2)

private def row {n : ℕ} (s : ℕ) (a : Fin n → ℕ) : Job n → Row
  | .inl k => if k = 0 then (1, 1, 0) else (cut n s, 2 * cut n s, 1)
  | .inr (.inl i) => earlyRow n s i
  | .inr (.inr i) => lateRow n s i (a i)

private def gadget {n : ℕ} (s : ℕ) (a : Fin n → ℕ) : Instance :=
  ((0 :: 0 :: List.ofFn a, (1, 1, 0) :: (cut n s, 2 * cut n s, 1) ::
    ((List.ofFn fun i => earlyRow n s (i : Fin n)) ++
      (List.ofFn fun i => lateRow n s i (a i)))), 3 * s)

private def jobEquiv {n : ℕ} (s : ℕ) (a : Fin n → ℕ) : Job n ≃ Task (gadget s a).1 :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans <|
    finSumFinEquiv.trans (finCongr (by simp [gadget, Nat.add_comm, Nat.add_left_comm]))

private theorem row_at {n : ℕ} (s : ℕ) (a : Fin n → ℕ) (j : Job n) :
    (gadget s a).1.2.get (jobEquiv s a j) = row s a j := by
  rcases j with k | (i | i)
  · fin_cases k <;> rfl
  · change ((1, 1, 0) :: (cut n s, 2 * cut n s, 1) ::
        ((List.ofFn fun i : Fin n => earlyRow n s i) ++
          (List.ofFn fun i : Fin n => lateRow n s i (a i))))[2 + (i : ℕ)]'(by
            simp only [List.length_cons, List.length_append, List.length_ofFn]
            have := i.isLt
            omega) = earlyRow n s i
    simp [Nat.add_comm 2, List.getElem_append_left, i.isLt]
  · change ((1, 1, 0) :: (cut n s, 2 * cut n s, 1) ::
        ((List.ofFn fun i : Fin n => earlyRow n s i) ++
          (List.ofFn fun i : Fin n => lateRow n s i (a i))))[2 + (n + (i : ℕ))] =
        lateRow n s i (a i)
    simp [Nat.add_comm 2, List.getElem_append_right]

private theorem gadget_wellFormed {n : ℕ} (s : ℕ) (a : Fin n → ℕ) :
    WellFormed (gadget s a) := by
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨i, rfl⟩ := (jobEquiv s a).surjective j
  rw [row_at]
  rcases i with k | (i | i)
  · fin_cases k <;> simp [row, gadget, cut]
  · simp [row, earlyRow, gadget, cut, i.isLt]
  · simp [row, lateRow, lateLength, gadget, cut, i.isLt]

private def cost {n : ℕ} (a : Fin n → ℕ) (j : Job n) : ℕ :=
  match j with
  | .inl _ => 0
  | .inr (.inl i) | .inr (.inr i) => a i

private theorem cost_at {n : ℕ} (s : ℕ) (a : Fin n → ℕ) (j : Job n) :
    changeoverCost (gadget s a) (row s a j).2.2 = cost a j := by
  rcases j with k | (i | i)
  · fin_cases k <;> rfl
  · change (0 :: 0 :: List.ofFn a).getD ((i : ℕ) + 2) 0 = a i
    simp [i.isLt]
  · change (0 :: 0 :: List.ofFn a).getD ((i : ℕ) + 2) 0 = a i
    simp [i.isLt]

variable {n : ℕ} (s : ℕ) (a : Fin n → ℕ)

private abbrev length (j : Job n) := (row s a j).1
private abbrev due (j : Job n) := (row s a j).2.1
private abbrev color (j : Job n) := (row s a j).2.2

private def Changes (σ : Job n → ℕ) (j : Job n) : Prop :=
  ∃ i, σ i < σ j ∧ (∀ k, ¬ (σ i < σ k ∧ σ k < σ j)) ∧ color s a i ≠ color s a j

open Classical in
private noncomputable def charge (σ : Job n → ℕ) (j : Job n) : ℕ :=
  if Changes s a σ j then cost a j else 0

private theorem feasible_iff :
    SequencingWithDeadlinesAndChangeoverCostsFeasible (gadget s a) ↔
      ∃ σ : Job n → ℕ, Function.Injective σ ∧
        (∀ i j, σ i < σ j → σ i + length s a i ≤ σ j) ∧
        (∀ j, σ j + length s a j ≤ due s a j) ∧ ∑ j, charge s a σ j ≤ 3 * s := by
  classical
  let e := jobEquiv s a
  have hcost (σ : Task (gadget s a).1 → ℕ) :
      totalChangeoverCost (gadget s a) σ = ∑ j, charge s a (σ ∘ e) j := by
    unfold totalChangeoverCost
    refine Fintype.sum_equiv e.symm _ _ ?_
    intro t
    obtain ⟨j, rfl⟩ := e.surjective t
    simp only [Equiv.symm_apply_apply]
    have h (k : Job n) : compiler (gadget s a).1 (e k) = color s a k :=
      congrArg (fun x : Row => x.2.2) (row_at s a k)
    have hc : (∃ t, ChangeoverBefore (gadget s a) σ t (e j)) ↔
        Changes s a (σ ∘ e) j := by
      constructor
      · rintro ⟨t, ht, hno, hc⟩
        obtain ⟨i, rfl⟩ := e.surjective t
        exact ⟨i, ht, fun k => hno (e k), by rwa [← h, ← h]⟩
      · rintro ⟨i, hi, hno, hc⟩
        refine ⟨e i, hi, ?_, by rwa [h, h]⟩
        intro t
        obtain ⟨k, rfl⟩ := e.surjective t
        exact hno k
    simp [charge, hc, h, cost_at]
  have hl (j : Job n) : taskLength (gadget s a).1 (e j) = length s a j :=
    congrArg Prod.fst (row_at s a j)
  have hd (j : Job n) : deadline (gadget s a).1 (e j) = due s a j :=
    congrArg (fun x : Row => x.2.1) (row_at s a j)
  constructor
  · rintro ⟨σ, ⟨hi, ho⟩, ht, hb⟩
    exact ⟨σ ∘ e, hi.comp e.injective, fun i j hij => by simpa [← hl] using ho _ _ hij,
      fun j => by simpa [← hl, ← hd] using ht (e j), (hcost σ) ▸ hb⟩
  · rintro ⟨σ, hi, ho, ht, hb⟩
    let τ := σ ∘ e.symm
    have he : τ ∘ e = σ := by ext j; simp [τ]
    refine ⟨τ, ⟨hi.comp e.symm.injective, ?_⟩, ?_, ?_⟩
    · intro t t'
      obtain ⟨j, rfl⟩ := e.surjective t
      obtain ⟨i, rfl⟩ := e.surjective t'
      simpa [τ, hl] using ho i j
    · intro t
      obtain ⟨j, rfl⟩ := e.surjective t
      simpa [τ, hl, hd] using ht j
    · rwa [hcost, he]

private theorem sum_jobs (f : Job n → ℕ) :
    ∑ j, f j = f initialJob + f gate + (∑ i, f (early i)) + ∑ i, f (late i) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_two, initialJob, gate, early, late, add_assoc]

private theorem positive_length (j : Job n) : 0 < length s a j := by
  rcases j with k | (i | i)
  · fin_cases k <;> simp [length, row, cut]
  · simp [length, row, earlyRow]
  · simp [length, row, lateRow, lateLength]

-- Every job starting before a given time uses a disjoint part of that prefix.
private theorem load_le {J : Type} (σ l : J → ℕ)
    (hi : Function.Injective σ) (hp : ∀ i j, σ i < σ j → σ i + l i ≤ σ j)
    (hl : ∀ i, 0 < l i) (t : ℕ) (A : Finset J)
    (ht : ∀ i ∈ A, σ i + l i ≤ t) : ∑ i ∈ A, l i ≤ t := by
  classical
  induction t using Nat.strong_induction_on generalizing A with
  | ind t ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨j, hj, hmax⟩ := exists_max_image A σ hA
      have h₁ := ht j hj
      have h₂ := hl j
      have h₃ := ih (σ j) (by omega) (A.erase j) (fun i hiA => by
        obtain ⟨hne, hm⟩ := mem_erase.mp hiA
        exact hp i j (lt_of_le_of_ne (hmax i hm) (fun he => hne (hi he))))
      rw [← sum_erase_add _ _ hj]
      omega
    · simp [not_nonempty_iff_eq_empty.mp hA]

private theorem changes_of_prior (σ : Job n → ℕ) (j : Job n)
    (hprior : ∃ i, σ i < σ j)
    (hbetween : ∀ i, σ i < σ j → color s a i = color s a j →
      ∃ k, σ i < σ k ∧ σ k < σ j) : Changes s a σ j := by
  classical
  obtain ⟨i, hi, hmax⟩ := exists_max_image (univ.filter (fun i => σ i < σ j)) σ
    (by
      obtain ⟨i, hi⟩ := hprior
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  have hlt : σ i < σ j := (mem_filter.mp hi).2
  have hno : ∀ k, ¬ (σ i < σ k ∧ σ k < σ j) := by
    intro k hk
    exact (not_lt_of_ge (hmax k (mem_filter.mpr ⟨mem_univ _, hk.2⟩))) hk.1
  exact ⟨i, hlt, hno, fun he => by
    obtain ⟨k, hk⟩ := hbetween i hlt he
    exact hno k hk⟩

private theorem color_early (i : Fin n) (j : Job n) :
    color s a j = color s a (early i) ↔ j = early i ∨ j = late i := by
  rcases j with k | (j | j)
  · fin_cases k <;> simp [color, row, early, late, earlyRow]
  · simp [color, row, early, late, earlyRow, Fin.ext_iff]
  · simp [color, row, early, late, earlyRow, lateRow, Fin.ext_iff]

private theorem color_late (i : Fin n) (j : Job n) :
    color s a j = color s a (late i) ↔ j = early i ∨ j = late i := by
  exact color_early s a i j

private theorem charge_of_change (σ : Job n → ℕ) (j : Job n) (h : Changes s a σ j) :
    charge s a σ j = cost a j := by simp [charge, h]

private theorem charge_of_no_change (σ : Job n → ℕ) (j : Job n) (h : ¬Changes s a σ j) :
    charge s a σ j = 0 := by simp [charge, h]

private theorem charge_le_cost (σ : Job n → ℕ) (j : Job n) :
    charge s a σ j ≤ cost a j := by
  by_cases h : Changes s a σ j <;> simp [charge, h]

private theorem charge_special (σ : Job n → ℕ) (k : Fin 2) :
    charge s a σ (.inl k) = 0 := by simp [charge, cost]

private theorem gate_load (P : Job n → Prop) [DecidablePred P] (S : Finset (Fin n))
    (h₀ : P initialJob) (hg : ¬P gate) (he : ∀ i, P (early i))
    (hl : ∀ i, P (late i) ↔ i ∈ S) :
    (∑ j ∈ univ.filter P, length s a j) = 1 + n + ∑ i ∈ S, lateLength n (a i) := by
  have hlate (i : Fin n) :
      (if P (late i) then length s a (late i) else 0) =
        if i ∈ S then lateLength n (a i) else 0 := by
    by_cases h : i ∈ S
    · rw [ite_eq_left h, ite_eq_left ((hl i).mpr h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (mt (hl i).mp h)]
  rw [sum_filter, sum_jobs]
  simp only [ite_eq_left h₀, ite_eq_right hg, ite_eq_left (he _), hlate]
  change 1 + 0 + (∑ _ : Fin n, 1) +
      (∑ i : Fin n, if i ∈ S then lateLength n (a i) else 0) = _
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp

private theorem sum_complement (S : Finset (Fin n)) :
    (∑ i ∈ S, a i) + ∑ i ∈ Sᶜ, a i = ∑ i, a i := by
  classical
  exact sum_add_sum_compl S a

private theorem gadget_necessary (htotal : ∑ i, a i = 2 * s) :
    SequencingWithDeadlinesAndChangeoverCostsFeasible (gadget s a) →
      ∃ S : Finset (Fin n), ∑ i ∈ S, a i = s := by
  classical
  rintro h
  obtain ⟨σ, hinj, hsep, hdue, hbudget⟩ := (feasible_iff s a).mp h
  have hfirst : ∀ j, j ≠ initialJob → σ initialJob < σ j := by
    intro j hj
    have h := hdue initialJob
    change σ initialJob + 1 ≤ 1 at h
    exact lt_of_le_of_ne (by omega) (fun he => hj (hinj he.symm))
  have hgate : σ gate ≤ cut n s := by
    have h := hdue gate
    change σ gate + cut n s ≤ 2 * cut n s at h
    omega
  have hearly (i : Fin n) : σ (early i) < σ gate := by
    have h := hdue (early i)
    change σ (early i) + 1 ≤ cut n s at h
    by_contra! hn
    have hne : σ gate ≠ σ (early i) := fun he => by
      have := hinj he
      simp [gate, early] at this
    have h' := hsep gate (early i) (lt_of_le_of_ne hn hne)
    change σ gate + cut n s ≤ σ (early i) at h'
    omega
  let S := univ.filter (fun i => σ gate < σ (late i))
  have hbefore (i : Fin n) : σ (late i) < σ gate ↔ i ∈ Sᶜ := by
    have hne : σ (late i) ≠ σ gate := fun he => by
      have := hinj he
      simp [gate, late] at this
    simp [S]
    omega
  refine ⟨S, ?_⟩
  have hload := load_le σ (length s a) hinj hsep (positive_length s a) (σ gate)
    (univ.filter (fun j => σ j < σ gate)) (fun j hj => hsep j gate (mem_filter.mp hj).2)
  have hsum : 1 + n + (∑ i ∈ Sᶜ, lateLength n (a i)) ≤ cut n s := by
    have hfg := hfirst (gate (n := n)) (by simp [gate, initialJob])
    rw [gate_load s a (fun j => σ j < σ gate) Sᶜ hfg (lt_irrefl _) hearly hbefore] at hload
    exact hload.trans hgate
  have hweight : (n + 1) * (∑ i ∈ Sᶜ, a i) ≤ ∑ i ∈ Sᶜ, lateLength n (a i) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => Nat.le_succ _
  have hsmall : (∑ i ∈ Sᶜ, a i) ≤ s := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (n + 1) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm
    unfold cut at hsum
    omega
  have hcharge (i : Fin n) :
      a i + (if i ∈ S then a i else 0) ≤ charge s a σ (early i) + charge s a σ (late i) := by
    have hE (h : σ (early i) ≤ σ (late i)) : Changes s a σ (early i) := by
      apply changes_of_prior s a σ _ ⟨initialJob, hfirst _ (by simp [initialJob, early])⟩
      intro j hj hc
      rcases (color_early s a i j).mp hc with rfl | rfl <;> omega
    have hL (h : σ (late i) ≤ σ (early i)) : Changes s a σ (late i) := by
      apply changes_of_prior s a σ _ ⟨initialJob, hfirst _ (by simp [initialJob, late])⟩
      intro j hj hc
      rcases (color_late s a i j).mp hc with rfl | rfl <;> omega
    by_cases hi : i ∈ S
    · have hg : σ gate < σ (late i) := (mem_filter.mp hi).2
      have hc : Changes s a σ (late i) := by
        apply changes_of_prior s a σ _ ⟨gate, hg⟩
        intro j hj hc
        rcases (color_late s a i j).mp hc with rfl | rfl
        · exact ⟨gate, hearly i, hg⟩
        · omega
      rw [ite_eq_left hi, charge_of_change s a σ _ hc,
        charge_of_change s a σ _ (hE ((hearly i).le.trans hg.le))]
      rfl
    · rw [ite_eq_right hi, add_zero]
      rcases le_total (σ (early i)) (σ (late i)) with h | h
      · rw [charge_of_change s a σ _ (hE h)]
        exact Nat.le_add_right _ _
      · rw [charge_of_change s a σ _ (hL h)]
        exact Nat.le_add_left _ _
  have hcost := sum_le_sum (s := univ) (fun i _ => hcharge i)
  simp only [sum_add_distrib, htotal, ← sum_filter, filter_mem_eq_inter, univ_inter] at hcost
  rw [sum_jobs] at hbudget
  have h₀ : charge s a σ initialJob = 0 := charge_special s a σ 0
  have hg : charge s a σ gate = 0 := charge_special s a σ 1
  rw [h₀, hg] at hbudget
  have hcomp := sum_complement a S
  omega

open Classical in
private noncomputable def rank (S : Finset (Fin n)) : Job n → ℕ
  | .inl k => if k = 0 then 0 else 2 * n + 1
  | .inr (.inl i) => 2 * i + 1
  | .inr (.inr i) => if i ∈ S then 2 * n + 2 + i else 2 * i + 2

private theorem rank_injective (S : Finset (Fin n)) : Function.Injective (rank S) := by
  classical
  rintro (k | (i | i)) (l | (j | j)) h
  all_goals
    try fin_cases k
    all_goals try fin_cases l
    all_goals simp_all [rank, Fin.ext_iff]
    all_goals try have hi := i.isLt
    all_goals try have hj := j.isLt
    all_goals (try split at h) <;> (try split at h) <;> omega

private theorem prefix_le {J : Type} [Fintype J] (r l : J → ℕ)
    (hr : Function.Injective r) (i : J) :
    (∑ j ∈ univ.filter (fun j => r j < r i), l j) + l i =
      ∑ j ∈ univ.filter (fun j => r j ≤ r i), l j := by
  classical
  have h : univ.filter (fun j => r j ≤ r i) =
      insert i (univ.filter (fun j => r j < r i)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    rw [le_iff_lt_or_eq, hr.eq_iff, or_comm]
  rw [h, sum_insert (by simp), add_comm]

private theorem gadget_sufficient (htotal : ∑ i, a i = 2 * s) (S : Finset (Fin n))
    (hS : ∑ i ∈ S, a i = s) :
    SequencingWithDeadlinesAndChangeoverCostsFeasible (gadget s a) := by
  classical
  let r := rank S
  let σ (j : Job n) := ∑ k ∈ univ.filter (fun k => r k < r j), length s a k
  have hprefix (j : Job n) : σ j + length s a j =
      ∑ k ∈ univ.filter (fun k => r k ≤ r j), length s a k :=
    prefix_le r (length s a) (rank_injective S) j
  have hsep {i j : Job n} (h : r i < r j) : σ i + length s a i ≤ σ j := by
    rw [hprefix]
    apply sum_le_sum_of_subset
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans_lt h⟩
  have horder {i j : Job n} : σ i < σ j ↔ r i < r j := by
    constructor
    · intro h
      by_contra! hn
      rcases lt_or_eq_of_le hn with hn | hn
      · have := hsep hn
        omega
      · cases (rank_injective S hn)
        omega
    · intro h
      have := hsep h
      have := positive_length s a i
      omega
  have hcomp : ∑ i ∈ Sᶜ, a i = s := by
    have := sum_complement a S
    omega
  have hinit : r initialJob < r gate := by
    change 0 < 2 * n + 1
    omega
  have hearly (i : Fin n) : r (early i) < r gate := by
    change 2 * (i : ℕ) + 1 < 2 * n + 1
    have := i.isLt
    omega
  have hlate (i : Fin n) : r (late i) < r gate ↔ i ∈ Sᶜ := by
    have hi := i.isLt
    by_cases h : i ∈ S
    · change (if i ∈ S then 2 * n + 2 + (i : ℕ) else 2 * (i : ℕ) + 2) <
        2 * n + 1 ↔ i ∈ Sᶜ
      have hn : ¬ 2 * n + 2 + (i : ℕ) < 2 * n + 1 := by omega
      simp [h, hn]
    · change (if i ∈ S then 2 * n + 2 + (i : ℕ) else 2 * (i : ℕ) + 2) <
        2 * n + 1 ↔ i ∈ Sᶜ
      have h' : 2 * (i : ℕ) + 2 < 2 * n + 1 := by omega
      simp [h, h']
  have hgate : σ gate ≤ cut n s := by
    have hlen : (∑ i ∈ Sᶜ, lateLength n (a i)) ≤ (n + 1) * s + n := by
      simp only [lateLength, sum_add_distrib, ← mul_sum, hcomp, sum_const, nsmul_eq_mul,
        mul_one, Nat.add_le_add_iff_left]
      simpa using card_le_univ Sᶜ
    have he : σ gate = 1 + n + ∑ i ∈ Sᶜ, lateLength n (a i) :=
      gate_load s a _ Sᶜ hinit (lt_irrefl _) hearly hlate
    rw [he]
    unfold cut
    omega
  have htotalTime : (∑ j, length s a j) ≤ 4 * cut n s := by
    rw [sum_jobs]
    change 1 + cut n s + (∑ _ : Fin n, 1) + (∑ i : Fin n, lateLength n (a i)) ≤ _
    simp only [lateLength, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      sum_add_distrib, ← mul_sum, htotal, cut]
    rw [Nat.mul_left_comm (n + 1) 2 s]
    omega
  apply (feasible_iff s a).mpr
  refine ⟨σ, ?_, fun i j h => hsep (horder.mp h), ?_, ?_⟩
  · intro i j h
    apply rank_injective S
    rcases lt_trichotomy (r i) (r j) with hh | hh | hh
    · exact (ne_of_lt (horder.mpr hh) h).elim
    · exact hh
    · exact (ne_of_gt (horder.mpr hh) h).elim
  · intro j
    rcases j with k | (i | i)
    · fin_cases k
      · change σ initialJob + 1 ≤ 1
        have hzero : r initialJob = 0 := rfl
        simp [σ, hzero]
      · change σ gate + cut n s ≤ 2 * cut n s
        omega
    · change σ (early i) + 1 ≤ cut n s
      exact (hsep (hearly i)).trans hgate
    · change σ (late i) + lateLength n (a i) ≤ 4 * cut n s
      rw [← show length s a (late i) = lateLength n (a i) from rfl, hprefix]
      exact (sum_le_sum_of_subset (subset_univ _)).trans htotalTime
  · have hb (i : Fin n) :
        charge s a σ (late i) ≤ if i ∈ S then a i else 0 := by
      by_cases h : i ∈ S
      · rw [ite_eq_left h]
        exact charge_le_cost s a σ (late i)
      · have he : r (early i) + 1 = r (late i) := by simp [r, rank, early, late, h]
        have hn : ¬ Changes s a σ (late i) := by
          rintro ⟨j, hj, hno, hc⟩
          have hlt := horder.mp hj
          rcases lt_or_eq_of_le (show r j ≤ r (early i) by omega) with hlt' | heq
          · exact hno (early i) ⟨horder.mpr hlt', horder.mpr (by omega)⟩
          · have hje := rank_injective S heq
            subst j
            exact hc rfl
        rw [ite_eq_right h, charge_of_no_change s a σ _ hn]
    have ha (i : Fin n) : charge s a σ (early i) ≤ a i :=
      charge_le_cost s a σ (early i)
    have h₁ := sum_le_sum (s := univ) (fun i _ => ha i)
    have h₂ := sum_le_sum (s := univ) (fun i _ => hb i)
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, hS] at h₂
    rw [htotal] at h₁
    have h₀ : charge s a σ initialJob = 0 := charge_special s a σ 0
    have hg : charge s a σ gate = 0 := charge_special s a σ 1
    rw [sum_jobs, h₀, hg]
    omega

private abbrev Bits := List Bool

private def sizeWord (x : Bits) : Bits := marks [false] (afterFrame x)

private def size (x : Bits) := (sizeWord x).length

private def totalHalf (x : Bits) := decodeNat (firstFrame x)

private def weight (x : Bits) (i : ℕ) := decodeNat (frameAt (encodeNat i) (afterFrame x))

private theorem polySizeWord : IsPolyTime sizeWord :=
  polyAfterFrame.comp (polyBlocks [] (fun _ => []) (fun _ => [false]))

private theorem polyLengthBinary {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun x => encodeNat (f x).length := by
  convert (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame using 2 with x
  simpa only [Function.comp_apply, List.append_nil] using
    (firstFrame_delimit (encodeNat (f x).length) []).symm

private theorem polyNumber {f g : Bits → ℕ}
    (hf : IsPolyTime fun x => encodeNat (f x)) (hg : IsPolyTime fun x => encodeNat (g x)) :
    (IsPolyTime fun x => encodeNat (f x + g x)) ∧
      (IsPolyTime fun x => encodeNat (f x * g x)) :=
  ⟨by simpa only [decode_encodeNat] using polyEncodeAdd hf hg,
    by simpa only [decode_encodeNat] using polyEncodeMul hf hg⟩

private theorem polyHalf : IsPolyTime fun x => encodeNat (totalHalf x) := by
  simpa only [totalHalf, decode_encodeNat, Nat.add_zero] using
    (polyEncodeAdd polyFirstFrame (polyConst (encodeNat 0)))

private theorem polyCut : IsPolyTime fun x => encodeNat (cut (size x) (totalHalf x)) := by
  have hn := polyLengthBinary polySizeWord
  have h₁ := polyConst (encodeNat 1)
  have h₂ := polyConst (encodeNat 2)
  exact (polyNumber (polyNumber h₁ (polyNumber h₂ hn).2).1
    (polyNumber (polyNumber hn h₁).1 polyHalf).2).1

private theorem row_bits (l d c : ℕ) :
    bitEncode ((l, d, c) : Row) =
      delimit (encodeNat l) ++ (delimit (encodeNat d) ++ encodeNat c) := rfl

private def emitRows (last : Bool) (x : Bits) : Bits :=
  (List.range (size x)).flatMap fun i => delimit (bitEncode
    (if last then lateRow (size x) (totalHalf x) i (weight x i)
      else earlyRow (size x) (totalHalf x) i))

private theorem polyRows (last : Bool) : IsPolyTime (emitRows last) := by
  have hn : IsPolyTime fun x => List.replicate (size x) false := by
    simpa [size, Function.comp_def] using polySizeWord.comp (polySize Polynomial.X)
  apply polyFlatMapRange hn
  have hi := polyLengthBinary polyFirstFrame
  have hc := polyAfterFrame.comp polyCut
  have hsize := polyAfterFrame.comp (polyLengthBinary polySizeWord)
  have hweight : IsPolyTime fun x => encodeNat (weight (afterFrame x) (firstFrame x).length) := by
    simpa only [weight, Nat.add_zero, decode_encodeNat, Function.comp_apply] using
      polyEncodeAdd (polyFrameAt hi (polyAfterFrame.comp polyAfterFrame))
        (polyConst (encodeNat 0))
  have h₁ := polyConst (encodeNat 1)
  have h₂ := polyConst (encodeNat 2)
  have h₄ := polyConst (encodeNat 4)
  have hcolor := (polyNumber hi h₂).1
  cases last
  · simpa only [Bool.false_eq_true, ite_false, earlyRow, row_bits, Function.comp_def] using
      (polyPack h₁ (polyPack hc hcolor)).comp polyDelimit
  · simpa only [ite_true, lateRow, lateLength, row_bits, size, Function.comp_def] using
      (polyPack (polyNumber (polyNumber (polyNumber hsize h₁).1 hweight).2 h₁).1
      (polyPack (polyNumber h₄ hc).2 hcolor)).comp polyDelimit

private def emit (x : Bits) : Bits :=
  delimit (delimit (false :: false :: afterFrame x) ++
    (delimit (bitEncode ((1, 1, 0) : Row)) ++
      delimit (bitEncode ((cut (size x) (totalHalf x), 2 * cut (size x) (totalHalf x), 1) : Row)) ++
      emitRows false x ++ emitRows true x)) ++ encodeNat (3 * totalHalf x)

private theorem polyEmit : IsPolyTime emit := by
  have h₁ := polyConst (encodeNat 1)
  have h₂ := polyConst (encodeNat 2)
  have h₃ := polyConst (encodeNat 3)
  have hgate : IsPolyTime fun x => delimit (bitEncode
      ((cut (size x) (totalHalf x), 2 * cut (size x) (totalHalf x), 1) : Row)) := by
    simpa only [row_bits, Function.comp_def] using
      (polyPack polyCut (polyPack (polyNumber h₂ polyCut).2 h₁)).comp polyDelimit
  exact polyPack (polyPack (polyAppend (polyConst [false, false]) polyAfterFrame)
    (polyAppend (polyAppend (polyAppend (polyConst (delimit (bitEncode ((1, 1, 0) : Row))))
      hgate) (polyRows false)) (polyRows true))) (polyNumber h₃ polyHalf).2

private theorem indices (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intros
    simp

private theorem encode_rows {n : ℕ} (f : ℕ → Row) :
    bitEncode (List.ofFn fun i : Fin n => f i) =
      (List.range n).flatMap fun i => delimit (bitEncode (f i)) := by
  rw [bitEncode_eq_flatMap, List.ofFn_eq_map, ← indices n]
  simp only [List.flatMap_map]

private theorem emit_encoded (ds : List ℕ) (s : ℕ) :
    emit (Cslib.Complexity.Karp.encodeSS ds s) = bitEncode (gadget s ds.get) := by
  let x := Cslib.Complexity.Karp.encodeSS ds s
  have hw : afterFrame x = bitEncode ds := by
    rw [show x = delimit (encodeNat s) ++ _ from rfl, afterFrame_delimit,
      bitEncode_eq_flatMap]
    rfl
  have ht : totalHalf x = s := by
    simp [x, totalHalf, Cslib.Complexity.Karp.encodeSS, decode_encodeNat]
  have hn : size x = ds.length := by
    unfold size sizeWord
    rw [hw]
    have henc : bitEncode ds = ((ds.map bitEncode).map delimit).flatten := rfl
    rw [henc, marks_frames]
    simp [List.flatten_replicate_singleton]
  have hi (i : ℕ) (h : i < ds.length) : weight x i = ds[i] := by
    have h' : decodeNat (encodeNat i) < ds.length := by simpa [decode_encodeNat] using h
    have he := frameAt_decode (bitDecode_bitEncode ds) h'
    unfold weight at *
    rw [hw]
    change some (decodeNat (frameAt (encodeNat i) (bitEncode ds))) = _ at he
    simpa only [decode_encodeNat, Option.some.injEq] using he
  have hE : emitRows false x =
      bitEncode (List.ofFn fun i : Fin ds.length => earlyRow ds.length s i) := by
    simp only [emitRows, hn, ht, encode_rows, Bool.false_eq_true, ite_false]
  have hL : emitRows true x =
      bitEncode (List.ofFn fun i : Fin ds.length => lateRow ds.length s i (ds[i]'i.isLt)) := by
    simp only [emitRows, hn, ht, ite_true, bitEncode_eq_flatMap, List.ofFn_eq_map, List.flatMap_map]
    rw [← indices ds.length, List.flatMap_map]
    apply List.flatMap_congr
    intro i hi'
    simp [hi i i.isLt]
  change emit x = _
  rw [emit, hw, hn, ht, hE, hL]
  have happ (xs ys : List Row) : bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
    simp [bitEncode_eq_flatMap, List.flatMap_append]
  change _ = delimit (delimit (bitEncode (0 :: 0 :: List.ofFn ds.get)) ++
    bitEncode ((gadget s ds.get).1.2)) ++ encodeNat (3 * s)
  simp only [gadget, bitEncode_cons, happ, List.ofFn_get, List.get_eq_getElem, List.append_assoc]
  rfl

private theorem partition_feasible_iff (as : List ℕ) :
    Partition.PartitionFeasible as ↔
      SequencingWithDeadlinesAndChangeoverCostsFeasible
        (gadget as.sum (as.map (· * 2)).get) := by
  let ds := as.map (· * 2)
  have htotal : ∑ i, ds.get i = 2 * as.sum := by
    change (∑ i : Fin ds.length, ds[i]) = _
    refine (Fin.sum_univ_getElem ds).trans ?_
    simpa [ds, Nat.mul_comm] using List.sum_map_mul_right as id 2
  rw [Partition.feasible_iff_doubled_sublist]
  change (∃ us : List ℕ, us.Sublist ds ∧ us.sum = as.sum) ↔ _
  have hm : (List.finRange ds.length).map ds.get = ds := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have hs := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange ds.length) ds.get as.sum
  rw [hm] at hs
  rw [hs]
  simp only [List.mem_finRange, implies_true, true_and]
  exact ⟨fun ⟨S, hS⟩ => gadget_sufficient _ _ htotal S hS,
    gadget_necessary _ _ htotal⟩

private def reduce (x : Bits) : Bits :=
  if (bitDecode (α := List ℕ) x).isSome then emit (Partition.reduceToSubsetSum x) else []

private theorem polyReduce : IsPolyTime reduce :=
  polyIte (polyDecodable_list polyDecodable_nat _ (polyDecode polyEncode))
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyEmit) (polyConst [])

private theorem partition_reduces :
    PolyManyOneRed Partition.partitionDec sequencingWithDeadlinesAndChangeoverCostsDec := by
  refine ⟨reduce, polyReduce, fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have hb : bitDecode (α := Instance) [] = none := rfl
    simp [reduce, hx, Partition.partitionDec, sequencingWithDeadlinesAndChangeoverCostsDec, hb]
  | some as =>
    have he : reduce x = bitEncode (gadget as.sum (as.map (· * 2)).get) := by
      simp [reduce, hx, Partition.reduceToSubsetSum, emit_encoded]
    apply Bool.eq_iff_iff.mpr
    simp only [Partition.partitionDec, hx, he, sequencingWithDeadlinesAndChangeoverCostsDec,
      bitDecode_bitEncode, decide_eq_true_eq, gadget_wellFormed, true_and]
    exact partition_feasible_iff as

end Helpers

/-- **SAT reduces to SEQUENCING WITH DEADLINES AND CHANGEOVER COSTS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS6], comment; Bruno and Downey
(1978). -/
public theorem satDec_polyManyOneRed_sequencingWithDeadlinesAndChangeoverCosts :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec sequencingWithDeadlinesAndChangeoverCostsDec
    := by
  exact PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    partition_reduces

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts
