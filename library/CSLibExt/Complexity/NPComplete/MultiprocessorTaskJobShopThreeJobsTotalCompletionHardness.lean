/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Hardness of the three-job multiprocessor task job shop with total completion time
- SAT reduces to the decision problem with three machines and the sum of job completion times
as the objective.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletion

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible)
open MultiprocessorTaskJobShopThreeJobs (WellFormed)
open Finset

/-! ### Time intervals and three-job schedules -/

private abbrev Task := ℕ × List ℕ

private structure Row where
  size : ℕ
  task : ℕ → Task

private def Row.tasks (r : Row) : List Task := List.ofFn fun k : Fin r.size => r.task k

private def rows (r : Fin 3 → Row) (K : ℕ) : MPMJobShopInstance :=
  (3, List.ofFn fun j => (r j).tasks, K)

private def window (s p : ℕ) : Finset ℕ := Ico s (s + p)

private theorem window_card (s p : ℕ) : (window s p).card = p := by
  simp [window, Nat.card_Ico]

private theorem window_sep {s p t q : ℕ} (h : s + p ≤ t ∨ t + q ≤ s) :
    Disjoint (window s p) (window t q) := by
  rw [Finset.disjoint_left]
  simp only [window, mem_Ico]
  omega

private theorem sep_of_window {s p t q : ℕ} (h : Disjoint (window s p) (window t q))
    (hp : 0 < p) (hq : 0 < q) : s + p ≤ t ∨ t + q ≤ s := by
  by_contra! hn
  rw [Finset.disjoint_left] at h
  exact h (a := max s t) (by simp only [window, mem_Ico]; omega)
    (by simp only [window, mem_Ico]; omega)

private theorem window_zero (s : ℕ) : window s 0 = ∅ := by simp [window]

private def Chain (r : Row) (s : ℕ → ℕ) : Prop :=
  ∀ k < r.size, s k + (r.task k).1 ≤ s (k + 1)

private theorem Chain.monotone {r : Row} {s : ℕ → ℕ} (h : Chain r s) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ r.size) : s i ≤ s j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    by_cases he : i = j + 1
    · simp [he]
    · exact (ih (by omega) (by omega)).trans (by have := h j (by omega); omega)

private theorem Chain.finish_le {r : Row} {s : ℕ → ℕ} (h : Chain r s) {i j : ℕ}
    (hij : i < j) (hj : j ≤ r.size) : s i + (r.task i).1 ≤ s j :=
  (h i (by omega)).trans (h.monotone (by omega) hj)

private def Uses (r : Row) (s : ℕ → ℕ) (k : ℕ) : Finset ℕ := window (s k) (r.task k).1

private theorem Chain.disjoint {r : Row} {s : ℕ → ℕ} (h : Chain r s) {i j : ℕ}
    (hi : i < r.size) (hj : j < r.size) (hne : i ≠ j) : Disjoint (Uses r s i) (Uses r s j) := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact window_sep (Or.inl (h.finish_le hlt hj.le))
  · exact window_sep (Or.inr (h.finish_le hlt hi.le))

private def Separated (r r' : Row) (s t : ℕ → ℕ) : Prop :=
  ∀ i < r.size, ∀ j < r'.size, (∃ m ∈ (r.task i).2, m ∈ (r'.task j).2) →
    Disjoint (Uses r s i) (Uses r' t j)

private theorem Separated.symm {r r' : Row} {s t : ℕ → ℕ} (h : Separated r r' s t) :
    Separated r' r t s := fun j hj i hi ⟨m, hm, hm'⟩ => (h i hi j hj ⟨m, hm', hm⟩).symm

private theorem rows_len (r : Fin 3 → Row) (K : ℕ) : (rows r K).2.1.length = 3 := by
  simp [rows]

private def rowIndex {r : Fin 3 → Row} {K : ℕ} (j : Fin 3) : Fin (rows r K).2.1.length :=
  j.cast (rows_len r K).symm

private theorem row_get {r : Fin 3 → Row} {K : ℕ} (j : Fin 3) :
    (rows r K).2.1.get (rowIndex j) = (r j).tasks := by
  simp only [rows, rowIndex, List.get_ofFn]
  rfl

private theorem row_size {r : Fin 3 → Row} {K : ℕ} (j : Fin 3) :
    ((rows r K).2.1.get (rowIndex j)).length = (r j).size := by
  rw [row_get]
  simp [Row.tasks]

private def op {r : Fin 3 → Row} {K : ℕ} (j : Fin 3) (k : ℕ) (hk : k < (r j).size) :
    Operation (rows r K) :=
  ⟨rowIndex j, ⟨k, hk.trans_le (row_size j).symm.le⟩⟩

private theorem get_op {r : Fin 3 → Row} {K : ℕ} (j : Fin 3) {k : ℕ} (hk : k < (r j).size) :
    let o : Operation (rows r K) := op j k hk
    ((rows r K).2.1.get o.1).get o.2 = (r j).task k := by
  have hs : k < ((rows r K).2.1.get (rowIndex j)).length := by rwa [row_size]
  change ((rows r K).2.1.get (rowIndex j))[k]'hs = _
  simp only [rows, rowIndex, List.get_ofFn, Row.tasks, List.getElem_ofFn]
  rfl

private theorem op_length {r : Fin 3 → Row} {K : ℕ} (j : Fin 3) {k : ℕ} (hk : k < (r j).size) :
    opLength (rows r K) (op j k hk) = ((r j).task k).1 :=
  congrArg Prod.fst (get_op (K := K) j hk)

private theorem op_machines {r : Fin 3 → Row} {K : ℕ} (j : Fin 3) {k : ℕ} (hk : k < (r j).size) :
    eligible (rows r K) (op j k hk) = ((r j).task k).2 :=
  congrArg Prod.snd (get_op (K := K) j hk)

private theorem op_surj {r : Fin 3 → Row} {K : ℕ} (o : Operation (rows r K)) :
    ∃ (j : Fin 3) (k : ℕ) (hk : k < (r j).size), op j k hk = o := by
  let j := o.1.cast (rows_len r K)
  have he : rowIndex j = o.1 := rfl
  have hk : o.2.val < (r j).size := by rw [← row_size (K := K) j, he]; exact o.2.isLt
  refine ⟨j, o.2, hk, Sigma.ext he ?_⟩
  exact (Fin.heq_ext_iff (congrArg (fun j => ((rows r K).2.1.get j).length) he)).mpr rfl

private theorem rows_valid (r : Fin 3 → Row) (K : ℕ) (hs : ∀ j, 0 < (r j).size)
    (hm : ∀ j k, k < (r j).size → ((r j).task k).2 ≠ [] ∧
      ∀ m ∈ ((r j).task k).2, 1 ≤ m ∧ m ≤ 3) : WellFormed (rows r K) := by
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, rows_len r K⟩
  · intro row hrow he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    have hpos := hs j
    have hz := congrArg List.length he
    simp [Row.tasks] at hz
    omega
  · intro row hrow t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
    exact (hm j k k.isLt).1
  · intro row hrow t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
    exact (hm j k k.isLt).2

private def Plan (r : Fin 3 → Row) (K : ℕ) : Prop :=
  ∃ s : Fin 3 → ℕ → ℕ, (∀ j, Chain (r j) (s j)) ∧
    (∀ j k, j ≠ k → Separated (r j) (r k) (s j) (s k)) ∧
    ∑ j, s j (r j).size ≤ K

private theorem plan_iff (r : Fin 3 → Row) (K : ℕ) :
    Plan r K ↔ MultiprocessorTaskJobShopThreeJobsTotalCompletionFeasible (rows r K) := by
  classical
  constructor
  · rintro ⟨s, hc, hd, hK⟩
    refine ⟨fun o => s (o.1.cast (rows_len r K)) o.2, fun j =>
      s (j.cast (rows_len r K)) ((r (j.cast (rows_len r K))).size), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro a b hn hm ha hb
      obtain ⟨j, k, hk, rfl⟩ := op_surj a
      obtain ⟨j', k', hk', rfl⟩ := op_surj b
      simp only [op_length, op_machines] at hm ha hb ⊢
      change s j k + _ ≤ s j' k' ∨ s j' k' + _ ≤ s j k
      by_cases he : j = j'
      · subst j'
        exact sep_of_window ((hc j).disjoint hk hk' (by rintro rfl; exact hn rfl)) ha hb
      · exact sep_of_window (hd j j' he k hk k' hk' hm) ha hb
    · intro j k k' he
      obtain ⟨j', k₀, h₀, he₀⟩ := op_surj (r := r) (K := K) ⟨j, k⟩
      have he₁ : j = rowIndex j' := (congrArg Sigma.fst he₀).symm
      subst j
      have hk : k.val < (r j').size := by simpa only [row_size] using k.isLt
      have hk' : k'.val < (r j').size := by simpa only [row_size] using k'.isLt
      change s j' k + opLength _ (op j' k hk) ≤ s j' k'
      rw [op_length, he]
      exact hc j' k hk
    · intro j k he
      let j' := j.cast (rows_len r K)
      have hlast : k.val + 1 = (r j').size := by
        exact he.trans (row_size (K := K) j')
      have hk : k.val < (r j').size := by omega
      change s j' k + opLength _ (op j' k hk) ≤ s j' (r j').size
      rw [op_length, ← hlast]
      exact hc j' k hk
    · have h := Equiv.sum_comp (finCongr (rows_len r K).symm)
        (fun j => s (j.cast (rows_len r K)) ((r (j.cast (rows_len r K))).size))
      exact h.symm.le.trans hK
  · rintro ⟨σ, C, ⟨hd, hc⟩, hLast, hK⟩
    let s : Fin 3 → ℕ → ℕ := fun j k =>
      if hk : k < (r j).size then σ (op j k hk) else C (rowIndex j)
    refine ⟨s, ?_, ?_, ?_⟩
    · intro j k hk
      simp only [s, dite_eq_left hk]
      rw [← op_length (K := K) j hk]
      split_ifs with hk'
      · exact hc (rowIndex j) (op j k hk).2 (op j (k + 1) hk').2 rfl
      · refine hLast (rowIndex j) (op j k hk).2 ?_
        change k + 1 = ((rows r K).2.1.get (rowIndex j)).length
        rw [row_size]
        omega
    · intro j j' hn k hk k' hk' hm
      by_cases hp : ((r j).task k).1 = 0
      · simp [Uses, hp, window_zero]
      by_cases hq : ((r j').task k').1 = 0
      · simp [Uses, hq, window_zero]
      apply window_sep
      have hne : (op j k hk : Operation (rows r K)) ≠ op j' k' hk' := by
        intro he
        exact hn (Fin.ext (congrArg (fun o => o.1.val) he))
      simpa only [Uses, s, dite_eq_left hk, dite_eq_left hk', op_length] using
        hd (op j k hk) (op j' k' hk') hne
          (by rwa [op_machines, op_machines])
          (by rw [op_length]; omega) (by rw [op_length]; omega)
    · simp only [s, lt_irrefl, ↓reduceDIte]
      have he := Equiv.sum_comp (finCongr (rows_len r K).symm) C
      exact he.le.trans hK

/-! ### The three jobs -/

private def laneSize (n : ℕ) := 6 * n + 3

private def laneCPU (right : Bool) (n k : ℕ) : ℕ :=
  if k < 6 * n ∧ (if right then k % 6 = 0 ∨ k % 6 = 1 else k % 6 = 3 ∨ k % 6 = 4)
  then 3 else if right then 2 else 1

private def lane (right : Bool) (n e : ℕ) : Row :=
  ⟨laneSize n, fun k => (e, [laneCPU right n k])⟩

private def clock (xs : List ℕ) (e : ℕ) : Row :=
  ⟨xs.length + 2, fun k => if k < xs.length then (xs[k]?.getD 0, [1, 2])
    else if k = xs.length then (e, [3]) else (4 * (e * laneSize xs.length), [1, 2])⟩

private theorem clock_item {xs : List ℕ} {e i : ℕ} (hi : i < xs.length) :
    (clock xs e).task i = (xs[i]?.getD 0, [1, 2]) := by simp [clock, hi]

private theorem clock_spacer (xs : List ℕ) (e : ℕ) :
    (clock xs e).task xs.length = (e, [3]) := by simp [clock]

private theorem clock_last (xs : List ℕ) (e : ℕ) :
    (clock xs e).task (xs.length + 1) = (4 * (e * laneSize xs.length), [1, 2]) := by
  simp [clock, show ¬ xs.length + 1 < xs.length by omega]

private def jobs (xs : List ℕ) (e : ℕ) : Fin 3 → Row :=
  ![lane false xs.length e, lane true xs.length e, clock xs e]

private def gap (b : ℕ) := 8 * b + 1

private def budget (n b : ℕ) := 7 * (gap b * laneSize n) + 3 * b

private def shop (xs : List ℕ) (b : ℕ) : MPMJobShopInstance :=
  rows (jobs xs (gap b)) (budget xs.length b)

private theorem shop_valid (xs : List ℕ) (b : ℕ) : WellFormed (shop xs b) := by
  refine rows_valid _ _ (fun j => ?_) (fun j k _ => ?_)
  · fin_cases j <;> simp [jobs, lane, laneSize, clock]
  · have hl (q : Bool) : ((lane q xs.length (gap b)).task k).2 ≠ [] ∧
        ∀ m ∈ ((lane q xs.length (gap b)).task k).2, 1 ≤ m ∧ m ≤ 3 := by
      cases q <;> simp only [lane, laneCPU, Bool.false_eq_true, ite_false, ite_true] <;>
        split_ifs <;> decide
    fin_cases j
    · exact hl false
    · exact hl true
    · change ((clock xs (gap b)).task k).2 ≠ [] ∧
        ∀ m ∈ ((clock xs (gap b)).task k).2, 1 ≤ m ∧ m ≤ 3
      simp only [clock]
      split_ifs <;> simp [or_imp] <;> omega

/-! ### Extracting a partition from a schedule -/

private theorem uniform_walk {q : Bool} {n e : ℕ} {s : ℕ → ℕ}
    (h : Chain (lane q n e) s) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ laneSize n) :
    s i + e * j ≤ s j + e * i := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    by_cases he : i = j + 1
    · simp [he]
    · have hh := h j (show j < laneSize n by omega)
      change s j + e ≤ s (j + 1) at hh
      rw [Nat.mul_succ]
      have := ih (by omega) (by omega)
      omega

private theorem lane_times {q : Bool} {n e : ℕ} {s : ℕ → ℕ}
    (h : Chain (lane q n e) s) {k : ℕ} (hk : k < laneSize n) :
    e * k ≤ s k ∧ s k + e * laneSize n ≤ s (laneSize n - 1) + e + e * k := by
  have hl := uniform_walk h (i := 0) (j := k) (Nat.zero_le _) hk.le
  have hu := uniform_walk h (i := k) (j := laneSize n - 1) (by omega) (by omega)
  have he : e * laneSize n = e * (laneSize n - 1) + e := by
    have hk' : laneSize n = laneSize n - 1 + 1 := by omega
    conv_lhs => rw [hk']
    rw [Nat.mul_succ]
  rw [Nat.mul_zero] at hl
  omega

private theorem laneCPU_three {q : Bool} {n k : ℕ} : laneCPU q n k = 3 ↔
    k < 6 * n ∧ (if q then k % 6 = 0 ∨ k % 6 = 1 else k % 6 = 3 ∨ k % 6 = 4) := by
  unfold laneCPU
  split_ifs with h <;> cases q <;> simp_all

private theorem lanes_share {n i j : ℕ} (h : laneCPU false n i = laneCPU true n j) :
    laneCPU false n i = 3 ∧ laneCPU true n j = 3 := by
  simp only [laneCPU, Bool.false_eq_true, ite_false, ite_true] at h ⊢
  split_ifs at h ⊢ <;> omega

private theorem three_apart {n e b i j : ℕ} (he : 5 * b < e)
    (hi : laneCPU false n i = 3) (hj : laneCPU true n j = 3)
    {s t : ℕ} (hs : e * i ≤ s ∧ s ≤ e * i + 3 * b)
    (ht : e * j ≤ t ∧ t ≤ e * j + 3 * b) : s + e + 2 * b ≤ t ∨ t + e + 2 * b ≤ s := by
  have hi' : i % 6 = 3 ∨ i % 6 = 4 := (laneCPU_three.mp hi).2
  have hj' : j % 6 = 0 ∨ j % 6 = 1 := (laneCPU_three.mp hj).2
  by_cases h : i ≤ j
  · have hij : i + 2 ≤ j := by omega
    have hh := Nat.mul_le_mul_left e hij
    rw [Nat.mul_add] at hh
    omega
  · have hji : j + 2 ≤ i := by omega
    have hh := Nat.mul_le_mul_left e hji
    rw [Nat.mul_add] at hh
    omega

private def occupied (r : Row) (s : ℕ → ℕ) (I : Finset ℕ) : Finset ℕ := I.biUnion (Uses r s)

private theorem occupied_card {r : Row} {s : ℕ → ℕ} (h : Chain r s) {I : Finset ℕ}
    (hI : ∀ k ∈ I, k < r.size) : (occupied r s I).card = ∑ k ∈ I, (r.task k).1 := by
  rw [occupied, card_biUnion (fun i hi j hj hn => h.disjoint (hI i hi) (hI j hj) hn)]
  simp only [Uses, window_card]

private theorem idle_cost {q : Bool} {xs : List ℕ} {e : ℕ} {s t : ℕ → ℕ}
    (hs : Chain (lane q xs.length e) s) (ht : Chain (clock xs e) t)
    {I : Finset ℕ} (hI : ∀ k ∈ I, k < xs.length)
    (hD : ∀ i ∈ I, ∀ j < laneSize xs.length,
      Disjoint (Uses (clock xs e) t i) (Uses (lane q xs.length e) s j))
    (hF : ∀ i ∈ I, t i + xs[i]?.getD 0 ≤ e * laneSize xs.length) :
    e * laneSize xs.length + ∑ i ∈ I, xs[i]?.getD 0 ≤ s (laneSize xs.length - 1) + e := by
  let N := laneSize xs.length
  let F := s (N - 1) + e
  let a := occupied (lane q xs.length e) s (range N)
  let c := occupied (clock xs e) t I
  have hca : a.card = e * N := by
    dsimp only [a]
    rw [occupied_card hs (by simp [lane, N])]
    simp [lane, Nat.mul_comm]
  have hcc : c.card = ∑ i ∈ I, xs[i]?.getD 0 := by
    dsimp only [c]
    rw [occupied_card ht (by intro i hi; have := hI i hi; simp [clock]; omega)]
    exact sum_congr rfl fun i hi => by simp [clock, hI i hi]
  have htF : e * N ≤ F := by
    have hN : N - 1 < laneSize xs.length := by simp [N, laneSize]
    have := (lane_times hs hN).1
    have he : e * N = e * (N - 1) + e := by
      conv_lhs => rw [show N = N - 1 + 1 by simp [N, laneSize]]
      rw [Nat.mul_succ]
    unfold F
    omega
  have hdisj : Disjoint a c := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨j, hj, hjz⟩ := mem_biUnion.mp hz
    obtain ⟨i, hi, hiz⟩ := mem_biUnion.mp hz'
    exact Finset.disjoint_left.mp (hD i hi j (mem_range.mp hj)) hiz hjz
  have hsub : a ∪ c ⊆ range F := by
    intro z hz
    rw [mem_range]
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨j, hj, hjz⟩ := mem_biUnion.mp hz
      have hle := hs.monotone (i := j) (j := N - 1) (by have := mem_range.mp hj; omega)
        (by change N - 1 ≤ N; omega)
      simp only [Uses, window, mem_Ico, lane] at hjz
      unfold F
      omega
    · obtain ⟨i, hi, hiz⟩ := mem_biUnion.mp hz
      simp only [Uses, window, mem_Ico, clock, ite_eq_left (hI i hi)] at hiz
      exact hiz.2.trans_le ((hF i hi).trans htF)
  have h := card_le_card hsub
  rwa [card_union_of_disjoint hdisj, card_range, hca, hcc] at h

private theorem weight_le {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    xs[i]?.getD 0 ≤ xs.sum := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.le_sum_of_mem (List.getElem_mem hi)

private theorem sum_weights (xs : List ℕ) : ∑ i ∈ range xs.length, xs[i]?.getD 0 = xs.sum := by
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [List.getElem?_eq_getElem (Fin.isLt _), Option.getD_some] using
    (Fin.sum_univ_getElem xs)

private theorem plan_partition {xs : List ℕ} {b : ℕ} (hb : xs.sum = 2 * b)
    (h : Plan (jobs xs (gap b)) (budget xs.length b)) :
    ∃ I : Finset ℕ, (∀ i ∈ I, i < xs.length) ∧ ∑ i ∈ I, xs[i]?.getD 0 = b := by
  classical
  obtain ⟨f, hf, hsep, hcost⟩ := h
  let n := xs.length
  let N := laneSize n
  let e := gap b
  let T := e * N
  let s := f 0
  let t := f 1
  let u := f 2
  have hs : Chain (lane false n e) s := hf 0
  have ht : Chain (lane true n e) t := hf 1
  have hu : Chain (clock xs e) u := hf 2
  let A := s (N - 1) + e
  let B := t (N - 1) + e
  let F := u (n + 1)
  have hN : 2 < N := by simp [N, laneSize]
  have he : 5 * b < e := by simp [e, gap]; omega
  have hT : 3 * b < T := by
    have := Nat.mul_le_mul_left e (show 1 ≤ N by omega)
    simp only [Nat.mul_one] at this
    omega
  have hbalance : A + B + F ≤ 3 * T + 3 * b := by
    rw [Fin.sum_univ_three] at hcost
    change s N + t N + u (n + 2) ≤ 7 * T + 3 * b at hcost
    have hN' : N - 1 < N := by omega
    have hN₁ : N - 1 + 1 = N := by omega
    have hs' : A ≤ s N := by
      have h := hs (N - 1) hN'
      change A ≤ s (N - 1 + 1) at h
      simpa only [hN₁] using h
    have ht' : B ≤ t N := by
      have h := ht (N - 1) hN'
      change B ≤ t (N - 1 + 1) at h
      simpa only [hN₁] using h
    have hu' : F + 4 * T ≤ u (n + 2) := by
      have h := hu (n + 1) (by change n + 1 < n + 2; omega)
      change F + ((clock xs e).task (xs.length + 1)).1 ≤ u (n + 2) at h
      simpa only [clock_last] using h
    omega
  have hlast : ¬ N - 1 < 6 * n := by simp [N, laneSize]
  have hafter (q : Bool) : (if q then B else A) ≤ F := by
    let j : Fin 3 := if q then 1 else 0
    have hd : Separated (lane q n e) (clock xs e) (f j) u := by
      cases q
      · exact hsep 0 2 (by decide)
      · exact hsep 1 2 (by decide)
    have hmem : ∃ m ∈ ((lane q n e).task (N - 1)).2,
        m ∈ ((clock xs e).task (n + 1)).2 := by
      refine ⟨if q then 2 else 1, ?_, ?_⟩
      · simp [lane, laneCPU, hlast]
      · change _ ∈ ((clock xs e).task (xs.length + 1)).2
        cases q <;> simp [clock_last]
    have hspan := hd (N - 1) (by change N - 1 < N; omega) (n + 1)
      (by change n + 1 < n + 2; omega) hmem
    have hconf : (f j (N - 1) + e ≤ F) ∨ (F + 4 * T ≤ f j (N - 1)) := by
      apply sep_of_window
      · simpa only [Uses, lane, n, clock_last] using hspan
      · omega
      · omega
    have hsum : f j (N - 1) ≤ A + B := by
      cases q
      · change s (N - 1) ≤ A + B
        unfold A
        omega
      · change t (N - 1) ≤ A + B
        unfold B
        omega
    have hfinish : f j (N - 1) + e ≤ F := by omega
    cases q <;> exact hfinish
  have ha := hafter false
  have hc := hafter true
  change A ≤ F at ha
  change B ≤ F at hc
  have hbase (q : Bool) : T ≤ if q then B else A := by
    have hN' : N - 1 < laneSize n := by change N - 1 < N; omega
    have heq : e * N = e * (N - 1) + e := by
      conv_lhs => rw [show N = N - 1 + 1 by omega]
      rw [Nat.mul_succ]
    cases q
    · exact heq.le.trans (Nat.add_le_add_right (lane_times hs hN').1 e)
    · exact heq.le.trans (Nat.add_le_add_right (lane_times ht hN').1 e)
  have hAb := hbase false
  have hBb := hbase true
  change T ≤ A at hAb
  change T ≤ B at hBb
  have hbounds {k : ℕ} (hk : k < N) :
      (e * k ≤ s k ∧ s k ≤ e * k + 3 * b) ∧ (e * k ≤ t k ∧ t k ≤ e * k + 3 * b) := by
    obtain ⟨h₁, h₂⟩ := lane_times hs hk
    obtain ⟨h₃, h₄⟩ := lane_times ht hk
    change s k + T ≤ A + e * k at h₂
    change t k + T ≤ B + e * k at h₄
    exact ⟨⟨h₁, by omega⟩, ⟨h₃, by omega⟩⟩
  have hitem (i : ℕ) (hi : i < n) : u i + xs[i]?.getD 0 ≤ T := by
    have hbefore := hu.finish_le (i := i) (j := n) hi (by simp [clock, n])
    have hspace := hu n (by change n < n + 2; omega)
    change u n + ((clock xs e).task xs.length).1 ≤ F at hspace
    simp only [clock_spacer] at hspace
    rw [clock_item (show i < xs.length from hi)] at hbefore
    omega
  let Left := fun i => ∀ j < N,
    Disjoint (Uses (clock xs e) u i) (Uses (lane false n e) s j)
  let I := (range n).filter Left
  let J := (range n).filter fun i => ¬ Left i
  have right (i : ℕ) (hi : i ∈ J) : ∀ j < N,
      Disjoint (Uses (clock xs e) u i) (Uses (lane true n e) t j) := by
    have hi' : i < n := mem_range.mp (mem_filter.mp hi).1
    have hn := (mem_filter.mp hi).2
    simp only [Left, not_forall] at hn
    obtain ⟨k, hk, hnk⟩ := hn
    rw [Finset.not_disjoint_iff] at hnk
    obtain ⟨x, hxi, hxk⟩ := hnk
    intro l hl
    by_contra hn'
    rw [Finset.not_disjoint_iff] at hn'
    obtain ⟨y, hyi, hyl⟩ := hn'
    have hm₀ : laneCPU false n k = 3 := by
      by_contra hm
      have hc₀ : laneCPU false n k = 1 := by
        simp only [laneCPU] at hm ⊢; split_ifs at hm ⊢ <;> simp_all
      have hd₀ : Separated (clock xs e) (lane false n e) u s := hsep 2 0 (by decide)
      exact Finset.disjoint_left.mp (hd₀ i (by change i < n + 2; omega) k hk
        ⟨1, by simp [clock_item (show i < xs.length from hi')], by simp [lane, hc₀]⟩) hxi hxk
    have hm₁ : laneCPU true n l = 3 := by
      by_contra hm
      have hc₁ : laneCPU true n l = 2 := by
        simp only [laneCPU, ite_true] at hm ⊢; split_ifs at hm ⊢ <;> simp_all
      have hd₁ : Separated (clock xs e) (lane true n e) u t := hsep 2 1 (by decide)
      exact Finset.disjoint_left.mp (hd₁ i (by change i < n + 2; omega) l hl
        ⟨2, by simp [clock_item (show i < xs.length from hi')], by simp [lane, hc₁]⟩) hyi hyl
    have hh := three_apart he hm₀ hm₁ (hbounds hk).1 (hbounds hl).2
    have hw := weight_le hi'
    simp only [Uses, window, mem_Ico, clock_item (show i < xs.length from hi'), lane]
      at hxi hxk hyi hyl
    omega
  have hI := idle_cost hs hu (fun i hi => mem_range.mp (mem_filter.mp hi).1)
    (fun i hi => (mem_filter.mp hi).2) (fun i hi => hitem i (mem_range.mp (mem_filter.mp hi).1))
  have hJ := idle_cost ht hu (fun i hi => mem_range.mp (mem_filter.mp hi).1)
    right (fun i hi => hitem i (mem_range.mp (mem_filter.mp hi).1))
  change T + ∑ i ∈ I, xs[i]?.getD 0 ≤ A at hI
  change T + ∑ i ∈ J, xs[i]?.getD 0 ≤ B at hJ
  have hwhole : (∑ i ∈ I, xs[i]?.getD 0) + (∑ i ∈ J, xs[i]?.getD 0) = 2 * b := by
    exact (sum_filter_add_sum_filter_not (range n) Left (fun i => xs[i]?.getD 0)).trans
      ((sum_weights xs).trans hb)
  exact ⟨I, fun i hi => mem_range.mp (mem_filter.mp hi).1, by omega⟩

/-! ### Scheduling a given partition -/

private def cut (q : Bool) (i : ℕ) : ℕ := 6 * i + if q then 4 else 1

private theorem cut_lt {i j : ℕ} (h : i < j) (q r : Bool) : cut q i < cut r j := by
  cases q <;> cases r <;> simp [cut] <;> omega

private theorem cut_bounds (q : Bool) {i n : ℕ} (hi : i < n) :
    0 < cut q i ∧ cut q i < 6 * n := by
  cases q <;> simp [cut] <;> omega

private theorem cut_other {q : Bool} {i n : ℕ} (hi : i < n) {j : ℕ}
    (hj : j = cut q i - 1 ∨ j = cut q i) : laneCPU (!q) n j = 3 := by
  rw [laneCPU_three]
  have hc := cut_bounds q hi
  rcases hj with rfl | rfl <;> cases q <;> simp [cut] at * <;> omega

private theorem partition_plan {xs : List ℕ} {b : ℕ} (hb : xs.sum = 2 * b) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < xs.length) (hSum : ∑ i ∈ I, xs[i]?.getD 0 = b) :
    Plan (jobs xs (gap b)) (budget xs.length b) := by
  classical
  let n := xs.length
  let N := laneSize n
  let e := gap b
  let T := e * N
  let w := fun (i : ℕ) => xs[i]?.getD 0
  let side := fun i => decide (i ∉ I)
  let S := fun q : Bool => (range n).filter (fun i => side i = q)
  let P := fun (q : Bool) (k : ℕ) => (S q).filter (fun i => cut q i ≤ k)
  let lag := fun q k => ∑ i ∈ P q k, w i
  let laneStart := fun q k => e * k + lag q k
  let atCut := fun i => cut (side i) i
  let itemStart := fun i => e * atCut i + lag (side i) (atCut i - 1)
  let clockStart := fun i => if i < n then itemStart i else if i = n then e * (6 * n + 1)
    else if i = n + 1 then T + b else 5 * T + b
  have he : 5 * b < e := by simp [e, gap]; omega
  have hsumS (q : Bool) : ∑ i ∈ S q, w i = b := by
    cases q
    · have hh : S false = I := by
        ext i
        simp only [S, side, mem_filter, mem_range, decide_eq_false_iff_not, not_not]
        exact ⟨And.right, fun hi => ⟨hI i hi, hi⟩⟩
      simpa [hh, w] using hSum
    · have hh : S true = range n \ I := by ext i; simp [S, side]
      have hsub : I ⊆ range n := fun i hi => mem_range.mpr (hI i hi)
      have hh' := sum_sdiff (f := w) hsub
      change ∑ i ∈ I, w i = b at hSum
      have htotal : ∑ i ∈ range n, w i = 2 * b := (sum_weights xs).trans hb
      rw [hh]
      omega
  have lag_le (q : Bool) (k : ℕ) : lag q k ≤ b :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans (hsumS q).le
  have lag_mono (q : Bool) {j k : ℕ} (hjk : j ≤ k) : lag q j ≤ lag q k := by
    apply sum_le_sum_of_subset
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans hjk⟩
  have lag_full (q : Bool) : lag q N = b := by
    unfold lag
    rw [show P q N = S q by
      apply filter_eq_self.mpr
      intro i hi
      have hn : i < n := mem_range.mp (mem_filter.mp hi).1
      have hc := (cut_bounds q hn).2
      simp only [N, laneSize]
      omega]
    exact hsumS q
  have lag_step {i : ℕ} (hi : i < n) :
      lag (side i) (atCut i - 1) + w i ≤ lag (side i) (atCut i) := by
    have hc := (cut_bounds (side i) hi).1
    have hn : i ∉ P (side i) (atCut i - 1) := by simp [P, atCut] at hc ⊢; omega
    have hsub : insert i (P (side i) (atCut i - 1)) ⊆ P (side i) (atCut i) := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp [P, S, mem_range.mpr hi, atCut]
      · exact mem_filter.mpr ⟨(mem_filter.mp hj).1, by have := (mem_filter.mp hj).2; omega⟩
    have h := sum_le_sum_of_subset (f := w) hsub
    rw [sum_insert hn] at h
    change w i + lag (side i) (atCut i - 1) ≤ lag (side i) (atCut i) at h
    omega
  have laneChain (q : Bool) : Chain (lane q n e) (laneStart q) := by
    intro k _
    have hl := lag_mono q (show k ≤ k + 1 by omega)
    simp only [lane, laneStart, Nat.mul_succ]
    omega
  have starts (q : Bool) (k : ℕ) : e * k ≤ laneStart q k ∧ laneStart q k ≤ e * k + b := by
    unfold laneStart
    have := lag_le q k
    omega
  have itemTime {i : ℕ} (hi : i < n) :
      e * atCut i ≤ itemStart i ∧ itemStart i + w i ≤ e * atCut i + b := by
    have := lag_step hi
    have := lag_le (side i) (atCut i)
    unfold itemStart
    omega
  have time_le {j k : ℕ} (hjk : j < k) : e * j + b ≤ e * k := by
    have h := Nat.mul_le_mul_left e (show j + 1 ≤ k by omega)
    rw [Nat.mul_succ] at h
    omega
  have clockChain : Chain (clock xs e) clockStart := by
    intro i hi
    change i < n + 2 at hi
    by_cases h : i < n
    · have htime := (itemTime h).2
      by_cases h' : i + 1 < n
      · have hcut := cut_lt (show i < i + 1 by omega) (side i) (side (i + 1))
        have ht := (time_le hcut).trans (itemTime h').1
        simp only [clock_item (show i < xs.length from h), clockStart, ite_eq_left h,
          ite_eq_left h']
        change itemStart i + w i ≤ itemStart (i + 1)
        exact htime.trans ht
      · have hi' : i + 1 = n := by omega
        have ht := time_le (show atCut i < 6 * n + 1 by
          have := (cut_bounds (side i) h).2; unfold atCut; omega)
        simp only [clock, ite_eq_left (show i < xs.length from h), clockStart, ite_eq_left h, hi',
          lt_irrefl, ite_false, ite_true]
        exact htime.trans ht
    · rcases (show i = n ∨ i = n + 1 by omega) with rfl | rfl
      · change clockStart n + ((clock xs e).task xs.length).1 ≤ clockStart (n + 1)
        rw [clock_spacer]
        simp only [clockStart, lt_irrefl, ite_false, ite_true,
          show ¬ n + 1 < n by omega, show n + 1 ≠ n by omega]
        have h' := Nat.mul_le_mul_left e (show 6 * n + 1 + 1 ≤ N by simp [N, laneSize])
        rw [Nat.mul_succ] at h'
        change e * (6 * n + 1) + e ≤ T + b
        omega
      · change clockStart (n + 1) + ((clock xs e).task (xs.length + 1)).1 ≤ clockStart (n + 2)
        rw [clock_last]
        simp only [clockStart, show ¬ n + 1 < n by omega, show n + 1 ≠ n by omega,
          show ¬ n + 2 < n by omega, show n + 2 ≠ n by omega, show n + 2 ≠ n + 1 by omega,
          ite_false, ite_true]
        change T + b + 4 * T ≤ 5 * T + b
        omega
  have sep_lanes : Separated (lane false n e) (lane true n e) (laneStart false)
      (laneStart true) := by
    intro i _ j _ hm
    obtain ⟨hl, hr⟩ := lanes_share (by simpa [lane] using hm)
    obtain ⟨hs, hst⟩ := starts false i
    obtain ⟨ht, htt⟩ := starts true j
    have hd := three_apart he hl hr ⟨hs, by omega⟩ ⟨ht, by omega⟩
    apply window_sep
    change laneStart false i + e ≤ laneStart true j ∨ laneStart true j + e ≤ laneStart false i
    omega
  have sep_clock (q : Bool) : Separated (clock xs e) (lane q n e) clockStart (laneStart q) := by
    intro i hi j hj hm
    have hn : i < n + 2 := hi
    have hj' : j < N := hj
    by_cases h : i < n
    · apply window_sep
      simp only [clock, lane, ite_eq_left (show i < xs.length from h)]
      change clockStart i + w i ≤ laneStart q j ∨ laneStart q j + e ≤ clockStart i
      rw [show clockStart i = itemStart i by simp [clockStart, h]]
      have htime := itemTime h
      have hc := (cut_bounds (side i) h).1
      by_cases hq : side i = q
      · by_cases hlt : j < atCut i
        · right
          have hlag := lag_mono q (show j ≤ atCut i - 1 by omega)
          have hmul := Nat.mul_le_mul_left e (show j + 1 ≤ atCut i by omega)
          rw [Nat.mul_succ] at hmul
          simp only [laneStart, itemStart, hq]
          omega
        · left
          have hlag := lag_mono q (show atCut i ≤ j by omega)
          have hmul := Nat.mul_le_mul_left e (show atCut i ≤ j by omega)
          have hstep := lag_step h
          simp only [laneStart, itemStart, hq] at hstep ⊢
          omega
      · have hq' : (!(side i)) = q := by cases hsi : side i <;> cases q <;> simp_all
        have hf : j ≠ atCut i - 1 ∧ j ≠ atCut i := by
          by_contra hj''
          have hh : j = atCut i - 1 ∨ j = atCut i := by omega
          have hc' := cut_other (q := side i) h hh
          rw [hq'] at hc'
          simp [clock_item (show i < xs.length from h), lane, hc'] at hm
        by_cases hjl : j < atCut i
        · right
          have hh := time_le (show j + 1 < atCut i by omega)
          rw [Nat.mul_succ] at hh
          have := (starts q j).2
          omega
        · left
          exact htime.2.trans ((time_le (by omega)).trans (starts q j).1)
    · rcases (show i = n ∨ i = n + 1 by omega) with rfl | rfl
      · have hc : laneCPU q n j = 3 := (by simpa [clock, n, lane] using hm : 3 = laneCPU q n j).symm
        have hjl := (laneCPU_three.mp hc).1
        have hh := time_le (show j + 1 < 6 * n + 1 by omega)
        rw [Nat.mul_succ] at hh
        have := (starts q j).2
        apply window_sep
        right
        simp only [lane, clockStart, lt_irrefl, ite_false, ite_true]
        omega
      · have hh := Nat.mul_le_mul_left e (show j + 1 ≤ N by omega)
        rw [Nat.mul_succ] at hh
        have := (starts q j).2
        apply window_sep
        right
        simp only [lane, clockStart, show ¬ n + 1 < n by omega, show n + 1 ≠ n by omega,
          ite_false, ite_true]
        unfold T
        omega
  let f : Fin 3 → ℕ → ℕ := ![laneStart false, laneStart true, clockStart]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact laneChain false
    · exact laneChain true
    · exact clockChain
  · intro j k h
    fin_cases j <;> fin_cases k <;>
      first | contradiction | exact sep_lanes | exact sep_lanes.symm | exact sep_clock _ |
        exact (sep_clock _).symm
  · rw [Fin.sum_univ_three]
    change laneStart false N + laneStart true N + clockStart (n + 2) ≤ 7 * T + 3 * b
    simp only [laneStart, lag_full, clockStart, show ¬ n + 2 < n by omega,
      show n + 2 ≠ n by omega, show n + 2 ≠ n + 1 by omega, ite_false]
    change T + b + (T + b) + (5 * T + b) ≤ 7 * T + 3 * b
    omega

private theorem shop_iff (xs : List ℕ) (b : ℕ) (hb : xs.sum = 2 * b) :
    multiprocessorTaskJobShopThreeJobsTotalCompletionDec (BitstringEncoding.bitEncode (shop xs b)) =
      true ↔ ∃ l : List ℕ, l.Sublist xs ∧ l.sum = b := by
  classical
  have he : (List.range xs.length).map (fun i => xs[i]?.getD 0) = xs := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simp [List.getElem?_eq_getElem hi]
  have hsub := List.exists_sublist_map_sum_eq_iff (List.range xs.length) List.nodup_range
    (fun i => xs[i]?.getD 0) b
  rw [he] at hsub
  rw [multiprocessorTaskJobShopThreeJobsTotalCompletionDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, and_iff_right (shop_valid xs b), shop, ← plan_iff, hsub]
  simp only [List.mem_range]
  exact ⟨plan_partition hb, fun ⟨I, hI, hsum⟩ => partition_plan hb I hI hsum⟩

/-! ### Polynomial time on canonical binary encodings -/

private def stage (q : Bool) (e : ℕ) : List Task :=
  List.ofFn fun k : Fin 6 => (e, [laneCPU q 1 k])

private def laneTail (q : Bool) (e : ℕ) : List Task :=
  List.replicate 3 (e, [if q then 2 else 1])

private theorem lane_as_list (q : Bool) (e : ℕ) (xs : List ℕ) :
    (lane q xs.length e).tasks = xs.flatMap (fun _ => stage q e) ++ laneTail q e := by
  induction xs with
  | nil => cases q <;> rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.append_assoc, ← ih]
    apply List.ext_getElem
    · simp [Row.tasks, lane, laneSize, stage]
    · intro k h₁ h₂
      simp only [Row.tasks, List.getElem_ofFn]
      by_cases hk : k < 6
      · have hk' : k < (stage q e).length := by simpa [stage] using hk
        rw [List.getElem_append_left hk']
        simp only [stage, List.getElem_ofFn]
        have he : k < 6 * (xs.length + 1) := by omega
        simp [lane, laneCPU, he, hk]
      · have hk' : (stage q e).length ≤ k := by simpa [stage] using Nat.le_of_not_gt hk
        rw [List.getElem_append_right hk']
        simp only [stage, List.length_ofFn, List.getElem_ofFn, lane, List.length_cons]
        have hmod : (k - 6) % 6 = k % 6 := by omega
        have hlt : k - 6 < 6 * xs.length ↔ k < 6 * (xs.length + 1) := by omega
        simp [laneCPU, hmod, hlt]

private theorem clock_as_list (xs : List ℕ) (e : ℕ) : (clock xs e).tasks =
    xs.map (fun d => (d, [1, 2])) ++ [(e, [3]), (4 * (e * laneSize xs.length), [1, 2])] := by
  apply List.ext_getElem
  · simp [Row.tasks, clock]
  · intro k h₁ h₂
    simp only [Row.tasks, List.getElem_ofFn]
    simp only [Row.tasks, List.length_ofFn, clock] at h₁
    by_cases hk : k < xs.length
    · rw [List.getElem_append_left (by simpa using hk), List.getElem_map]
      simp [clock, hk]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hk)]
      rcases (show k = xs.length ∨ k = xs.length + 1 by omega) with rfl | rfl
      · simp [clock]
      · simp [clock, show ¬ xs.length + 1 < xs.length by omega,
          show xs.length + 1 - xs.length = 1 by omega]

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Partition

private theorem rawAdd {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => f a + g a := by
  obtain ⟨F, hF, heF⟩ := hf
  obtain ⟨G, hG, heG⟩ := hg
  refine ⟨_, polyEncodeAdd hF hG, fun a => ?_⟩
  simp [heF, heG, decode_encodeNat]

private theorem rawMul {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => f a * g a := by
  obtain ⟨F, hF, heF⟩ := hf
  obtain ⟨G, hG, heG⟩ := hg
  refine ⟨_, polyEncodeMul hF hG, fun a => ?_⟩
  simp [heF, heG, decode_encodeNat]

private theorem rawGap : PolyRaw gap :=
  rawAdd (rawMul (PolyRaw.const 8) PolyRaw.id) (PolyRaw.const 1)

private theorem rawSlots {α : Type} [BitstringEncoding α] {dur : α → ℕ}
    (hd : PolyRaw dur) (ms : List ℕ) : PolyRaw fun p => ms.map (fun m => (dur p, [m])) := by
  induction ms with
  | nil => exact PolyRaw.nil
  | cons m ms ih => exact PolyRaw.cons (hd.pair (PolyRaw.const [m])) ih

private theorem rawStage (q : Bool) : PolyRaw fun p : (ℕ × List ℕ) × ℕ => stage q (gap p.1.1) := by
  have he : PolyRaw (fun p : ℕ × List ℕ => gap p.1) := PolyRaw.fst.comp rawGap
  have hd : PolyRaw (fun p : (ℕ × List ℕ) × ℕ => gap p.1.1) := PolyRaw.fst.comp he
  cases q
  · have h (e : ℕ) : stage false e = [1, 1, 1, 3, 3, 1].map (fun m => (e, [m])) := rfl
    simpa only [h] using rawSlots hd [1, 1, 1, 3, 3, 1]
  · have h (e : ℕ) : stage true e = [3, 3, 2, 2, 2, 2].map (fun m => (e, [m])) := rfl
    simpa only [h] using rawSlots hd [3, 3, 2, 2, 2, 2]

private theorem rawTail (q : Bool) : PolyRaw fun p : ℕ × List ℕ => laneTail q (gap p.1) := by
  have he : PolyRaw (fun p : ℕ × List ℕ => gap p.1) := PolyRaw.fst.comp rawGap
  cases q
  · exact rawSlots he [1, 1, 1]
  · exact rawSlots he [2, 2, 2]

private theorem rawLaneBody (q : Bool) : PolyRaw fun p : ℕ × List ℕ =>
    p.2.flatMap (fun _ => stage q (gap p.1)) :=
  PolyRaw.listFlatMap (α := ℕ × List ℕ) (β := Task) (δ := ℕ)
    (h := Prod.snd) (f := fun p _ => stage q (gap p.1)) PolyRaw.snd (rawStage q)

private theorem rawLane (q : Bool) : PolyRaw fun p : ℕ × List ℕ =>
    (lane q p.2.length (gap p.1)).tasks :=
  PolyRaw.congr ((rawLaneBody q).append (rawTail q)) fun p =>
    (lane_as_list q (gap p.1) p.2).symm

private theorem rawShop : PolyRaw fun p : ℕ × List ℕ => shop p.2 p.1 := by
  have hb : PolyRaw (fun p : ℕ × List ℕ => p.1) := PolyRaw.fst
  have he : PolyRaw (fun p : ℕ × List ℕ => gap p.1) :=
    PolyRaw.fst.comp rawGap
  have hn : PolyRaw (fun p : ℕ × List ℕ => p.2.length) := PolyRaw.snd.comp PolyRaw.length
  have hN : PolyRaw (fun p : ℕ × List ℕ => laneSize p.2.length) :=
    rawAdd (rawMul (PolyRaw.const 6) hn) (PolyRaw.const 3)
  have hT := rawMul he hN
  have hK : PolyRaw (fun p : ℕ × List ℕ => budget p.2.length p.1) :=
    rawAdd (rawMul (PolyRaw.const 7) hT) (rawMul (PolyRaw.const 3) hb)
  have hitems := PolyRaw.listMap (h := fun p : ℕ × List ℕ => p.2)
    (f := fun _ (d : ℕ) => (d, [1, 2])) PolyRaw.snd (PolyRaw.snd.pair (PolyRaw.const [1, 2]))
  have hclock := (hitems.append (PolyRaw.cons (he.pair (PolyRaw.const [3]))
    (PolyRaw.singleton ((rawMul (PolyRaw.const 4) hT).pair (PolyRaw.const [1, 2]))))).congr
    (fun p => (clock_as_list p.2 (gap p.1)).symm)
  have hrows := PolyRaw.cons (rawLane false)
    (PolyRaw.cons (rawLane true) (PolyRaw.singleton hclock))
  exact (PolyRaw.const 3).pair (hrows.pair hK)

private theorem partition_red : Cslib.Complexity.PolyManyOneRed partitionDec
    multiprocessorTaskJobShopThreeJobsTotalCompletionDec := by
  classical
  obtain ⟨f, hf, hencode⟩ := rawShop
  refine ⟨fun x => if (bitDecode (α := List ℕ) x).isSome then f (reduceToSubsetSum x) else [],
    ?_, ?_⟩
  · have hdec := polyDecodable_list polyDecodable_nat (fun x => x) polyId
    exact polyIte hdec (MembershipMachine.isPolyTime_reduceToSubsetSum.comp hf) (polyConst [])
  · intro x
    cases hx : bitDecode (α := List ℕ) x with
    | none => simp [partitionDec, hx, multiprocessorTaskJobShopThreeJobsTotalCompletionDec]; rfl
    | some as =>
      have he : reduceToSubsetSum x = bitEncode (as.sum, as.map (· * 2)) := by
        rw [reduceToSubsetSum, hx]
        change encodeSS _ _ = _
        rw [PolyRaw.encode_pair, PolyRaw.encode_nat]
        unfold encodeSS
        congr 1
        generalize as.map (· * 2) = ds
        induction ds with
        | nil => rfl
        | cons d ds ih => rw [List.flatMap_cons, PolyRaw.encode_cons, ih]; rfl
      have hsum : (as.map (· * 2)).sum = 2 * as.sum := by
        rw [Nat.mul_comm]
        simpa using List.sum_map_mul_right as id 2
      simp only [partitionDec, hx, Option.isSome_some, ite_true, he, hencode]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, shop_iff _ _ hsum, feasible_iff_doubled_sublist]

/-- **SAT reduces to MULTIPROCESSOR-TASK JOB SHOP JMPT3|n=3|ΣC_i.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification, citing Sotskov and
Shakhlevich (1995); Brucker (2004), Chapter 11 (the model). -/
public theorem satDec_polyManyOneRed_multiprocessorTaskJobShopThreeJobsTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskJobShopThreeJobsTotalCompletionDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP) partition_red

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletion
