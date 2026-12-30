/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to single-machine weighted completion with precedence

By reduction from binary PARTITION.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion

open Partition

private def delay (S : ℕ) := 4 * S * S * S + 1

private def budget (S : ℕ) := delay S * (8 * delay S * S + 7 * S * S) + 4 * S * S * S

-- The first n jobs are items, the next n their zero-time markers, and job 2n is common.
private def jobs (xs : List ℕ) : List (ℕ × ℕ) :=
  xs.map (fun a => (a, 4 * a * (xs.sum - a))) ++
    xs.map (fun a => (0, 8 * delay xs.sum * a)) ++ [(delay xs.sum, 0)]

private def edges (n : ℕ) :=
  (List.range n).map (fun i => (i, n + i)) ++ (List.range n).map (fun i => (n + n, n + i))

private def target (xs : List ℕ) : PrecedenceWeightedCompletionInstance :=
  (jobs xs, edges xs.length, budget xs.sum)

private theorem jobs_length (xs : List ℕ) : (jobs xs).length = xs.length + xs.length + 1 := by
  simp [jobs, add_assoc]

private theorem edges_iff {n : ℕ} {P : ℕ × ℕ → Prop} :
    (∀ e ∈ edges n, P e) ↔ ∀ i < n, P (i, n + i) ∧ P (n + n, n + i) := by
  simp only [edges, List.forall_mem_append, List.forall_mem_map, List.mem_range]
  exact ⟨fun h i hi => ⟨h.1 i hi, h.2 i hi⟩, fun h =>
    ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩⟩

private theorem wellFormed (xs : List ℕ) : WellFormed (target xs) := by
  simp only [WellFormed, target, jobs_length, edges_iff]
  intros
  omega

private def sizeAt (xs : List ℕ) (i : ℕ) := xs.getD i 0

private theorem all_sizes (xs : List ℕ) : (List.range xs.length).map (sizeAt xs) = xs :=
  Cslib.Complexity.Karp.EmitClique.map_getD_range xs 0

private theorem size_le {xs : List ℕ} {i : ℕ} (hi : i < xs.length) : sizeAt xs i ≤ xs.sum := by
  rw [sizeAt, List.getD_eq_getElem _ _ hi]
  exact List.le_sum_of_mem (List.getElem_mem hi)

private theorem item_step {xs : List ℕ} {i : ℕ} (hi : i < xs.length) (t s : ℕ) :
    WeightedCompletionStep (jobs xs) (t, s) i = (t + sizeAt xs i,
      s + 4 * sizeAt xs i * (xs.sum - sizeAt xs i) * (t + sizeAt xs i)) := by
  have h : i < (jobs xs).length := by rw [jobs_length]; omega
  simp only [WeightedCompletionStep, List.getD_eq_getElem _ _ h]
  unfold jobs at h ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simpa),
    List.getElem_map, sizeAt, List.getD_eq_getElem _ _ hi]

private theorem marker_step {xs : List ℕ} {i : ℕ} (hi : i < xs.length) (t s : ℕ) :
    WeightedCompletionStep (jobs xs) (t, s) (xs.length + i) =
      (t, s + 8 * delay xs.sum * sizeAt xs i * t) := by
  have h : xs.length + i < (jobs xs).length := by rw [jobs_length]; omega
  simp only [WeightedCompletionStep, List.getD_eq_getElem _ _ h]
  unfold jobs at h ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
    List.getElem_map, sizeAt, List.getD_eq_getElem _ _ hi]
  simp

private theorem common_step (xs : List ℕ) (t s : ℕ) :
    WeightedCompletionStep (jobs xs) (t, s) (xs.length + xs.length) = (t + delay xs.sum, s) := by
  have h : xs.length + xs.length < (jobs xs).length := by rw [jobs_length]; omega
  simp only [WeightedCompletionStep, List.getD_eq_getElem _ _ h]
  unfold jobs at h ⊢
  rw [List.getElem_append_right (by simp)]
  simp

private def load (xs L : List ℕ) := (L.map (sizeAt xs)).sum

-- Cost of the remaining markers at the current time, plus the unavoidable cost of
-- processing the remaining items. Here y is their load and m is the marker mass.
private def bound (S t y m : ℕ) := 8 * delay S * t * m + 4 * delay S * (y * y + S * y)

private theorem item_balance {a S : ℕ} (ha : a ≤ S) (t y : ℕ) :
    bound S t (a + y) (a + y) =
      4 * a * (S - a) * delay S + bound S (t + a) y y + 8 * delay S * a * (t + a) := by
  unfold bound
  generalize delay S = D
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_sub_cancel_left]
  ring

-- With x + y = S, the coefficient of the delay exceeds the budget's by (x - y)².
-- The remaining slack 4S³ is less than one delay.
private theorem bound_forces_half {S x y : ℕ} (h : x + y = S)
    (hb : bound S (x + delay S) y S ≤ budget S) : x * 2 = S := by
  have hc : delay S * (8 * (x + delay S) * S + 4 * (y * y + S * y)) <
      delay S * (8 * delay S * S + 7 * S * S + 1) := by
    rw [Nat.mul_add (delay S) _ 1, mul_one]
    unfold bound budget at hb
    have he : delay S * (8 * (x + delay S) * S + 4 * (y * y + S * y)) =
        8 * delay S * (x + delay S) * S + 4 * delay S * (y * y + S * y) := by ring
    rw [he]
    have : 4 * S * S * S < delay S := Nat.lt_succ_self _
    omega
  have hh := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hc)
  subst S
  nlinarith

private theorem early_cost (xs A : List ℕ) (ha : ∀ i ∈ A, i < xs.length) (t s : ℕ)
    (ht : t + load xs A ≤ xs.sum) :
    ∃ c, A.foldl (WeightedCompletionStep (jobs xs)) (t, s) = (t + load xs A, s + c) ∧
      c ≤ 4 * load xs A * xs.sum * xs.sum := by
  induction A generalizing t s with
  | nil => exact ⟨0, by simp [load]⟩
  | cons i A ih =>
    have hi := ha i List.mem_cons_self
    have he : load xs (i :: A) = sizeAt xs i + load xs A := by simp [load]
    rw [he] at ht ⊢
    rw [List.foldl_cons, item_step hi]
    obtain ⟨c, hc, hb⟩ := ih (fun j hj => ha j (List.mem_cons_of_mem i hj))
      (t + sizeAt xs i) _ (by omega)
    rw [hc, add_assoc, add_assoc]
    refine ⟨_, rfl, ?_⟩
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left (4 * sizeAt xs i)
      (Nat.sub_le xs.sum (sizeAt xs i))) (show t + sizeAt xs i ≤ xs.sum by omega)
    nlinarith only [h, hb]

private def markerAt (xs : List ℕ) (j : ℕ) :=
  if j < xs.length then 0 else sizeAt xs (j - xs.length)

private def mass (xs L : List ℕ) := (L.map (markerAt xs)).sum

private theorem marker_mass (xs L : List ℕ) : mass xs (L.map (xs.length + ·)) = load xs L := by
  simp [mass, load, List.map_map, Function.comp_def, markerAt]

private theorem zero_load (xs L : List ℕ) : load xs (L.map (xs.length + ·)) = 0 := by
  simp [load, List.map_map, Function.comp_def, sizeAt]

private theorem zero_mass {xs A : List ℕ} (h : ∀ i ∈ A, i < xs.length) : mass xs A = 0 := by
  simp only [mass, List.sum_eq_zero_iff, List.forall_mem_map]
  exact fun i hi => ite_eq_left (h i hi)

private def Pending (n : ℕ) (L : List ℕ) :=
  ∀ i ∈ L, i < n → n + i ∈ L ∧ L.idxOf i < L.idxOf (n + i)

-- Distinct unprocessed items have distinct markers still to come.
private theorem load_le_mass {xs L : List ℕ} (hd : L.Nodup) (hp : Pending xs.length L) :
    load xs L ≤ mass xs L := by
  let A := L.filter (· < xs.length)
  have hsub : (A.map (xs.length + ·)).Subperm L := by
    apply ((hd.filter (· < xs.length)).map (show Function.Injective (xs.length + ·) from
      fun _ _ h => Nat.add_left_cancel h)).subperm
    intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    obtain ⟨hm, hi⟩ := List.mem_filter.mp hi
    exact (hp i hm (of_decide_eq_true hi)).1
  obtain ⟨T, ht, hs⟩ := hsub
  have he : load xs L = load xs A := by
    have h := List.sum_map_filter_add_sum_map_filter_not (· < xs.length) (sizeAt xs) L
    have hz : ((L.filter (fun i => decide ¬i < xs.length)).map (sizeAt xs)).sum = 0 := by
      simp only [List.sum_eq_zero_iff, List.forall_mem_map, List.mem_filter, decide_eq_true_eq]
      exact fun i hi => List.getD_eq_default _ _ (le_of_not_gt hi.2)
    rw [hz, add_zero] at h
    exact h.symm
  rw [he, ← marker_mass, mass, ← (ht.map _).sum_eq]
  exact (hs.map _).sum_le_sum fun _ _ => Nat.zero_le _

private theorem late_cost (xs L : List ℕ) (hd : L.Nodup) (hp : Pending xs.length L)
    (hl : ∀ j ∈ L, j < xs.length + xs.length) (t s : ℕ) (ht : delay xs.sum ≤ t) :
    s + bound xs.sum t (load xs L) (mass xs L) ≤
      (L.foldl (WeightedCompletionStep (jobs xs)) (t, s)).2 := by
  induction L generalizing t s with
  | nil => simp [bound, load, mass]
  | cons j L ih =>
    have hp' : Pending xs.length L := by
      intro i hi hi'
      obtain ⟨hm, ho⟩ := hp i (List.mem_cons_of_mem _ hi) hi'
      have hne : j ≠ xs.length + i := by
        rintro rfl
        simp at ho
      rw [List.idxOf_cons_ne _ (show j ≠ i by rintro rfl; exact hd.notMem hi),
        List.idxOf_cons_ne _ hne] at ho
      exact ⟨(List.mem_cons.mp hm).resolve_left (Ne.symm hne), Nat.lt_of_succ_lt_succ ho⟩
    specialize ih hd.tail hp' (fun k hk => hl k (List.mem_cons_of_mem _ hk))
    have hj := hl j List.mem_cons_self
    rw [List.foldl_cons]
    by_cases hi : j < xs.length
    · have hm := load_le_mass (xs := xs) hd hp
      have he : mass xs (j :: L) = mass xs L := by simp [mass, markerAt, hi]
      have hy : load xs (j :: L) = sizeAt xs j + load xs L := by simp [load]
      rw [he, hy] at hm ⊢
      rw [item_step hi]
      refine le_trans ?_ (ih _ _ (by omega))
      have hc := item_balance (size_le hi) t (load xs L)
      have h₁ := Nat.mul_le_mul_left (4 * sizeAt xs j * (xs.sum - sizeAt xs j))
        (show delay xs.sum ≤ t + sizeAt xs j by omega)
      have h₂ := Nat.mul_le_mul_left (8 * delay xs.sum * sizeAt xs j) hm
      unfold bound at hc ⊢
      nlinarith only [hc, h₁, h₂]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
      rw [marker_step (show i < xs.length by omega)]
      refine le_trans (le_of_eq ?_) (ih _ _ ht)
      simp only [mass, load, List.map_cons, List.sum_cons, markerAt, ite_eq_right hi,
        Nat.add_sub_cancel_left, show sizeAt xs (xs.length + i) = 0 from
          List.getD_eq_default _ _ (by omega), zero_add, bound]
      ring

private theorem split_perm (n : ℕ) (A L : List ℕ) :
    (A ++ (n + n) :: L).Perm (List.range (n + n + 1)) ↔
      (A ++ L).Perm (List.range n ++ (List.range n).map (n + ·)) := by
  rw [List.range_succ, List.range_add (n := n) (m := n)]
  constructor
  · intro h
    exact (List.perm_middle.symm.trans (h.trans List.perm_append_comm)).cons_inv
  · intro h
    exact List.perm_middle.trans ((h.cons _).trans (List.perm_append_comm (l₁ := [n + n])))

private theorem sound (xs : List ℕ) (hf : PrecedenceWeightedCompletionFeasible (target xs)) :
    PartitionFeasible xs := by
  obtain ⟨order, ho, he, hc⟩ := hf
  simp only [target, jobs_length] at ho he hc
  rw [edges_iff] at he
  have hd := ho.nodup_iff.mpr List.nodup_range
  have hm : xs.length + xs.length ∈ order := ho.mem_iff.mpr (List.mem_range.mpr (by omega))
  obtain ⟨A, L, rfl⟩ := List.mem_iff_append.mp hm
  have hdis := List.disjoint_of_nodup_append hd
  have hnot : xs.length + xs.length ∉ A := fun h => hdis h List.mem_cons_self
  have hmark (i) (hi : i < xs.length) : xs.length + i ∉ A := by
    intro h
    have hlt := (he i hi).2
    rw [List.idxOf_append_of_mem h, List.idxOf_append_of_notMem hnot] at hlt
    have := List.idxOf_lt_length_of_mem h
    omega
  have hall : (A ++ L).Perm (List.range (xs.length + xs.length)) := by
    rw [List.range_add]
    exact (split_perm ..).mp ho
  have ha (i) (hi : i ∈ A) : i < xs.length := by
    have := List.mem_range.mp (hall.subset (List.mem_append_left L hi))
    by_contra! h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hmark j (by omega) hi
  have hp : Pending xs.length L := by
    intro i hi hi'
    have hmi : xs.length + i ∈ A ++ L := hall.mem_iff.mpr (List.mem_range.mpr (by omega))
    have hlt := (he i hi').1
    have hn : i ∉ A := fun h => hdis h (List.mem_cons_of_mem _ hi)
    rw [List.idxOf_append_of_notMem hn, List.idxOf_append_of_notMem (hmark i hi'),
      List.idxOf_cons_ne _ (by omega), List.idxOf_cons_ne _ (by omega)] at hlt
    exact ⟨(List.mem_append.mp hmi).resolve_left (hmark i hi'), by omega⟩
  have ht := (split_perm ..).mp ho
  have hload : load xs A + load xs L = xs.sum := by
    have h := (ht.map (sizeAt xs)).sum_eq
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, all_sizes] at h
    exact h.trans (congrArg (xs.sum + ·) (zero_load xs _))
  have hmass : mass xs L = xs.sum := by
    have h := (ht.map (markerAt xs)).sum_eq
    simp only [List.map_append, List.sum_append] at h
    change mass xs A + mass xs L = mass xs (List.range xs.length) +
      mass xs ((List.range xs.length).map (xs.length + ·)) at h
    rw [zero_mass ha, zero_mass (A := List.range xs.length) (fun _ hi => List.mem_range.mp hi),
      marker_mass, load, all_sizes, zero_add, zero_add] at h
    exact h
  obtain ⟨c, hearly, -⟩ := early_cost xs A ha 0 0 (by omega)
  rw [WeightedCompletion, List.foldl_append, hearly, List.foldl_cons, common_step,
    zero_add, zero_add] at hc
  have hb := late_cost xs L hd.of_append_right.tail hp
    (fun _ hi => List.mem_range.mp (hall.subset (List.mem_append_right A hi)))
    (load xs A + delay xs.sum) c (Nat.le_add_left _ _)
  rw [hmass] at hb
  have hhalf := bound_forces_half hload ((Nat.le_add_left _ _).trans (hb.trans hc))
  obtain ⟨B, hB, hs⟩ := hd.of_append_left.subperm
    (show A ⊆ List.range xs.length from fun i hi => List.mem_range.mpr (ha i hi))
  refine ⟨B.map (sizeAt xs), by simpa only [all_sizes] using hs.map (sizeAt xs), ?_⟩
  rw [(hB.map _).sum_eq]
  exact hhalf

private def pairs (n : ℕ) (B : List ℕ) := B.flatMap fun i => [i, n + i]

private def schedule (n : ℕ) (A B : List ℕ) :=
  A ++ (n + n) :: (A.map (n + ·) ++ pairs n B)

private theorem schedule_perm {n : ℕ} {A B : List ℕ} (h : (A ++ B).Perm (List.range n)) :
    (schedule n A B).Perm (List.range (n + n + 1)) := by
  have hp : (pairs n B).Perm (B ++ B.map (n + ·)) := by
    have hpair := (List.flatMap_append_perm B (fun i => [id i]) (fun i => [n + i])).symm
    rw [← List.map_eq_flatMap (f := id), List.map_id, ← List.map_eq_flatMap] at hpair
    exact hpair
  rw [schedule, split_perm]
  refine ((hp.append_left _).append_left _).trans ?_
  refine ((List.perm_append_comm_assoc _ _ _).append_left A).trans ?_
  simpa only [List.map_append, List.append_assoc] using h.append (h.map (n + ·))

private theorem schedule_edges {n : ℕ} {A B : List ℕ} (h : (A ++ B).Perm (List.range n)) :
    ∀ e ∈ edges n, (schedule n A B).idxOf e.1 < (schedule n A B).idxOf e.2 := by
  have hd := (schedule_perm h).nodup_iff.mpr List.nodup_range
  have earlier {u v : List ℕ} {i j : ℕ} (he : schedule n A B = u ++ v) (hi : i ∈ u)
      (hj : j ∈ v) : (schedule n A B).idxOf i < (schedule n A B).idxOf j := by
    rw [he] at hd ⊢
    have hn : j ∉ u := fun hm => List.disjoint_of_nodup_append hd hm hj
    rw [List.idxOf_append_of_mem hi, List.idxOf_append_of_notMem hn]
    exact (List.idxOf_lt_length_of_mem hi).trans_le (Nat.le_add_right _ _)
  rw [edges_iff]
  intro i hi
  have hx : schedule n A B = (A ++ [n + n]) ++ (A.map (n + ·) ++ pairs n B) := by
    simp [schedule]
  have hm : i ∈ A ++ B := h.mem_iff.mpr (List.mem_range.mpr hi)
  have hj : n + i ∈ A.map (n + ·) ++ pairs n B := by
    rcases List.mem_append.mp hm with ha | hb
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, ha, rfl⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hb, by simp⟩)
  refine ⟨?_, earlier hx (by simp) hj⟩
  rcases List.mem_append.mp hm with ha | hb
  · exact earlier hx (List.mem_append_left _ ha) hj
  · obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hb
    refine earlier (u := A ++ (n + n) :: (A.map (n + ·) ++ pairs n p ++ [i]))
      (v := (n + i) :: pairs n q) ?_ (by simp) (by simp)
    simp [schedule, pairs]

private theorem markers_cost (xs A : List ℕ) (ha : ∀ i ∈ A, i < xs.length) (t s : ℕ) :
    (A.map (xs.length + ·)).foldl (WeightedCompletionStep (jobs xs)) (t, s) =
      (t, s + 8 * delay xs.sum * t * load xs A) := by
  induction A generalizing s with
  | nil => simp [load]
  | cons i A ih =>
    rw [List.map_cons, List.foldl_cons, marker_step (ha i List.mem_cons_self),
      ih (fun j hj => ha j (List.mem_cons_of_mem _ hj))]
    simp only [load, List.map_cons, List.sum_cons]
    congr 1
    ring

private theorem pairs_cost (xs B : List ℕ) (hb : ∀ i ∈ B, i < xs.length) (u s : ℕ)
    (hu : u + load xs B ≤ xs.sum) :
    ((pairs xs.length B).foldl (WeightedCompletionStep (jobs xs)) (u + delay xs.sum, s)).2 ≤
      s + bound xs.sum (u + delay xs.sum) (load xs B) (load xs B) +
        4 * load xs B * xs.sum * xs.sum := by
  induction B generalizing u s with
  | nil => simp [pairs, bound, load]
  | cons i B ih =>
    have hi := hb i List.mem_cons_self
    have hy : load xs (i :: B) = sizeAt xs i + load xs B := by simp [load]
    rw [hy] at hu ⊢
    rw [show pairs xs.length (i :: B) = i :: (xs.length + i) :: pairs xs.length B from rfl,
      List.foldl_cons, item_step hi, List.foldl_cons, marker_step hi,
      add_right_comm u (delay xs.sum) (sizeAt xs i)]
    refine (ih (fun j hj => hb j (List.mem_cons_of_mem _ hj)) _ _ (by omega)).trans ?_
    rw [item_balance (size_le hi), add_right_comm u (delay xs.sum) (sizeAt xs i)]
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left (4 * sizeAt xs i)
      (Nat.sub_le xs.sum (sizeAt xs i))) (show u + sizeAt xs i ≤ xs.sum by omega)
    nlinarith only [h]

private theorem complete (xs : List ℕ) (hf : PartitionFeasible xs) :
    PrecedenceWeightedCompletionFeasible (target xs) := by
  obtain ⟨ys, hys, hy⟩ := hf
  rw [← all_sizes xs] at hys
  obtain ⟨A, hA, rfl⟩ := List.sublist_map_iff.mp hys
  obtain ⟨B, h⟩ := hA.exists_perm_append
  have ha (i) (hi : i ∈ A) := List.mem_range.mp (hA.subset hi)
  have hb (i) (hi : i ∈ B) := List.mem_range.mp (h.symm.subset (List.mem_append_right A hi))
  have ht : load xs A + load xs B = xs.sum := by
    have := (h.symm.map (sizeAt xs)).sum_eq
    rwa [List.map_append, List.sum_append, all_sizes] at this
  change load xs A * 2 = xs.sum at hy
  refine ⟨schedule xs.length A B, ?_, schedule_edges h.symm, ?_⟩
  · simp only [target, jobs_length]
    exact schedule_perm h.symm
  obtain ⟨c, he, hc⟩ := early_cost xs A ha 0 0 (by omega)
  simp only [target, WeightedCompletion, schedule, List.foldl_append, he, zero_add,
    List.foldl_cons, common_step, markers_cost xs A ha]
  refine (pairs_cost xs B hb _ _ ht.le).trans ?_
  have heq : load xs B = load xs A := by omega
  rw [heq]
  unfold budget bound
  generalize delay xs.sum = D
  rw [← hy] at hc ⊢
  nlinarith only [hc]

/-! ### Computing the encoded instance -/

open BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev Bits := List Bool

private def count (w : Bits) := (marks [false] w).length

private def entry (w : Bits) (i : ℕ) := decodeNat (frameAt (encodeNat i) w)

private def total (w : Bits) := decodeNat (firstFrame (reduceToSubsetSum w))

-- Reuse the PARTITION sum machine, setting just the selected occurrence to zero.
private def others (w : Bits) (i : ℕ) :=
  total (bitEncode ((List.range (count w)).map fun j => if j = i then 0 else entry w j))

private def output (w : Bits) : PrecedenceWeightedCompletionInstance :=
  let r := List.range (count w)
  let S := total w
  (r.map (fun i => (entry w i, 4 * entry w i * others w i)) ++
    r.map (fun i => (0, 8 * delay S * entry w i)) ++ [(delay S, 0)], edges (count w), budget S)

private theorem count_encode (xs : List ℕ) : count (bitEncode xs) = xs.length := by
  change (marks [false] ((xs.map bitEncode).map delimit).flatten).length = _
  rw [marks_frames, List.flatten_replicate_singleton, List.length_replicate, List.length_map]

private theorem total_encode (xs : List ℕ) : total (bitEncode xs) = xs.sum := by
  simp [total, reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]

private theorem entry_encode (xs : List ℕ) (i : ℕ) : entry (bitEncode xs) i = sizeAt xs i := by
  unfold entry frameAt
  change decodeNat (match undelimitBlocks ((xs.map bitEncode).map delimit).flatten with
    | some bs => bs.getD (decodeNat (encodeNat i)) []
    | none => []) = _
  rw [undelimitBlocks_flatten_delimit, decode_encodeNat]
  change decodeNat ((xs.map bitEncode).getD i (bitEncode (0 : ℕ))) = _
  rw [List.getD_map, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
  rfl

private theorem others_encode {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    others (bitEncode xs) i = xs.sum - sizeAt xs i := by
  simp only [others, count_encode, total_encode, entry_encode]
  have h := List.sum_map_erase (sizeAt xs) (List.mem_range.mpr hi)
  rw [all_sizes, List.nodup_range.erase_eq_filter] at h
  rw [List.sum_map_ite (· = i) (fun _ => 0) (sizeAt xs)]
  have hn : (fun j => decide ¬j = i) = (fun j => j != i) := by
    funext j
    rw [Bool.eq_iff_iff]
    simp
  rw [List.sum_map_zero, zero_add, hn]
  omega

private theorem output_encode (xs : List ℕ) : output (bitEncode xs) = target xs := by
  simp only [output, target, jobs, count_encode, total_encode, entry_encode]
  have h : ∀ f : ℕ → ℕ × ℕ, xs.map f =
      (List.range xs.length).map fun i => f (sizeAt xs i) := by
    intro f
    exact (congrArg (List.map f) (all_sizes xs).symm).trans List.map_map
  rw [h, h (fun a => (0, 8 * delay xs.sum * a))]
  congr 3
  exact List.map_congr_left fun i hi => by rw [others_encode (List.mem_range.mp hi)]

private abbrev Binary (f : Bits → ℕ) := IsPolyTime fun w => encodeNat (f w)

private theorem Binary.const (n : ℕ) : Binary (fun _ => n) := polyConst _

private theorem Binary.add {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    Binary (fun w => f w + g w) := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem Binary.mul {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    Binary (fun w => f w * g w) := by
  simpa only [decode_encodeNat] using polyEncodeMul hf hg

private theorem Binary.read {f : Bits → Bits} (hf : IsPolyTime f) :
    Binary (fun w => decodeNat (f w)) := by
  simpa only [Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    using hf.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem Binary.length {f : Bits → Bits} (hf : IsPolyTime f) :
    Binary (fun w => (f w).length) := by
  have h := (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  have hframe (p : Bits) : firstFrame (delimit p) = p := by simpa using firstFrame_delimit p []
  simpa only [Function.comp_apply, hframe, Function.comp_def] using h

private theorem poly_count {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => List.replicate (count (f s)) false) := by
  have hm : IsPolyTime (marks [false]) := polyBlocks _ _ _
  simpa [count, Function.comp_def] using (hf.comp hm).comp (polySize Polynomial.X)

private theorem poly_total {f : Bits → Bits} (hf : IsPolyTime f) : Binary (fun w => total (f w)) :=
  Binary.read ((hf.comp MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame)

private theorem poly_entry {f : Bits → Bits} {i : Bits → ℕ} (hf : IsPolyTime f) (hi : Binary i) :
    Binary (fun w => entry (f w) (i w)) := Binary.read (polyFrameAt hi hf)

private theorem poly_others : Binary (fun w => others (afterFrame w) (firstFrame w).length) := by
  apply poly_total
  simp only [bitEncode_eq_flatMap, List.flatMap_map, BinaryNatEncoding.bitEncode_nat]
  apply polyFlatMapRange (poly_count polyAfterFrame)
  have hj := Binary.length polyFirstFrame
  have hi := Binary.length (polyAfterFrame.comp polyFirstFrame)
  have he := polyNatEq hj hi
  simp only [decode_encodeNat, Function.comp_apply] at he
  have hv := poly_entry (polyAfterFrame.comp polyAfterFrame) hj
  have hp := polyIte he (polyConst (encodeNat 0)) hv
  apply IsPolyTime.comp _ polyDelimit
  convert hp using 2 with s
  simp only [decide_eq_true_eq, Function.comp_apply]
  split <;> rfl

private theorem poly_output : IsPolyTime (fun w => bitEncode (output w)) := by
  have hid : IsPolyTime (fun w : Bits => w) := ⟨Turing.idComputableInPolyTime _⟩
  have hs := poly_total hid
  have hc := (((Binary.const 4).mul hs).mul hs).mul hs
  have hd : Binary (fun w => delay (total w)) := hc.add (Binary.const 1)
  have hk : Binary (fun w => budget (total w)) :=
    (hd.mul ((((Binary.const 8).mul hd).mul hs).add (((Binary.const 7).mul hs).mul hs))).add hc
  have hi := Binary.length polyFirstFrame
  have hn : Binary (fun w => count (afterFrame w)) :=
    Binary.length (polyAfterFrame.comp (show IsPolyTime (marks [false]) from polyBlocks _ _ _))
  have ha := poly_entry polyAfterFrame hi
  have hd' : Binary (fun w => delay (total (afterFrame w))) :=
    polyAfterFrame.comp (show IsPolyTime (fun w => encodeNat (delay (total w))) from hd)
  have hrow {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
      IsPolyTime (fun w => delimit (bitEncode (f w, g w))) := (polyPack hf hg).comp polyDelimit
  change IsPolyTime (fun w => delimit (bitEncode (output w).1) ++
    (delimit (bitEncode (edges (count w))) ++ encodeNat (budget (total w))))
  apply polyPack _ (polyPack _ hk)
  · simp only [output, bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_map,
      List.flatMap_singleton]
    have hitem := hrow ha (((Binary.const 4).mul ha).mul poly_others)
    have hmarker := hrow (Binary.const 0) (((Binary.const 8).mul hd').mul ha)
    exact polyAppend (polyAppend (polyFlatMapRange (poly_count hid) hitem)
      (polyFlatMapRange (poly_count hid) hmarker)) (hrow hd (Binary.const 0))
  · simp only [edges, bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_map]
    exact polyAppend (polyFlatMapRange (poly_count hid) (hrow hi (hn.add hi)))
      (polyFlatMapRange (poly_count hid) (hrow (hn.add hn) (hn.add hi)))

/-- **SAT reduces to SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), 1|prec|sum w_j C_j; E. L. Lawler, "Sequencing jobs to minimize total
weighted completion time subject to precedence constraints", Annals of Discrete Mathematics 2
(1978), 75-90; J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence
constraints", Operations Research 26 (1978), 22-35. -/
public theorem satDec_polyManyOneRed_precedenceWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec precedenceWeightedCompletionDec := by
  obtain ⟨f, hf, h⟩ := Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  refine ⟨_, (hf.comp HardnessMachine.isPolyTime_reduceFromSubsetSum).comp poly_output, fun w => ?_⟩
  have hcanon : ∃ xs : List ℕ, reduceFromSubsetSum (f w) = bitEncode xs := by
    unfold reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  obtain ⟨xs, hx⟩ := hcanon
  rw [h, reduceFromSubsetSum_correct, Function.comp_apply, Function.comp_apply, hx,
    output_encode, Bool.eq_iff_iff, partitionDec_bitEncode]
  simp only [precedenceWeightedCompletionDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed, true_and]
  exact ⟨complete xs, sound xs⟩

end MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion
