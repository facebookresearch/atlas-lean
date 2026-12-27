/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTimeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to `Pm||Σw_iC_i` for every fixed `m ≥ 2`

This module proves that SAT reduces to SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME on `m`
processors, for every fixed `m ≥ 2`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime

open MetaMathlibExt BitstringEncoding ComplexityTheory
open SchedulingToMinimizeWeightedCompletionTime (SchedulingToMinimizeWeightedCompletionTimeInstance
  Task taskLength weight running weightedCompletionTime
  SchedulingToMinimizeWeightedCompletionTimeFeasible)
open Partition (PartitionFeasible)
open Finset

-- The reduction starts from PARTITION. A positive entry `a` becomes a job of length and weight
-- `2 a`, and `m - 2` blocking jobs of length and weight `S`, the sum of the entries, fill the
-- other processors. Every job has weight equal to its length, so a processor that runs jobs of
-- total length `L` back to back from time `0` costs `(L² + Σ l²) / 2`. Every schedule costs at
-- least `(m S² + Σ l²) / 2`, the value when every processor carries length `S`, and only such
-- schedules reach it; the two processors left by the blocking jobs then split the entries.

/-! ### The instance -/

-- The positive entries.
private abbrev pos (xs : List ℕ) : List ℕ := xs.filter (0 < ·)

-- One job of length and weight `2 a` per positive entry `a`, then `m - 2` blocking jobs of length
-- and weight `xs.sum`.
private def jobsOf (m : ℕ) (xs : List ℕ) : List (ℕ × ℕ) :=
  ((pos xs).map fun a => (2 * a, 2 * a)) ++ List.replicate (m - 2) (xs.sum, xs.sum)

-- The bound `(m - 1) S² + 2 Σ a²` with `S = xs.sum`.
private def bound (m : ℕ) (xs : List ℕ) : ℕ :=
  (m - 1) * (xs.sum * xs.sum) + 2 * (xs.map fun a => a * a).sum

-- The instance built from the PARTITION entries `xs`; without positive entries it is a fixed
-- yes-instance.
private def target (m : ℕ) (xs : List ℕ) : SchedulingToMinimizeWeightedCompletionTimeInstance :=
  if xs.sum = 0 then (m, [], 1) else (m, jobsOf m xs, bound m xs)

private theorem target_wellFormed {m : ℕ} (hm : 2 ≤ m) (xs : List ℕ) :
    WellFormed m (target m xs) := by
  unfold target
  split_ifs with h
  · exact ⟨⟨by omega, by simp, Nat.one_pos⟩, rfl⟩
  · refine ⟨⟨by omega, fun p hp => ?_, ?_⟩, rfl⟩
    · simp only [jobsOf, List.mem_append, List.mem_map, List.mem_filter, List.mem_replicate,
        decide_eq_true_eq] at hp
      rcases hp with ⟨a, ⟨-, ha⟩, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨Nat.pos_of_ne_zero h, Nat.pos_of_ne_zero h⟩
    · have hS : 0 < xs.sum * xs.sum := Nat.mul_pos (Nat.pos_of_ne_zero h) (Nat.pos_of_ne_zero h)
      have hm1 : 0 < m - 1 := by omega
      change 0 < bound m xs
      exact Nat.lt_of_lt_of_le (Nat.mul_pos hm1 hS) (Nat.le_add_right _ _)

/-! ### Costs through the running jobs -/

private theorem twice_sum_succ (S : ℕ) : 2 * ∑ u ∈ range S, (u + 1) = S * (S + 1) := by
  have h := sum_range_id_mul_two (S + 1)
  rw [sum_range_succ', Nat.add_zero, Nat.add_sub_cancel] at h
  linarith

-- For a task of length `l` starting at `s`, twice its weighted completion time plus its length is
-- twice the sum of `u + 1` over its running times plus `l²`.
private theorem task_identity (s l : ℕ) :
    2 * ((s + l) * l) + l = 2 * ∑ u ∈ Ico s (s + l), (u + 1) + l * l := by
  have h : ∑ u ∈ Ico s (s + l), (u + 1) = l * s + ∑ j ∈ range l, (j + 1) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      sum_congr rfl fun j _ => (Nat.add_assoc s j 1 : s + j + 1 = s + (j + 1)), sum_add_distrib,
      sum_const, card_range, smul_eq_mul]
  rw [h]
  nlinarith [twice_sum_succ l]

-- Summing a function of the time over the running times of all tasks.
private theorem sum_running (i : SchedulingToMinimizeWeightedCompletionTimeInstance)
    (σ : Task i → ℕ) {H : ℕ} (hH : ∀ t, σ t + taskLength i t ≤ H) (f : ℕ → ℕ) :
    ∑ u ∈ range H, f u * (running i σ u).card =
      ∑ t, ∑ u ∈ Ico (σ t) (σ t + taskLength i t), f u := by
  simp only [running, card_filter, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_filter]
  congr 1
  ext u
  simp only [mem_filter, mem_range, mem_Ico]
  have := hH t
  omega

private theorem cost_identity (i : SchedulingToMinimizeWeightedCompletionTimeInstance)
    (σ : Task i → ℕ) {H : ℕ} (hw : ∀ t, weight i t = taskLength i t)
    (hH : ∀ t, σ t + taskLength i t ≤ H) :
    2 * weightedCompletionTime i σ + ∑ t, taskLength i t =
      2 * ∑ u ∈ range H, (u + 1) * (running i σ u).card +
        ∑ t, taskLength i t * taskLength i t := by
  have h : ∀ t, 2 * ((σ t + taskLength i t) * weight i t) + taskLength i t =
      2 * ∑ u ∈ Ico (σ t) (σ t + taskLength i t), (u + 1) + taskLength i t * taskLength i t :=
    fun t => by rw [hw]; exact task_identity _ _
  rw [weightedCompletionTime, mul_sum, ← sum_add_distrib, sum_congr rfl fun t _ => h t,
    sum_add_distrib, ← mul_sum, sum_running i σ hH]

private theorem work_identity (i : SchedulingToMinimizeWeightedCompletionTimeInstance)
    (σ : Task i → ℕ) {H : ℕ} (hH : ∀ t, σ t + taskLength i t ≤ H) :
    ∑ u ∈ range H, (running i σ u).card = ∑ t, taskLength i t := by
  have h := sum_running i σ hH (fun _ => 1)
  simp only [one_mul, sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h
  rw [h]
  exact sum_congr rfl fun t _ => by omega

-- At most `m` units of work at each time, `m S` in total: the weighted times are smallest when
-- all work is done by time `S`, and the excess bounds the work after `S`.
private theorem spread_lower {r : ℕ → ℕ} {m S H : ℕ} (hr : ∀ u, r u ≤ m)
    (hsum : ∑ u ∈ range H, r u = m * S) (hSH : S ≤ H) :
    m * (S * (S + 1)) + 2 * ∑ u ∈ Ico S H, r u ≤ 2 * ∑ u ∈ range H, (u + 1) * r u := by
  rw [← sum_range_add_sum_Ico _ hSH] at hsum ⊢
  -- Before `S`, a missing unit of work costs at most `S`; after `S`, a unit costs at least `S + 1`.
  have early : m * ∑ u ∈ range S, (u + 1) ≤
      ∑ u ∈ range S, (u + 1) * r u + S * ∑ u ∈ range S, (m - r u) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    have h₁ := hr u
    have h₂ : u + 1 ≤ S := mem_range.1 hu
    have h₃ : (u + 1) * (m - r u) ≤ S * (m - r u) := Nat.mul_le_mul_right _ h₂
    have h₄ : (u + 1) * m = (u + 1) * r u + (u + 1) * (m - r u) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' h₁]
    rw [Nat.mul_comm m]
    omega
  have late : (S + 1) * ∑ u ∈ Ico S H, r u ≤ ∑ u ∈ Ico S H, (u + 1) * r u := by
    rw [mul_sum]
    exact sum_le_sum fun u hu => Nat.mul_le_mul_right _ (by have := (mem_Ico.1 hu).1; omega)
  have missing : ∑ u ∈ range S, (m - r u) = ∑ u ∈ Ico S H, r u := by
    have h : ∑ u ∈ range S, (m - r u) + ∑ u ∈ range S, r u = S * m := by
      rw [← sum_add_distrib, sum_congr rfl fun u _ => Nat.sub_add_cancel (hr u), sum_const,
        card_range, smul_eq_mul]
    rw [Nat.mul_comm] at hsum
    omega
  have gauss := twice_sum_succ S
  rw [missing] at early
  nlinarith [early, late, gauss]

private theorem spread_upper {r : ℕ → ℕ} {m S : ℕ} (hr : ∀ u, r u ≤ m) :
    2 * ∑ u ∈ range S, (u + 1) * r u ≤ m * (S * (S + 1)) := by
  calc 2 * ∑ u ∈ range S, (u + 1) * r u ≤ 2 * ∑ u ∈ range S, (u + 1) * m :=
        Nat.mul_le_mul_left _ (sum_le_sum fun u _ => Nat.mul_le_mul_left _ (hr u))
    _ = m * (2 * ∑ u ∈ range S, (u + 1)) := by rw [← sum_mul]; ring
    _ = m * (S * (S + 1)) := by rw [twice_sum_succ]

/-! ### Two lanes from a double cover -/

-- Jobs inside `[0, T)` that cover every time before `T` exactly twice split into a part of total
-- length `T` and the rest. Merge a job ending at `t < T` with a job starting at `t`.
private theorem split_lanes {ι : Type} (σ : ι → ℕ) (T : ℕ) :
    ∀ (n : ℕ) (F : Finset ι) (l : ι → ℕ), F.card = n → (∀ t ∈ F, 0 < l t) →
      (∀ t ∈ F, σ t + l t ≤ T) →
      (∀ u < T, (F.filter fun t => σ t ≤ u ∧ u < σ t + l t).card = 2) →
      ∃ A ⊆ F, ∑ t ∈ A, l t = T := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F l hn hpos hend hdepth
  by_cases hT : T = 0
  · exact ⟨∅, empty_subset _, by simp [hT]⟩
  -- A job starts at time `0`.
  obtain ⟨x, hx⟩ : (F.filter fun t => σ t ≤ 0 ∧ 0 < σ t + l t).Nonempty :=
    card_pos.1 (by rw [hdepth 0 (by omega)]; omega)
  obtain ⟨hxF, hx0, -⟩ := mem_filter.1 hx
  have hσx : σ x = 0 := by omega
  have hpx := hpos x hxF
  by_cases hxT : l x = T
  · exact ⟨{x}, singleton_subset_iff.2 hxF, by simp [hxT]⟩
  have hlx : l x < T := by have := hend x hxF; omega
  -- Another job starts when it ends: otherwise three jobs would run just before.
  obtain ⟨z, hzF, hz⟩ : ∃ z ∈ F, σ z = l x := by
    by_contra hno
    push Not at hno
    have hsub : (F.filter fun t => σ t ≤ l x ∧ l x < σ t + l t) ⊆
        (F.filter fun t => σ t ≤ l x - 1 ∧ l x - 1 < σ t + l t).erase x := by
      intro t ht
      obtain ⟨htF, ht₁, ht₂⟩ := mem_filter.1 ht
      have := hno t htF
      refine mem_erase.2 ⟨?_, mem_filter.2 ⟨htF, by omega, by omega⟩⟩
      rintro rfl
      omega
    have h := card_le_card hsub
    rw [card_erase_of_mem (mem_filter.2 ⟨hxF, by omega, by omega⟩), hdepth _ hlx,
      hdepth _ (by omega)] at h
    omega
  have hzx : z ≠ x := by
    rintro rfl
    omega
  -- Merge the two jobs into one starting at `0`.
  let l' : ι → ℕ := fun t => if t = x then l x + l z else l t
  have hl'x : l' x = l x + l z := by simp [l']
  have hl' : ∀ t, t ≠ x → l' t = l t := fun t ht => by simp [l', ht]
  obtain ⟨A, hAF, hA⟩ := ih (n - 1) (by have := card_pos.2 ⟨x, hxF⟩; omega) (F.erase z) l'
    (by rw [card_erase_of_mem hzF, hn])
    (fun t ht => by
      by_cases htx : t = x
      · rw [htx, hl'x]; omega
      · rw [hl' t htx]; exact hpos t (mem_of_mem_erase ht))
    (fun t ht => by
      by_cases htx : t = x
      · rw [htx, hl'x, hσx]; have := hend z hzF; omega
      · rw [hl' t htx]; exact hend t (mem_of_mem_erase ht))
    (fun u hu => by
      rw [← hdepth u hu]
      by_cases hux : u < l x
      · congr 1
        ext t
        simp only [mem_filter, mem_erase]
        by_cases htx : t = x
        · rw [htx, hl'x, hσx]
          exact ⟨fun h => ⟨h.1.2, by omega, by omega⟩,
            fun h => ⟨⟨hzx.symm, h.1⟩, by omega, by omega⟩⟩
        · rw [hl' t htx]
          by_cases htz : t = z
          · rw [htz]
            exact ⟨fun h => absurd rfl h.1.1, fun h => by omega⟩
          · exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨htz, h.1⟩, h.2⟩⟩
      · -- From `l x` on, the merged job runs exactly when `z` runs.
        rw [← card_map (Equiv.swap x z).toEmbedding]
        congr 1
        ext t
        simp only [mem_map_equiv, mem_filter, mem_erase, Equiv.symm_swap]
        by_cases htx : t = x
        · rw [htx, Equiv.swap_apply_left]
          exact ⟨fun h => absurd rfl h.1.1, fun h => by omega⟩
        · by_cases htz : t = z
          · rw [htz, Equiv.swap_apply_right, hl'x, hσx]
            exact ⟨fun h => ⟨hzF, by omega, by omega⟩,
              fun h => ⟨⟨hzx.symm, hxF⟩, by omega, by omega⟩⟩
          · rw [Equiv.swap_apply_of_ne_of_ne htx htz, hl' t htx]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨htz, h.1⟩, h.2⟩⟩)
  have hzA : z ∉ A := fun h => (mem_erase.1 (hAF h)).1 rfl
  have hrest : ∀ B : Finset ι, x ∉ B → ∑ t ∈ B, l' t = ∑ t ∈ B, l t :=
    fun B hB => sum_congr rfl fun t ht => hl' t fun h => hB (h ▸ ht)
  by_cases hxA : x ∈ A
  · refine ⟨insert z A, insert_subset hzF (hAF.trans (erase_subset _ _)), ?_⟩
    rw [sum_insert hzA, ← hA, ← add_sum_erase A l hxA, ← add_sum_erase A l' hxA, hl'x,
      hrest _ (notMem_erase x A)]
    omega
  · exact ⟨A, hAF.trans (erase_subset _ _), by rw [← hA, hrest A hxA]⟩

/-! ### The jobs of the instance -/

private theorem sum_pos (xs : List ℕ) : (pos xs).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : 0 < a
    · simp [pos, ha, ← ih]
    · simp [pos, ha, ← ih]
      omega

private theorem sum_sq_pos (xs : List ℕ) :
    ((pos xs).map fun a => a * a).sum = (xs.map fun a => a * a).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : 0 < a
    · simp [pos, ha, ← ih]
    · simp [pos, ha, ← ih]
      omega

private theorem pos_getD {xs : List ℕ} {j : ℕ} (hj : j < (pos xs).length) :
    0 < (pos xs).getD j 0 := by
  rw [List.getD_eq_getElem _ _ hj]
  have h := List.getElem_mem hj
  simp only [pos, List.mem_filter, decide_eq_true_eq] at h
  exact h.2

-- The length of a task: `2 a` for the positive entry `a` at its position, `S` for a blocking job.
private theorem taskLength_jobsOf (m K : ℕ) (xs : List ℕ) (t : Task (m, jobsOf m xs, K)) :
    taskLength (m, jobsOf m xs, K) t =
      if t.val < (pos xs).length then 2 * (pos xs).getD t.val 0 else xs.sum := by
  have e : taskLength (m, jobsOf m xs, K) t = ((jobsOf m xs)[t.val]'t.isLt).1 := rfl
  rw [e]
  simp only [jobsOf, List.getElem_append, List.length_map, List.getElem_map,
    List.getElem_replicate]
  split_ifs with h
  · simp [List.getElem?_eq_getElem h]
  · rfl

private theorem weight_jobsOf (m K : ℕ) (xs : List ℕ) (t : Task (m, jobsOf m xs, K)) :
    weight (m, jobsOf m xs, K) t = taskLength (m, jobsOf m xs, K) t := by
  have h : ∀ q ∈ jobsOf m xs, q.2 = q.1 := by
    intro q hq
    simp only [jobsOf, List.mem_append, List.mem_map, List.mem_replicate] at hq
    rcases hq with ⟨a, -, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  exact h _ (List.get_mem _ _)

private theorem taskLength_pos {m K : ℕ} {xs : List ℕ} (hS : xs.sum ≠ 0)
    (t : Task (m, jobsOf m xs, K)) : 0 < taskLength (m, jobsOf m xs, K) t := by
  rw [taskLength_jobsOf]
  split_ifs with h
  · have := pos_getD h
    omega
  · omega

-- A sum over the tasks splits into the positive entries and the blocking jobs.
private theorem sum_tasks (m K : ℕ) (xs : List ℕ) (g : ℕ → ℕ) :
    ∑ t : Task (m, jobsOf m xs, K), g (taskLength (m, jobsOf m xs, K) t) =
      ((pos xs).map fun a => g (2 * a)).sum + (m - 2) * g xs.sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn ((fun q : ℕ × ℕ => g q.1) ∘ (jobsOf m xs).get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]
  simp [jobsOf, List.sum_replicate, Function.comp_def]

private theorem sum_length_jobsOf (k K : ℕ) (xs : List ℕ) :
    ∑ t, taskLength (k + 2, jobsOf (k + 2) xs, K) t = (k + 2) * xs.sum := by
  have h := sum_tasks (k + 2) K xs id
  have e : ∀ l : List ℕ, (l.map fun a => 2 * a).sum = 2 * l.sum := fun l => by
    induction l <;> simp_all [Nat.mul_add]
  simp only [id, e, sum_pos, Nat.add_sub_cancel] at h
  rw [h]
  ring

private theorem sum_sq_jobsOf (k K : ℕ) (xs : List ℕ) :
    ∑ t, taskLength (k + 2, jobsOf (k + 2) xs, K) t * taskLength (k + 2, jobsOf (k + 2) xs, K) t =
      4 * (xs.map fun a => a * a).sum + k * (xs.sum * xs.sum) := by
  have h := sum_tasks (k + 2) K xs fun l => l * l
  have e : ∀ a : ℕ, 2 * a * (2 * a) = 4 * (a * a) := fun a => by ring
  simp only [e, List.sum_map_mul_left, sum_sq_pos, Nat.add_sub_cancel] at h
  exact h

private theorem card_blocking (m K : ℕ) (xs : List ℕ) :
    (univ.filter fun t : Task (m, jobsOf m xs, K) => (pos xs).length ≤ t.val).card = m - 2 := by
  rw [← card_map Fin.valEmbedding]
  have h : (univ.filter fun t : Task (m, jobsOf m xs, K) => (pos xs).length ≤ t.val).map
      Fin.valEmbedding = Ico (pos xs).length ((pos xs).length + (m - 2)) := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have := t.isLt
      simp only [jobsOf, List.length_append, List.length_map, List.length_replicate] at this
      exact ⟨ht, this⟩
    · intro h
      exact ⟨⟨j, by simp only [jobsOf, List.length_append, List.length_map,
        List.length_replicate]; omega⟩, h.1, rfl⟩
  rw [h, Nat.card_Ico]
  omega

-- Later jobs of a lane start after the earlier ones end.
private theorem prefix_le (g : ℕ → ℕ) (L : ℕ → Prop) [DecidablePred L] {a b : ℕ} (hab : a < b)
    (ha : L a) : ∑ j ∈ (range a).filter L, g j + g a ≤ ∑ j ∈ (range b).filter L, g j := by
  rw [Nat.add_comm, ← sum_insert (s := (range a).filter L) (by simp)]
  refine sum_le_sum_of_subset fun j hj => ?_
  simp only [mem_insert, mem_filter, mem_range] at hj ⊢
  rcases hj with rfl | ⟨hj, hL⟩
  · exact ⟨hab, ha⟩
  · exact ⟨by omega, hL⟩

/-! ### Correctness -/

private theorem partition_of_feasible {m : ℕ} (hm : 2 ≤ m) {xs : List ℕ} (hS : xs.sum ≠ 0)
    (h : SchedulingToMinimizeWeightedCompletionTimeFeasible (m, jobsOf m xs, bound m xs)) :
    PartitionFeasible xs := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  set i : SchedulingToMinimizeWeightedCompletionTimeInstance := (k + 2, jobsOf (k + 2) xs,
    bound (k + 2) xs) with hi
  obtain ⟨σ, hcap, hcost⟩ := h
  set S := xs.sum with hSdef
  set n := (pos xs).length with hn
  have hr : ∀ u, (running i σ u).card ≤ k + 2 := hcap
  have hlen : ∑ t, taskLength i t = (k + 2) * S := sum_length_jobsOf _ _ xs
  have hsq : ∑ t, taskLength i t * taskLength i t =
      4 * (xs.map fun a => a * a).sum + k * (S * S) := sum_sq_jobsOf _ _ xs
  -- Run the cost identity up to a time after every job.
  let H := ∑ t, (σ t + taskLength i t)
  have hH : ∀ t, σ t + taskLength i t ≤ H := fun t =>
    single_le_sum (f := fun t => σ t + taskLength i t) (fun _ _ => Nat.zero_le _) (mem_univ t)
  have hwork : ∑ u ∈ range H, (running i σ u).card = (k + 2) * S := by
    rw [work_identity i σ hH, hlen]
  have hid := cost_identity i σ (weight_jobsOf _ _ xs) hH
  rw [hlen, hsq] at hid
  have hSH : S ≤ H := by
    have h : ∑ u ∈ range H, (running i σ u).card ≤ ∑ u ∈ range H, (k + 2) :=
      sum_le_sum fun u _ => hr u
    rw [hwork, sum_const, card_range, smul_eq_mul] at h
    nlinarith
  have hlow := spread_lower hr hwork hSH
  have hK : weightedCompletionTime i σ ≤ bound (k + 2) xs := hcost
  unfold bound at hK
  rw [show k + 2 - 1 = k + 1 by omega] at hK
  -- No job runs at time `S` or later.
  have hlate : ∑ u ∈ Ico S H, (running i σ u).card = 0 := by
    rw [← hSdef] at hK
    have e : (k + 2) * (S * (S + 1)) = (k + 2) * (S * S) + (k + 2) * S := by ring
    have key : 2 * ∑ u ∈ Ico S H, (running i σ u).card ≤ 0 := by nlinarith [hid, hlow, hK, e]
    omega
  have hend : ∀ t, σ t + taskLength i t ≤ S := by
    intro t
    by_contra hlt
    have hp : 0 < taskLength i t := taskLength_pos hS t
    have hmem : t ∈ running i σ (σ t + taskLength i t - 1) := by
      simp only [running, mem_filter, mem_univ, true_and]
      omega
    have h₁ : (running i σ (σ t + taskLength i t - 1)).card ≤
        ∑ u ∈ Ico S H, (running i σ u).card :=
      single_le_sum (f := fun u => (running i σ u).card) (fun _ _ => Nat.zero_le _)
        (mem_Ico.2 ⟨by omega, by have := hH t; omega⟩)
    have h₂ := card_pos.2 ⟨t, hmem⟩
    omega
  -- So `k + 2` jobs run at every time before `S`.
  have hfull : ∀ u < S, (running i σ u).card = k + 2 := by
    have hsumS : ∑ u ∈ range S, (running i σ u).card = (k + 2) * S := by
      rw [← hwork, ← sum_range_add_sum_Ico _ hSH, hlate, Nat.add_zero]
    intro u hu
    by_contra hne
    have h := sum_lt_sum (s := range S) (fun v _ => hr v)
      ⟨u, mem_range.2 hu, lt_of_le_of_ne (hr u) hne⟩
    rw [sum_const, card_range, smul_eq_mul, hsumS] at h
    linarith
  -- The blocking jobs run from `0` to `S`, so two other jobs run at every time before `S`.
  let F := univ.filter fun t : Task i => t.val < n
  have hdepth : ∀ u < S, (F.filter fun t => σ t ≤ u ∧ u < σ t + taskLength i t).card = 2 := by
    intro u hu
    have hsplit := card_filter_add_card_filter_not (s := running i σ u)
      (fun t : Task i => t.val < n)
    have e₁ : (running i σ u).filter (fun t : Task i => t.val < n) =
        F.filter fun t => σ t ≤ u ∧ u < σ t + taskLength i t := by
      ext t
      simp only [running, F, mem_filter, mem_univ, true_and]
      tauto
    have e₂ : (running i σ u).filter (fun t : Task i => ¬ t.val < n) =
        univ.filter fun t : Task i => n ≤ t.val := by
      ext t
      simp only [running, mem_filter, mem_univ, true_and, not_lt]
      constructor
      · exact fun h => h.2
      · intro h
        have hl : taskLength i t = S := by
          rw [taskLength_jobsOf]
          simp only [show ¬ t.val < (pos xs).length by omega, ↓reduceIte, hSdef]
        have := hend t
        exact ⟨⟨by omega, by omega⟩, h⟩
    rw [e₁, e₂, card_blocking, hfull u hu] at hsplit
    omega
  obtain ⟨A, hAF, hA⟩ := split_lanes σ S _ F (taskLength i) rfl
    (fun t _ => taskLength_pos hS t) (fun t _ => hend t) hdepth
  -- Back to the entries.
  have hAn : ∀ t ∈ A, t.val < n := fun t ht => (mem_filter.1 (hAF ht)).2
  obtain ⟨s, hs, hssum⟩ := (List.exists_sublist_map_sum_eq_iff (List.range (pos xs).length)
    List.nodup_range (fun j => (pos xs).getD j 0) _).2 ⟨A.image Fin.val, fun j hj => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hj
      exact List.mem_range.2 (hAn t ht), rfl⟩
  rw [Cslib.Complexity.Karp.EmitClique.map_getD_range] at hs
  refine ⟨s, hs.trans List.filter_sublist, ?_⟩
  rw [hssum, sum_image (fun a _ b _ h => Fin.ext h), ← hSdef, ← hA, sum_mul]
  refine sum_congr rfl fun t ht => ?_
  have ht' : t.val < (pos xs).length := hAn t ht
  rw [taskLength_jobsOf]
  simp only [ht', ↓reduceIte]
  ring

private theorem feasible_of_partition {m : ℕ} (hm : 2 ≤ m) {xs : List ℕ}
    (h : PartitionFeasible xs) :
    SchedulingToMinimizeWeightedCompletionTimeFeasible (m, jobsOf m xs, bound m xs) := by
  classical
  obtain ⟨s, hs, hsum⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  set i : SchedulingToMinimizeWeightedCompletionTimeInstance := (k + 2, jobsOf (k + 2) xs,
    bound (k + 2) xs) with hi
  set n := (pos xs).length with hn
  let y : ℕ → ℕ := fun j => (pos xs).getD j 0
  -- The entries of `s` give the first lane, the other positive entries the second.
  obtain ⟨A, hA, hAsum⟩ := (List.exists_sublist_map_sum_eq_iff (List.range (pos xs).length)
    List.nodup_range (fun j => (pos xs).getD j 0) (pos s).sum).1
      ⟨pos s, by rw [Cslib.Complexity.Karp.EmitClique.map_getD_range]; exact hs.filter _, rfl⟩
  have hAS : 2 * ∑ j ∈ A, y j = xs.sum := by
    change 2 * ∑ j ∈ A, (pos xs).getD j 0 = _
    rw [hAsum, sum_pos]
    omega
  have htot : ∑ j ∈ range n, y j = xs.sum := by
    rw [← sum_pos xs, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    exact congrArg List.sum (Cslib.Complexity.Karp.EmitClique.map_getD_range (pos xs) 0)
  let lane : ℕ → Finset ℕ := fun c => (range n).filter fun j => (j ∈ A ↔ c ∈ A)
  have hlane : ∀ c, 2 * ∑ j ∈ lane c, y j = xs.sum := by
    intro c
    by_cases hc : c ∈ A
    · have e : lane c = A := by
        ext j
        simp only [lane, mem_filter, mem_range, hc, iff_true]
        exact ⟨fun h => h.2, fun h => ⟨List.mem_range.1 (hA j h), h⟩⟩
      rw [e, hAS]
    · have e := sum_filter_add_sum_filter_not (range n) (· ∈ A) y
      have e' : (range n).filter (· ∈ A) = A := by
        ext j
        simp only [mem_filter, mem_range]
        exact ⟨fun h => h.2, fun h => ⟨List.mem_range.1 (hA j h), h⟩⟩
      have e'' : (range n).filter (fun j => j ∉ A) = lane c := by
        ext j
        simp only [lane, mem_filter, mem_range, hc, iff_false]
      rw [e', e'', htot] at e
      omega
  -- A job of the positive entries starts after the earlier jobs of its lane.
  let σ : Task i → ℕ := fun t =>
    if t.val < n then ∑ j ∈ (range t.val).filter (fun j => (j ∈ A ↔ t.val ∈ A)), 2 * y j else 0
  have hlenP : ∀ t : Task i, t.val < n → taskLength i t = 2 * y t.val := fun t ht => by
    have ht' : t.val < (pos xs).length := ht
    rw [taskLength_jobsOf]
    simp [ht', y]
  have hlenB : ∀ t : Task i, ¬ t.val < n → taskLength i t = xs.sum := fun t ht => by
    have ht' : ¬ t.val < (pos xs).length := ht
    rw [taskLength_jobsOf]
    simp [ht']
  have hσ : ∀ t : Task i, t.val < n →
      σ t = ∑ j ∈ (range t.val).filter (fun j => (j ∈ A ↔ t.val ∈ A)), 2 * y j :=
    fun t ht => by simp [σ, ht]
  have hend : ∀ t : Task i, σ t + taskLength i t ≤ xs.sum := by
    intro t
    by_cases ht : t.val < n
    · rw [hσ t ht, hlenP t ht, ← hlane t.val, mul_sum]
      have := prefix_le (fun j => 2 * y j) (fun j => j ∈ A ↔ t.val ∈ A) ht Iff.rfl
      rwa [show (range n).filter (fun j => j ∈ A ↔ t.val ∈ A) = lane t.val from rfl] at this
    · rw [hlenB t ht]
      simp [σ, ht]
  have hcap : ∀ u, (running i σ u).card ≤ k + 2 := by
    -- At most one job of each lane and the `k` blocking jobs run at a time.
    intro u
    let P : Task i → Prop := fun t => σ t ≤ u ∧ u < σ t + taskLength i t
    have one : ∀ c : Prop, [DecidablePred fun t : Task i => t.val < n ∧ (t.val ∈ A ↔ c)] →
        ((univ.filter fun t : Task i => t.val < n ∧ (t.val ∈ A ↔ c)).filter P).card ≤ 1 := by
      intro c _
      refine card_le_one.2 fun a ha b hb => ?_
      simp only [mem_filter, mem_univ, true_and, P] at ha hb
      by_contra hab
      have hlt : ∀ a b : Task i, a.val < n ∧ (a.val ∈ A ↔ c) → b.val < n ∧ (b.val ∈ A ↔ c) →
          a.val < b.val → σ a + taskLength i a ≤ σ b := by
        intro a b ha hb hab
        have e : (range b.val).filter (fun j => j ∈ A ↔ b.val ∈ A) =
            (range b.val).filter (fun j => j ∈ A ↔ a.val ∈ A) :=
          filter_congr fun j _ => by rw [ha.2, hb.2]
        rw [hσ a ha.1, hσ b hb.1, hlenP a ha.1, e]
        exact prefix_le (fun j => 2 * y j) (fun j => j ∈ A ↔ a.val ∈ A) hab Iff.rfl
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · have := hlt a b ha.1 hb.1 h
        omega
      · have := hlt b a hb.1 ha.1 h
        omega
    have hsub : running i σ u ⊆
        ((univ.filter fun t : Task i => t.val < n ∧ (t.val ∈ A ↔ True)).filter P ∪
          (univ.filter fun t : Task i => t.val < n ∧ (t.val ∈ A ↔ False)).filter P) ∪
          univ.filter fun t : Task i => n ≤ t.val := by
      intro t ht
      simp only [running, mem_filter, mem_univ, true_and, mem_union, P] at ht ⊢
      by_cases htn : t.val < n
      · by_cases htA : t.val ∈ A
        · exact Or.inl (Or.inl ⟨⟨htn, by simp [htA]⟩, ht⟩)
        · exact Or.inl (Or.inr ⟨⟨htn, by simp [htA]⟩, ht⟩)
      · exact Or.inr (by omega)
    calc (running i σ u).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ 1 + 1 + k := by
        have h₁ := one True
        have h₂ := one False
        have h₃ : (univ.filter fun t : Task i => n ≤ t.val).card = k + 2 - 2 :=
          card_blocking (k + 2) (bound (k + 2) xs) xs
        have h₄ := card_union_le ((univ.filter fun t : Task i => t.val < n ∧
          (t.val ∈ A ↔ True)).filter P) ((univ.filter fun t : Task i => t.val < n ∧
          (t.val ∈ A ↔ False)).filter P)
        omega
      _ = k + 2 := by ring
  refine ⟨σ, hcap, ?_⟩
  -- The cost through the running jobs.
  change weightedCompletionTime i σ ≤ bound (k + 2) xs
  have hid := cost_identity i σ (weight_jobsOf _ _ xs) hend
  have hlen : ∑ t, taskLength i t = (k + 2) * xs.sum := sum_length_jobsOf _ _ xs
  have hsq : ∑ t, taskLength i t * taskLength i t =
      4 * (xs.map fun a => a * a).sum + k * (xs.sum * xs.sum) := sum_sq_jobsOf _ _ xs
  rw [hlen, hsq] at hid
  have hup := spread_upper (r := fun u => (running i σ u).card) (m := k + 2) (S := xs.sum) hcap
  have e : (k + 2) * (xs.sum * (xs.sum + 1)) = (k + 2) * (xs.sum * xs.sum) + (k + 2) * xs.sum := by
    ring
  unfold bound
  rw [show k + 2 - 1 = k + 1 by omega]
  nlinarith [hid, hup, e]

private theorem target_correct {m : ℕ} (hm : 2 ≤ m) (xs : List ℕ) :
    (WellFormed m (target m xs) ∧
      SchedulingToMinimizeWeightedCompletionTimeFeasible (target m xs)) ↔
      PartitionFeasible xs := by
  rw [and_iff_right (target_wellFormed hm xs)]
  unfold target
  split_ifs with h
  · -- Without positive entries both sides hold.
    refine ⟨fun _ => ⟨[], List.nil_sublist _, by simp [h]⟩, fun _ => ⟨fun _ => 0, fun u => ?_, ?_⟩⟩
    · simp [running]
    · simp [weightedCompletionTime]
  · exact ⟨partition_of_feasible hm h, feasible_of_partition hm⟩

/-! ### The reduction is polynomial-time -/

open Cslib.Complexity.PolynomialEncoding in
-- The sum of a list of numbers is the target field of the PARTITION-to-SUBSET-SUM map.
private theorem polyRaw_sum : PolyRaw fun xs : List ℕ => xs.sum := by
  refine ⟨fun x => FrameLoop.firstFrame (Partition.reduceToSubsetSum x),
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp FrameLoop.polyFirstFrame,
    fun xs => ?_⟩
  simp only [Partition.reduceToSubsetSum, bitDecode_bitEncode, Cslib.Complexity.Karp.encodeSS,
    FrameLoop.firstFrame_delimit]
  rfl

private theorem flatMap_pos (xs : List ℕ) :
    (xs.flatMap fun a => if 0 < a then [(2 * a, 2 * a)] else []) =
      (pos xs).map fun a => (2 * a, 2 * a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : 0 < a
    · simp [pos, ha, ih]
    · simp [pos, ha, ih]

open Cslib.Complexity.PolynomialEncoding in
private theorem polyRaw_target (m : ℕ) : PolyRaw (target m) := by
  have hS := polyRaw_sum
  have hdouble : PolyRaw fun a : ℕ => 2 * a := PolyRaw.natMul (PolyRaw.const 2) PolyRaw.id
  have hjob : PolyRaw fun p : List ℕ × ℕ =>
      if 0 < p.2 then [(2 * p.2, 2 * p.2)] else ([] : List (ℕ × ℕ)) :=
    (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) PolyRaw.snd) PolyRaw.natLt)
      (PolyRaw.singleton (PolyRaw.pair (PolyRaw.comp PolyRaw.snd hdouble)
        (PolyRaw.comp PolyRaw.snd hdouble))) PolyRaw.nil).congr fun p => by simp
  have hjobs : PolyRaw fun xs : List ℕ => (pos xs).map fun a => (2 * a, 2 * a) :=
    (PolyRaw.listFlatMap PolyRaw.id hjob).congr flatMap_pos
  have hrep : ∀ r, PolyRaw fun xs : List ℕ => List.replicate r (xs.sum, xs.sum) := by
    intro r
    induction r with
    | zero => exact PolyRaw.nil
    | succ r ih => exact (PolyRaw.cons (PolyRaw.pair hS hS) ih).congr fun xs => rfl
  have hsq : PolyRaw fun xs : List ℕ => (xs.map fun a => a * a).sum :=
    PolyRaw.comp (PolyRaw.listMap PolyRaw.id (PolyRaw.natMul PolyRaw.snd PolyRaw.snd)) hS
  have hbound : PolyRaw (bound m) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const (m - 1)) (PolyRaw.natMul hS hS))
      (PolyRaw.natMul (PolyRaw.const 2) hsq)
  have hzero : PolyRaw fun xs : List ℕ => decide (xs.sum = 0) :=
    PolyRaw.comp (PolyRaw.pair hS (PolyRaw.const 0)) PolyRaw.natEq
  refine (PolyRaw.ite hzero (PolyRaw.const (m, [], 1)) (PolyRaw.pair (PolyRaw.const m)
    (PolyRaw.pair (PolyRaw.append hjobs (hrep (m - 2))) hbound))).congr fun xs => ?_
  by_cases h : xs.sum = 0 <;> simp [target, jobsOf, h]

/-- **SAT reduces to SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME for every fixed number `m ≥
2` of processors (`Pm||Σw_iC_i`).** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Lenstra, Rinnooy Kan and Brucker (1977), Theorems 3(b) and
1(c); Garey and Johnson (1979), [SS13], comment. -/
public theorem satDec_polyManyOneRed_parallelFixedMachinesWeightedCompletionTime (m : ℕ)
    (hm : 2 ≤ m) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (parallelFixedMachinesWeightedCompletionTimeDec m) := by
  classical
  obtain ⟨g, hg, eg⟩ := Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨f, hf, ef⟩ := polyRaw_target m
  refine ⟨_, (hg.comp Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum).comp hf,
    fun x => ?_⟩
  -- Every SUBSET-SUM string goes to a canonical PARTITION encoding.
  obtain ⟨xs, hx⟩ : ∃ xs : List ℕ, Partition.reduceFromSubsetSum (g x) = bitEncode xs := by
    unfold Partition.reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  rw [eg, Partition.reduceFromSubsetSum_correct, Function.comp_apply, Function.comp_apply, hx, ef,
    Bool.eq_iff_iff, Partition.partitionDec_bitEncode]
  simp only [parallelFixedMachinesWeightedCompletionTimeDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  exact (target_correct hm xs).symm

end MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime
