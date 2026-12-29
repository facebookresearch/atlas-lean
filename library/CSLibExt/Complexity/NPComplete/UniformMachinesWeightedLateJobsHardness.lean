/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
public import CSLibExt.Computability.Complexity.Karp.SubsetSum
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.CookLevin.InitFamily
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range

/-!
# PARTITION reduces to uniform parallel machine scheduling with weighted late jobs

For every fixed number `m ≥ 1` of machines, PARTITION has a polynomial-time many-one reduction
to `Qm||Σw_iU_i` (`partitionDec_polyManyOneRed_uniformMachinesWeightedLateJobs`).

This reduction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobs

open BitstringEncoding ComplexityTheory Partition
open UniformMachinesReleaseMakespan (completion IsNonOverlapping)
open MultiprocessorSchedulingSpeedFactors (toMultiprocessorScheduling speed)
open MultiprocessorScheduling (Task taskLength)
open Computability (encodeNat decodeNat)

/-! ### The scheduling instance -/

-- The reduction starts from a SUBSET SUM instance `xs` with target `b` and `xs.sum = 2 * b`,
-- and a scale `N > xs.length`. Each item `x` becomes a job with processing time and weight
-- `N * x + 1`; every due date and the bound are `D = N * (b + 1) - 1`. The `m - 1` added jobs
-- have processing time and due date `D` and weight `2 * D + 1`, more than the bound, so each
-- of them is on time, starts at `0` and keeps its machine busy up to `D`. All speeds are `1`.
private def lens (N : ℕ) (xs : List ℕ) : List ℕ := xs.map fun x => N * x + 1

public def inst (m N b : ℕ) (xs : List ℕ) : UniformMachinesWeightedLateJobsInstance :=
  (((lens N xs ++ List.replicate (m - 1) (N * (b + 1) - 1), List.replicate m (1, 1),
      N * (b + 1) - 1),
    xs.map (fun _ => N * (b + 1) - 1) ++ List.replicate (m - 1) (N * (b + 1) - 1)),
    lens N xs ++ List.replicate (m - 1) (2 * (N * (b + 1) - 1) + 1))

-- The jobs of the instance.
private abbrev Job (m N b : ℕ) (xs : List ℕ) : Type :=
  Task (toMultiprocessorScheduling (inst m N b xs).1.1)

private theorem sum_lens (N : ℕ) (xs : List ℕ) : (lens N xs).sum = N * xs.sum + xs.length := by
  induction xs with
  | nil => simp [lens]
  | cons x xs ih =>
    simp only [lens, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    ring

-- Disjoint intervals `[S t, S t + len t)` of positive length inside `[0, hi]` have total length
-- at most `hi`: the job starting last ends by `hi`, and the others end before it starts.
private theorem capacity {ι : Type} (S len : ι → ℚ) :
    ∀ (k : ℕ) (I : Finset ι) (hi : ℚ), I.card = k → 0 ≤ hi →
      (∀ t ∈ I, 0 < len t) → (∀ t ∈ I, 0 ≤ S t) → (∀ t ∈ I, S t + len t ≤ hi) →
      (∀ t ∈ I, ∀ u ∈ I, t ≠ u → S t + len t ≤ S u ∨ S u + len u ≤ S t) →
      ∑ t ∈ I, len t ≤ hi := by
  classical
  intro k
  induction k with
  | zero =>
    intro I hi hk h0 _ _ _ _
    rw [Finset.card_eq_zero.mp hk, Finset.sum_empty]
    exact h0
  | succ k ih =>
    intro I hi hk _ hpos hlo hhi hsep
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image I S hne
    rw [← Finset.add_sum_erase I len hu]
    have hrest := ih (I.erase u) (S u) (by rw [Finset.card_erase_of_mem hu]; omega) (hlo u hu)
      (fun t ht => hpos t (Finset.mem_of_mem_erase ht))
      (fun t ht => hlo t (Finset.mem_of_mem_erase ht))
      (fun t ht => by
        have htu := Finset.ne_of_mem_erase ht
        have ht' := Finset.mem_of_mem_erase ht
        rcases hsep t ht' u hu htu with h | h
        · exact h
        · have := hmax t ht'
          have := hpos u hu
          linarith)
      (fun t ht v hv h => hsep t (Finset.mem_of_mem_erase ht) v (Finset.mem_of_mem_erase hv) h)
    have := hhi u hu
    linarith

section Facts

variable {m N b : ℕ} {xs : List ℕ}

private theorem length_jobs :
    (inst m N b xs).1.1.1.length = xs.length + (m - 1) := by
  simp [inst, lens]

private theorem length_speeds : (inst m N b xs).1.1.2.1.length = m := by
  simp [inst]

private theorem job_lt {j : ℕ} (h : j < (inst m N b xs).1.1.1.length) (hj : j < xs.length) :
    (inst m N b xs).1.1.1[j] = N * xs[j] + 1 := by
  simp only [inst]
  rw [List.getElem_append_left (by simpa [lens] using hj)]
  simp [lens]

private theorem job_ge {j : ℕ} (h : j < (inst m N b xs).1.1.1.length) (hj : xs.length ≤ j) :
    (inst m N b xs).1.1.1[j] = N * (b + 1) - 1 := by
  simp only [inst]
  rw [List.getElem_append_right (by simpa [lens] using hj)]
  simp

private theorem speed_one (p : Fin (inst m N b xs).1.1.2.1.length) :
    speed (inst m N b xs).1.1 p = 1 := by
  have h : (inst m N b xs).1.1.2.1.get p = (1, 1) := by
    have := List.get_mem (inst m N b xs).1.1.2.1 p
    simp only [inst, List.mem_replicate] at this
    exact this.2
  unfold speed
  rw [h]
  norm_num

private theorem completion_eq (μ : Job m N b xs →
      Fin (inst m N b xs).1.1.2.1.length)
    (S : Job m N b xs → ℚ)
    (t : Job m N b xs) :
    completion (inst m N b xs).1.1 μ S t = S t + ((inst m N b xs).1.1.1[t.1]'t.2 : ℚ) := by
  simp only [completion, speed_one, div_one, taskLength, toMultiprocessorScheduling]
  rfl

private theorem dueDate_eq (t : Job m N b xs) :
    dueDate (inst m N b xs) t = N * (b + 1) - 1 := by
  have ht : (t : ℕ) < xs.length + (m - 1) := lt_of_lt_of_eq t.2 length_jobs
  simp only [dueDate, inst]
  rw [List.getD_eq_getElem _ _ (by simpa using ht)]
  by_cases h : (t : ℕ) < xs.length
  · rw [List.getElem_append_left (by simpa using h)]
    simp
  · rw [List.getElem_append_right (by simpa using h)]
    simp

private theorem weight_lt (t : Job m N b xs)
    (h : (t : ℕ) < xs.length) : weight (inst m N b xs) t = N * xs[(t : ℕ)] + 1 := by
  simp only [weight, inst, lens]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using h)]
  simp

private theorem weight_ge (t : Job m N b xs)
    (h : xs.length ≤ (t : ℕ)) : weight (inst m N b xs) t = 2 * (N * (b + 1) - 1) + 1 := by
  have ht : (t : ℕ) < xs.length + (m - 1) := lt_of_lt_of_eq t.2 length_jobs
  simp only [weight, inst, lens]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simpa using h)]
  simp

end Facts

/-! ### Correctness of the scheduling instance -/

section Correctness

variable {m N b : ℕ} {xs : List ℕ}

private theorem length_lt_of_task (t : Job m N b xs) :
    (t : ℕ) < xs.length + (m - 1) :=
  lt_of_lt_of_eq t.2 length_jobs

private theorem lens_getD {j : ℕ} (hj : j < xs.length) :
    (lens N xs).getD j 0 = N * xs[j] + 1 := by
  rw [List.getD_eq_getElem _ _ (by simpa [lens] using hj)]
  simp [lens]

private theorem le_of_scaled (hN : 0 < N) {x t : ℕ} (h : N * x + t ≤ N * (b + 1) - 1) :
    x ≤ b := by
  by_contra hx
  have := Nat.mul_le_mul_left N (show b + 1 ≤ x by omega)
  have := Nat.mul_pos hN (show 0 < b + 1 by omega)
  omega

private theorem wellFormed_inst (h2 : 2 ≤ N) : WellFormed m (inst m N b xs) := by
  have hD : 0 < N * (b + 1) - 1 := by
    have := Nat.mul_le_mul h2 (show 1 ≤ b + 1 by omega)
    omega
  refine ⟨⟨?_, by simp [inst], by simp [inst], by simp [inst, lens]⟩, by simp [inst, lens],
    ?_, ?_, hD⟩
  · intro p hp
    simp only [inst, lens, List.mem_append, List.mem_map, List.mem_replicate] at hp
    rcases hp with ⟨x, -, rfl⟩ | ⟨-, rfl⟩ <;> omega
  · intro d hd
    simp only [inst, List.mem_append, List.mem_map, List.mem_replicate] at hd
    rcases hd with ⟨x, -, rfl⟩ | ⟨-, rfl⟩ <;> omega
  · intro w hw
    simp only [inst, lens, List.mem_append, List.mem_map, List.mem_replicate] at hw
    rcases hw with ⟨x, -, rfl⟩ | ⟨-, rfl⟩ <;> omega

-- A balanced split gives a schedule: the chosen items run back to back on machine `0` and
-- end by `N * b + |T| ≤ D`, the other items follow after `D` on that machine and are late
-- with total weight `N * b + n - |T| ≤ D`, and each added job runs alone from time `0`.
private theorem feasible_of_sublist (hm : 1 ≤ m) (hN : xs.length < N) {T : List ℕ}
    (hT : T.Sublist xs) (hsum : xs.sum = 2 * b) (hTb : T.sum = b) :
    UniformMachinesWeightedLateJobsFeasible (inst m N b xs) := by
  have hDe : N * (b + 1) = N * b + N := by ring
  have hTlen := hT.length_le
  have hxs := sum_lens N xs
  have hTs := sum_lens N T
  rw [hsum] at hxs
  rw [hTb] at hTs
  have hNb : N * (2 * b) = 2 * (N * b) := by ring
  obtain ⟨t, -, hwin, hsep⟩ := FlowShop.placeSublist (hT.map (fun x => N * x + 1)) (l := 0)
    (r := N * (b + 1) - 1) (b := N * (b + 1) - 1)
    (d := N * (b + 1) - 1 + ((lens N xs).sum - (lens N T).sum)) le_rfl
    (by
      change 0 + (lens N T).sum ≤ N * (b + 1) - 1
      have := hN
      omega) le_rfl
  replace hwin : ∀ j < xs.length,
      (0 ≤ t.getD j 0 ∧ t.getD j 0 + (lens N xs).getD j 0 ≤ N * (b + 1) - 1) ∨
      (N * (b + 1) - 1 ≤ t.getD j 0 ∧ t.getD j 0 + (lens N xs).getD j 0 ≤
        N * (b + 1) - 1 + ((lens N xs).sum - (lens N T).sum)) :=
    fun j hj => hwin j (by simpa using hj)
  replace hsep : ∀ j < xs.length, ∀ k < xs.length, j < k →
      t.getD j 0 + (lens N xs).getD j 0 ≤ t.getD k 0 ∨
        t.getD k 0 + (lens N xs).getD k 0 ≤ t.getD j 0 :=
    fun j hj k hk => hsep j (by simpa using hj) k (by simpa using hk)
  let μ : Job m N b xs →
      Fin (inst m N b xs).1.1.2.1.length := fun j =>
    if h : (j : ℕ) < xs.length then ⟨0, by rw [length_speeds]; omega⟩
    else ⟨j - xs.length + 1, by have := length_lt_of_task j; rw [length_speeds]; omega⟩
  let S : Job m N b xs → ℚ := fun j =>
    if (j : ℕ) < xs.length then ((t.getD j 0 : ℕ) : ℚ) else 0
  have hjob (j : Job m N b xs) (hj : (j : ℕ) < xs.length) :
      (inst m N b xs).1.1.1[j.1]'j.2 = (lens N xs).getD j 0 := by
    rw [job_lt j.2 hj, lens_getD hj]
  refine ⟨μ, S, ?_, ?_, ?_⟩
  · intro j k hjk hμ
    rw [completion_eq, completion_eq]
    have hne : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
    by_cases hj : (j : ℕ) < xs.length <;> by_cases hk : (k : ℕ) < xs.length
    · simp only [S, hj, hk, ite_true, hjob j hj, hjob k hk]
      rcases lt_or_gt_of_ne hne with h | h
      · exact_mod_cast hsep j hj k hk h
      · exact_mod_cast (hsep k hk j hj h).symm
    · exact absurd (congrArg Fin.val hμ) (by simp [μ, hj, hk])
    · exact absurd (congrArg Fin.val hμ) (by simp [μ, hj, hk])
    · exact absurd (congrArg Fin.val hμ) (by simp [μ, hj, hk]; omega)
  · intro j
    simp only [S]
    split <;> positivity
  · -- Only items placed after `D` are late; their total length is at most `d - D`.
    set late := Finset.univ.filter fun j : Job m N b xs =>
      (dueDate (inst m N b xs) j : ℚ) < completion (inst m N b xs).1.1 μ S j
    have hlate (j : Job m N b xs) (hj : j ∈ late) :
        (j : ℕ) < xs.length ∧ N * (b + 1) - 1 ≤ t.getD j 0 ∧
        t.getD j 0 + (lens N xs).getD j 0 ≤
          N * (b + 1) - 1 + ((lens N xs).sum - (lens N T).sum) := by
      simp only [late, Finset.mem_filter, Finset.mem_univ, true_and, dueDate_eq,
        completion_eq] at hj
      by_cases h : (j : ℕ) < xs.length
      · simp only [S, h, ite_true, hjob j h] at hj
        rcases hwin j h with w | w
        · exfalso
          have : ((t.getD j 0 + (lens N xs).getD j 0 : ℕ) : ℚ) ≤ (N * (b + 1) - 1 : ℕ) := by
            exact_mod_cast w.2
          push_cast at this
          linarith
        · exact ⟨h, w⟩
      · exfalso
        simp only [S, h, ite_false, job_ge j.2 (not_lt.mp h), zero_add] at hj
        exact lt_irrefl _ hj
    have hcap := FlowShop.capacity (idx := late.map Fin.valEmbedding) (t := fun j => t.getD j 0)
      (a := fun j => (lens N xs).getD j 0) (lo := N * (b + 1) - 1)
      (hi := N * (b + 1) - 1 + ((lens N xs).sum - (lens N T).sum))
      (by intro j hj; obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hj; exact (hlate u hu).2.1)
      (by intro j hj; obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hj; exact (hlate u hu).2.2)
      (by
        intro j hj k hk hjk
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hj
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hk
        exact hsep u (hlate u hu).1 v (hlate v hv).1 hjk)
    rw [Finset.sum_map] at hcap
    have hcap' : ∑ j ∈ late, (lens N xs).getD (Fin.valEmbedding j) 0 ≤
        N * (b + 1) - 1 + ((lens N xs).sum - (lens N T).sum) - (N * (b + 1) - 1) := hcap
    have hw : ∑ j ∈ late, weight (inst m N b xs) j =
        ∑ j ∈ late, (lens N xs).getD (Fin.valEmbedding j) 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [weight_lt j (hlate j hj).1]
      exact (lens_getD (hlate j hj).1).symm
    change ∑ j ∈ late, weight (inst m N b xs) j ≤ N * (b + 1) - 1
    rw [hw]
    have := hN
    omega

-- From a schedule of late weight at most `D`: a late added job would already weigh
-- `2 * D + 1`, so every added job is on time, starts at `0` and occupies `[0, D)` on its own
-- machine. An on-time item ends by `D`, so it avoids these `m - 1` machines and runs on the
-- remaining one. With `s` the total of the on-time items and `s'` that of the late ones, the
-- on-time lengths give `N * s + |on time| ≤ D` and the late weights `N * s' + |late| ≤ D`;
-- as `D < N * (b + 1)`, both `s ≤ b` and `s' ≤ b`, and `s + s' = 2 * b` gives `s = b`.
private theorem sublist_of_feasible (hm : 1 ≤ m) (h2 : 2 ≤ N) (hsum : xs.sum = 2 * b)
    (hf : UniformMachinesWeightedLateJobsFeasible (inst m N b xs)) :
    ∃ T : List ℕ, T.Sublist xs ∧ T.sum = b := by
  obtain ⟨μ, S, hno, hS, hw⟩ := hf
  change _ ≤ N * (b + 1) - 1 at hw
  have hD1 : 1 ≤ N * (b + 1) - 1 := by
    have := Nat.mul_le_mul h2 (show 1 ≤ b + 1 by omega)
    omega
  have hD1q : (1 : ℚ) ≤ ((N * (b + 1) - 1 : ℕ) : ℚ) := by exact_mod_cast hD1
  set D := N * (b + 1) - 1 with hD
  let C := completion (inst m N b xs).1.1 μ S
  have hC (j : Job m N b xs) : C j = S j + ((inst m N b xs).1.1.1[j.1]'j.2 : ℚ) :=
    completion_eq μ S j
  have hlen_pos (j : Job m N b xs) :
      (1 : ℚ) ≤ ((inst m N b xs).1.1.1[j.1]'j.2 : ℚ) := by
    by_cases h : (j : ℕ) < xs.length
    · rw [job_lt j.2 h]; exact_mod_cast Nat.le_add_left 1 _
    · rw [job_ge j.2 (not_lt.mp h)]; exact hD1q
  set late := Finset.univ.filter fun j : Job m N b xs =>
    (dueDate (inst m N b xs) j : ℚ) < C j
  have mem_late (j : Job m N b xs) : j ∈ late ↔ (D : ℚ) < C j := by
    simp only [late, Finset.mem_filter, Finset.mem_univ, true_and, dueDate_eq, C]
    exact Iff.rfl
  -- Every added job is on time and starts at `0`.
  have dummy_start (j : Job m N b xs) (hj : xs.length ≤ (j : ℕ)) : S j = 0 := by
    have hon : C j ≤ D := by
      by_contra hlate
      have := Finset.single_le_sum (f := weight (inst m N b xs)) (fun _ _ => Nat.zero_le _)
        ((mem_late j).mpr (not_le.mp hlate))
      rw [weight_ge j hj] at this
      omega
    rw [hC, job_ge j.2 hj] at hon
    have := hS j
    linarith
  -- An on-time item never shares a machine with an added job.
  have avoid (j k : Job m N b xs) (hj : (j : ℕ) < xs.length) (hon : C j ≤ D)
      (hk : xs.length ≤ (k : ℕ)) :
      μ j ≠ μ k := by
    intro hμ
    have hjk : j ≠ k := fun h => by rw [h] at hj; omega
    have hsep := hno j k hjk hμ
    change C j ≤ S k ∨ C k ≤ S j at hsep
    have hCk : C k = D := by rw [hC, job_ge k.2 hk, dummy_start k hk, zero_add]
    rw [dummy_start k hk, hCk] at hsep
    have hp := hlen_pos j
    have hs := hS j
    rw [hC] at hon hsep
    rcases hsep with h | h <;> linarith
  -- Added jobs run on pairwise different machines.
  have dinj (j k : Job m N b xs) (hj : xs.length ≤ (j : ℕ)) (hk : xs.length ≤ (k : ℕ))
      (hμ : μ j = μ k) :
      j = k := by
    by_contra hjk
    have := hno j k hjk hμ
    change C j ≤ S k ∨ C k ≤ S j at this
    rw [hC, hC, job_ge j.2 hj, job_ge k.2 hk, dummy_start j hj, dummy_start k hk] at this
    rcases this with h | h <;> linarith
  -- So all on-time items share the one remaining machine.
  have same (j k : Job m N b xs) (hj : (j : ℕ) < xs.length) (hjon : C j ≤ D)
      (hk : (k : ℕ) < xs.length)
      (hkon : C k ≤ D) : μ j = μ k := by
    let e : Fin (m - 1) → Job m N b xs := fun r =>
      ⟨xs.length + r, by
        change _ < (inst m N b xs).1.1.1.length
        rw [length_jobs]; omega⟩
    let img := Finset.univ.image (fun r => μ (e r))
    have hcard : img.card = m - 1 := by
      rw [Finset.card_image_of_injective _ (fun r r' h => by
        have := dinj (e r) (e r') (by simp [e]) (by simp [e]) h
        exact Fin.ext (by simpa [e] using congrArg Fin.val this)), Finset.card_univ,
        Fintype.card_fin]
    have hrest : (Finset.univ \ img).card ≤ 1 := by
      simp only [Finset.card_univ_sdiff, Fintype.card_fin, hcard]
      have := @length_speeds m N b xs
      omega
    have hout (u : Job m N b xs) (hu : (u : ℕ) < xs.length) (hon : C u ≤ D) :
        μ u ∈ Finset.univ \ img := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, img, Finset.mem_image, not_exists]
      intro r h
      exact avoid u (e r) hu hon (by simp [e]) h.symm
    exact Finset.card_le_one.mp hrest _ (hout j hj hjon) _ (hout k hk hkon)
  -- Capacity of that machine, and the weight of the late items.
  set O := Finset.univ.filter fun j : Job m N b xs =>
    (j : ℕ) < xs.length ∧ C j ≤ D
  set Lt := Finset.univ.filter fun j : Job m N b xs =>
    (j : ℕ) < xs.length ∧ ¬ C j ≤ D
  have hO : ∑ j ∈ O, ((inst m N b xs).1.1.1[j.1]'j.2 : ℚ) ≤ D := by
    refine capacity S (fun j => ((inst m N b xs).1.1.1[j.1]'j.2 : ℚ)) _ O D rfl (by positivity)
      (fun j _ => by have := hlen_pos j; linarith) (fun j _ => hS j) (fun j hj => ?_) ?_
    · simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [← hC]; exact hj.2
    · intro j hj k hk hjk
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
      have := hno j k hjk (same j k hj.1 hj.2 hk.1 hk.2)
      rwa [completion_eq, completion_eq] at this
  have hL : ∑ j ∈ Lt, weight (inst m N b xs) j ≤ D := by
    refine le_trans (Finset.sum_le_sum_of_subset fun j hj => ?_) hw
    simp only [Lt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact (mem_late j).mpr (not_le.mp hj.2)
  -- Move both sums to item indices.
  let a := fun j => xs.getD j 0
  have hval (j : Job m N b xs) (hj : (j : ℕ) < xs.length) :
      (inst m N b xs).1.1.1[j.1]'j.2 = N * a j + 1 := by
    rw [job_lt j.2 hj]; simp only [a]; rw [List.getD_eq_getElem _ _ hj]
  have hOn : ∑ j ∈ O.map Fin.valEmbedding, (N * a j + 1) ≤ D := by
    rw [Finset.sum_map]
    have : ((∑ j ∈ O, (N * a j + 1) : ℕ) : ℚ) ≤ D := by
      push_cast
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) hO
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hval j hj.1]; push_cast; rfl
    exact_mod_cast this
  have hLn : ∑ j ∈ Lt.map Fin.valEmbedding, (N * a j + 1) ≤ D := by
    rw [Finset.sum_map]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) hL
    simp only [Lt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [weight_lt j hj.1]; simp only [a, Fin.valEmbedding_apply]
    rw [List.getD_eq_getElem _ _ hj.1]
  have hunion : O.map Fin.valEmbedding ∪ Lt.map Fin.valEmbedding = Finset.range xs.length := by
    ext j
    simp only [Finset.mem_union, Finset.mem_map, Fin.valEmbedding_apply, O, Lt,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> exact hu.1
    · intro hj
      have hj' : j < (inst m N b xs).1.1.1.length := by rw [length_jobs]; omega
      by_cases hon : C ⟨j, hj'⟩ ≤ D
      · exact Or.inl ⟨⟨j, hj'⟩, ⟨hj, hon⟩, rfl⟩
      · exact Or.inr ⟨⟨j, hj'⟩, ⟨hj, hon⟩, rfl⟩
  have hdisj : Disjoint (O.map Fin.valEmbedding) (Lt.map Fin.valEmbedding) := by
    rw [Finset.disjoint_left]
    rintro j hjO hjL
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hjO
    obtain ⟨v, hv, huv⟩ := Finset.mem_map.mp hjL
    have : v = u := Fin.ext huv
    subst this
    simp only [O, Lt, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hv.2 hu.2
  have htotal : ∑ j ∈ Finset.range xs.length, a j = xs.sum := by
    rw [Finset.sum_range, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [a]
  set Ow := O.map Fin.valEmbedding
  set Lw := Lt.map Fin.valEmbedding
  have hsplit : Ow.sum a + Lw.sum a = 2 * b := by
    rw [← Finset.sum_union hdisj, hunion, htotal, hsum]
  have hsc (W : Finset ℕ) : ∑ j ∈ W, (N * a j + 1) = N * W.sum a + W.card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsc] at hOn hLn
  have h1 : Ow.sum a ≤ b := le_of_scaled (by omega) hOn
  have h2' : Lw.sum a ≤ b := le_of_scaled (by omega) hLn
  have key : Ow.sum a = b := by omega
  -- The on-time items, in their order in `xs`, form the required sublist.
  let J := (List.range xs.length).filter (· ∈ Ow)
  have hJ : J.Sublist (List.range xs.length) := List.filter_sublist
  refine ⟨J.map a, ?_, ?_⟩
  · have readback : (List.range xs.length).map a = xs := by
      simpa [a] using Cslib.Complexity.CookLevin.InitFamily.map_range_getD xs id
    exact readback ▸ hJ.map a
  · rw [← List.sum_toFinset a (hJ.nodup List.nodup_range)]
    have : J.toFinset = Ow := by
      ext j
      simp only [J, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        have := Finset.mem_union_left Lw h
        rw [hunion, Finset.mem_range] at this
        exact this
    rw [this]
    exact key

private theorem inst_iff (hm : 1 ≤ m) (h2 : 2 ≤ N) (hN : xs.length < N) (hsum : xs.sum = 2 * b) :
    (WellFormed m (inst m N b xs) ∧ UniformMachinesWeightedLateJobsFeasible (inst m N b xs)) ↔
      ∃ T : List ℕ, T.Sublist xs ∧ T.sum = b := by
  rw [and_iff_right (wellFormed_inst h2)]
  exact ⟨sublist_of_feasible hm h2 hsum, fun ⟨T, hT, hTb⟩ => feasible_of_sublist hm hN hT hsum hTb⟩

end Correctness

/-! ### Writing the instance -/

section Writing

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.Emit3 (encodeNat_bit0 encodeNat_bit1)

-- Binary forms, least significant bit first, of the numbers of the instance with `N = 2 ^ (k + 1)`.
private theorem encodeNat_shift (k x : ℕ) (hx : 0 < x) :
    encodeNat (2 ^ k * x) = List.replicate k false ++ encodeNat x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show 2 ^ k * 2 * x = 2 * (2 ^ k * x) by ring,
      encodeNat_bit0 _ (by positivity), ih, List.replicate_succ, List.cons_append]

private theorem encodeNat_item (k x : ℕ) :
    encodeNat (2 ^ (k + 1) * x + 1) =
      if (encodeNat x).isEmpty then [true]
      else true :: (List.replicate k false ++ encodeNat x) := by
  rw [pow_succ, show 2 ^ k * 2 * x + 1 = 2 * (2 ^ k * x) + 1 by ring, encodeNat_bit1]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rfl
  · have : (encodeNat x).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro h
      have := Cslib.Complexity.Karp.Emit3.encodeNat_eq_nil.mp h
      omega
    rw [this, encodeNat_shift k x hx]
    rfl

private theorem encodeNat_due (k b : ℕ) :
    encodeNat (2 ^ k * (b + 1) - 1) = List.replicate k true ++ encodeNat b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k * (b + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2k : 2 ^ (k + 1) * (b + 1) = 2 * (2 ^ k * (b + 1)) := by ring
    rw [show 2 ^ (k + 1) * (b + 1) - 1 = 2 * (2 ^ k * (b + 1) - 1) + 1 by omega, encodeNat_bit1,
      ih, List.replicate_succ, List.cons_append]

-- The input `z` is the SUBSET SUM encoding: a frame holding `b`, then one frame per item.
public def itemBits (z p : List Bool) : List Bool :=
  if p.isEmpty then [true] else true :: (List.replicate z.length false ++ p)

public def dueBits (z : List Bool) : List Bool :=
  List.replicate (z.length + 1) true ++ firstFrame z

-- One frame `g z p` per item frame `p` of `z`, by index.
private def perItem (g : List Bool → List Bool → List Bool) (z : List Bool) : List Bool :=
  (List.range (afterFrame z).length).flatMap fun i =>
    if frameLt (encodeNat i) (afterFrame z) then
      delimit (g z (frameAt (encodeNat i) (afterFrame z))) else []

private def copies (k : ℕ) (c : List Bool) : List Bool := (List.range k).flatMap fun _ => delimit c

public def writer (m : ℕ) (z : List Bool) : List Bool :=
  delimit (delimit (delimit (perItem itemBits z ++ copies (m - 1) (dueBits z)) ++
      (delimit (bitEncode (List.replicate m ((1, 1) : ℕ × ℕ))) ++ dueBits z)) ++
    (perItem (fun z _ => dueBits z) z ++ copies (m - 1) (dueBits z))) ++
  (perItem itemBits z ++ copies (m - 1) (true :: dueBits z))

private theorem perItem_spec (g : List Bool → List Bool → List Bool) (xs : List ℕ) (b : ℕ) :
    perItem g (encodeSS xs b) =
      xs.flatMap fun x => delimit (g (encodeSS xs b) (encodeNat x)) := by
  have hitems : afterFrame (encodeSS xs b) = ((xs.map encodeNat).map delimit).flatten := by
    simp [encodeSS, List.flatMap, Function.comp_def]
  have hblocks : undelimitBlocks (afterFrame (encodeSS xs b)) = some (xs.map encodeNat) := by
    rw [hitems, undelimitBlocks_flatten_delimit]
  have hn : xs.length ≤ (afterFrame (encodeSS xs b)).length := by
    rw [show afterFrame (encodeSS xs b) = xs.flatMap (fun a => delimit (encodeNat a)) by
      simp [encodeSS]]
    exact Cslib.Complexity.Karp.SSVerify.length_le_flatMap xs
  unfold perItem
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn
  rw [hr, List.range_add, List.flatMap_append]
  have htail : ((List.range r).map (xs.length + ·)).flatMap (fun i =>
      if frameLt (encodeNat i) (afterFrame (encodeSS xs b)) then
        delimit (g (encodeSS xs b) (frameAt (encodeNat i) (afterFrame (encodeSS xs b))))
      else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro i hi
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi
    simp [frameLt, hblocks, Computability.decode_encodeNat]
  rw [htail, List.append_nil]
  have hhead := Cslib.Complexity.CookLevin.InitFamily.map_range_getD xs
    (fun x => delimit (g (encodeSS xs b) (encodeNat x)))
  rw [show xs.flatMap (fun x => delimit (g (encodeSS xs b) (encodeNat x))) =
    (xs.map fun x => delimit (g (encodeSS xs b) (encodeNat x))).flatten from rfl, ← hhead]
  refine congrArg List.flatten (List.map_congr_left ?_)
  intro i hi
  have hi' : i < xs.length := List.mem_range.mp hi
  simp [frameLt, frameAt, hblocks, Computability.decode_encodeNat, hi']

private theorem copies_spec (k : ℕ) (v : ℕ) :
    copies k (encodeNat v) = (List.replicate k v).flatMap fun a => delimit (encodeNat a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies, List.range_succ, List.flatMap_append, ← copies, ih, List.replicate_succ',
      List.flatMap_append]
    simp

public theorem writer_spec (m : ℕ) (xs : List ℕ) (b : ℕ) :
    writer m (encodeSS xs b) = bitEncode (inst m (2 ^ ((encodeSS xs b).length + 1)) b xs) := by
  set k := (encodeSS xs b).length
  have hdue : dueBits (encodeSS xs b) = encodeNat (2 ^ (k + 1) * (b + 1) - 1) := by
    rw [encodeNat_due]
    change List.replicate (k + 1) true ++ firstFrame (encodeSS xs b) = _
    rw [show firstFrame (encodeSS xs b) = encodeNat b by simp [encodeSS]]
  have hitem (x : ℕ) :
      itemBits (encodeSS xs b) (encodeNat x) = encodeNat (2 ^ (k + 1) * x + 1) := by
    rw [encodeNat_item]
    rfl
  have hdummy : true :: dueBits (encodeSS xs b) =
      encodeNat (2 * (2 ^ (k + 1) * (b + 1) - 1) + 1) := by
    rw [encodeNat_bit1, hdue]
  have hjobs : perItem itemBits (encodeSS xs b) =
      bitEncode (lens (2 ^ (k + 1)) xs) := by
    rw [perItem_spec, bitEncode_eq_flatMap, lens, List.flatMap_map]
    simp only [hitem]
    rfl
  have hdues : perItem (fun z _ => dueBits z) (encodeSS xs b) =
      bitEncode (xs.map fun _ => 2 ^ (k + 1) * (b + 1) - 1) := by
    rw [perItem_spec, bitEncode_eq_flatMap, List.flatMap_map]
    simp only [hdue]
    rfl
  have happ (l l' : List ℕ) : bitEncode (l ++ l') = bitEncode l ++ bitEncode l' := by
    simp [bitEncode_eq_flatMap, List.flatMap_append]
  have hcop (v : ℕ) : copies (m - 1) (encodeNat v) = bitEncode (List.replicate (m - 1) v) := by
    rw [copies_spec, bitEncode_eq_flatMap]
    rfl
  unfold writer
  rw [hjobs, hdues, hdummy, hdue, hcop, hcop, ← happ, ← happ, ← happ]
  rfl

private theorem polyCopies (k : ℕ) {c : List Bool → List Bool} (hc : IsPolyTime c) :
    IsPolyTime fun z => copies k (c z) :=
  polyFlatMapRange (n := fun _ => k) (f := fun z _ => delimit (c z)) (PolyCount.const k)
    ((polyAfterFrame.comp hc).comp polyDelimit)

private theorem polyPerItem {g : List Bool → List Bool → List Bool}
    (hg : ∀ {u v : List Bool → List Bool}, IsPolyTime u → IsPolyTime v →
      IsPolyTime fun s => g (u s) (v s)) :
    IsPolyTime (perItem g) := by
  have hidx : IsPolyTime fun s : List Bool => encodeNat (firstFrame s).length := by
    simpa using (PolyCount.length polyFirstFrame).binary
  have hitems := polyAfterFrame.comp polyAfterFrame
  have hat := polyFrameAt hidx hitems
  have hlt := polyFrameLt hidx hitems
  have hbody := polyIte hlt ((hg polyAfterFrame hat).comp polyDelimit) (polyConst [])
  exact polyFlatMapRange (n := fun z => (afterFrame z).length)
    (PolyCount.length polyAfterFrame) (by simpa [Function.comp_def] using hbody)

private theorem polyItemBits {u v : List Bool → List Bool} (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => itemBits (u s) (v s) := by
  have hz := hu.comp (polySize Polynomial.X)
  have hrest := polyAppend (polyConst [true]) (polyAppend (by simpa using hz) hv)
  exact polyIte (hv.comp polyIsEmpty) (polyConst [true]) (by simpa using hrest)

private theorem polyOnes : IsPolyTime fun z : List Bool => List.replicate (z.length + 1) true := by
  convert polyScan (fun (_ : Unit) _ => ((), [true])) (fun _ => [true]) () using 1
  funext z
  induction z with
  | nil => rfl
  | cons b z ih => simp only [scan, List.length_cons, List.replicate_succ, ← ih]; rfl

private theorem polyDueBits {u : List Bool → List Bool} (hu : IsPolyTime u) :
    IsPolyTime fun s => dueBits (u s) :=
  polyAppend (hu.comp polyOnes) (hu.comp polyFirstFrame)

private theorem polyWriter (m : ℕ) : IsPolyTime (writer m) := by
  have hid : IsPolyTime fun z : List Bool => z :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyDecode
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  have hd := polyDueBits hid
  have hjobs := polyPerItem polyItemBits
  have hdues := polyPerItem (g := fun z _ => dueBits z) (fun hu _ => polyDueBits hu)
  exact polyPack (polyPack (polyPack (polyAppend hjobs (polyCopies _ hd))
      (polyPack (polyConst _) hd)) (polyAppend hdues (polyCopies _ hd)))
    (polyAppend hjobs (polyCopies _ (polyAppend (polyConst [true]) hd)))

end Writing

public theorem partitionDec_polyManyOneRed_of_unitSpeeds (m : ℕ) (hm : 1 ≤ m)
    {L : DecisionProblem} (hbad : L [] = false)
    (hagrees : ∀ i : UniformMachinesWeightedLateJobsInstance, i.1.1.2.1 = List.replicate m (1, 1) →
      L (bitEncode i) = uniformMachinesWeightedLateJobsDec m (bitEncode i)) :
    Cslib.Complexity.PolyManyOneRed partitionDec L := by
  classical
  have valid := Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_list
    Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_nat (fun x => x)
    ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, Cslib.Complexity.PolynomialEncoding.FrameLoop.polyIte valid
    (MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyWriter m))
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []), fun x => ?_⟩
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, h, Option.isSome_none, Bool.false_eq_true, ite_false, hbad]
  | some as =>
    have total : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    have hlen : (as.map (· * 2)).length ≤ (Cslib.Complexity.Karp.encodeSS (as.map (· * 2))
        as.sum).length := by
      have := Cslib.Complexity.Karp.SSVerify.length_le_flatMap (as.map (· * 2))
      simp only [Cslib.Complexity.Karp.encodeSS, List.length_append]
      omega
    set k := (Cslib.Complexity.Karp.encodeSS (as.map (· * 2)) as.sum).length
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
    have hN : (as.map (· * 2)).length < 2 ^ (k + 1) :=
      lt_of_le_of_lt hlen (lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
        (by norm_num) (Nat.le_succ k)))
    simp only [partitionDec, h, Option.isSome_some, ite_true, Function.comp_apply,
      reduceToSubsetSum, writer_spec]
    rw [hagrees _ rfl, uniformMachinesWeightedLateJobsDec, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, inst_iff hm h2 hN total,
      feasible_iff_doubled_sublist]

/-- **PARTITION reduces to UNIFORM PARALLEL MACHINE SCHEDULING, weighted number of late jobs
(`Qm||Σw_iU_i`), for every fixed number `m ≥ 1` of machines.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS3]; Karp (1972); Brucker and
Knust, class "Parallel machine problems without preemption". -/
public theorem partitionDec_polyManyOneRed_uniformMachinesWeightedLateJobs (m : ℕ)
    (hm : 1 ≤ m) :
    Cslib.Complexity.PolyManyOneRed
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec
      (uniformMachinesWeightedLateJobsDec m) := by
  exact partitionDec_polyManyOneRed_of_unitSpeeds m hm rfl fun _ _ => rfl

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobs
