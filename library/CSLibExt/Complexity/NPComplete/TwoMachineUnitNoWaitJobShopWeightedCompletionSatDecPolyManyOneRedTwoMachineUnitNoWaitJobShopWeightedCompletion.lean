/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletionDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to two-machine no-wait job-shop weighted completion time

`satDec_polyManyOneRed_twoMachineUnitNoWaitJobShopWeightedCompletion` reduces SAT via Partition.
Each positive entry `a` gives a job of weight `2 * a` with `4 * a` unit operations, the first on
machine 1. Jobs starting at times of the same parity cannot overlap. Packing each parity class
without gaps minimizes its weighted completion cost. The cost meets the bound exactly when
the entries can be split into two classes of equal load.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletion

open Finset
open Partition (PartitionFeasible)
open Cslib.Complexity.Karp

private def positive (xs : List ℕ) : List ℕ :=
  xs.filter fun a => a != 0

private theorem sum_positive (f : ℕ → ℕ) (h : f 0 = 0) (xs : List ℕ) :
    ((positive xs).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a = 0
    · simpa [positive, ha, h] using ih
    · simpa [positive, ha] using congrArg (f a + ·) ih

private theorem partition_positive (xs : List ℕ) :
    PartitionFeasible (positive xs) ↔ PartitionFeasible xs := by
  have hs (ys : List ℕ) : (positive ys).sum = ys.sum := by
    simpa using sum_positive id rfl ys
  constructor
  · rintro ⟨ys, hy, h⟩
    exact ⟨ys, hy.trans List.filter_sublist, h.trans (hs _)⟩
  · rintro ⟨ys, hy, h⟩
    exact ⟨positive ys, hy.filter _, by simpa only [hs] using h⟩

private def jobs (xs : List ℕ) : List (ℕ × ℕ × ℕ) :=
  xs.map fun a => (1, 4 * a, 2 * a)

private def threshold (xs : List ℕ) : ℕ :=
  2 * xs.sum ^ 2 + 4 * (xs.map (· ^ 2)).sum + xs.sum

private def shop (xs : List ℕ) : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance :=
  (jobs xs, threshold xs)

private abbrev Job (xs : List ℕ) := Fin (jobs xs).length

private def weight (xs : List ℕ) (j : Job xs) : ℕ := ((jobs xs).get j).2.2

private theorem job_fields (xs : List ℕ) (j : Job xs) :
    ((jobs xs).get j).1 = 1 ∧ ((jobs xs).get j).2.1 = 2 * weight xs j := by
  obtain ⟨a, -, h⟩ := List.mem_map.mp (List.get_mem (jobs xs) j)
  rw [weight, ← h]
  exact ⟨rfl, by
    change 4 * a = 2 * (2 * a)
    omega⟩

private theorem shop_wellFormed (xs : List ℕ) (h : ∀ a ∈ xs, 0 < a) :
    WellFormed (shop xs) := by
  intro p hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  exact ⟨Or.inl rfl, Nat.mul_pos (by decide : 0 < 4) (h a ha)⟩

private theorem weights_list (xs : List ℕ) :
    List.ofFn (weight xs) = xs.map (2 * ·) := by
  calc
    _ = (jobs xs).map (fun p => p.2.2) := List.ofFn_getElem_eq_map _ _
    _ = _ := by rw [jobs, List.map_map]; rfl

private theorem weight_sums (xs : List ℕ) :
    ∑ j, weight xs j = 2 * xs.sum ∧
      ∑ j, weight xs j ^ 2 = 4 * (xs.map (· ^ 2)).sum := by
  have hs : ∑ j, weight xs j = (List.ofFn (weight xs)).sum := (Fin.sum_ofFn _).symm
  have hq : ∑ j, weight xs j ^ 2 = ((List.ofFn (weight xs)).map (· ^ 2)).sum := by
    rw [List.map_ofFn]
    exact (Fin.sum_ofFn (fun j => weight xs j ^ 2)).symm
  rw [hs, hq, weights_list]
  constructor
  · simpa using List.sum_map_mul_left xs id 2
  · rw [List.map_map]
    change (xs.map fun a => (2 * a) ^ 2).sum = _
    simp only [mul_pow]
    exact List.sum_map_mul_left xs (· ^ 2) 4

private theorem pick_ofFn_sum {n : ℕ} (a : Fin n → ℕ) (b : Fin n → Bool) :
    (SSVerify.pick (List.ofFn a) (List.ofFn b)).sum =
      ∑ j, if b j then a j else 0 := by
  induction n with
  | zero => simp [SSVerify.pick]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, SSVerify.sum_pick_cons, Fin.sum_univ_succ]
    simp only [List.headD_cons, List.tail_cons]
    exact congrArg ((if b 0 then a 0 else 0) + ·) (ih (fun j => a j.succ) (fun j => b j.succ))

private theorem partition_iff_load (xs : List ℕ) :
    PartitionFeasible xs ↔ ∃ A : Finset (Job xs), ∑ j ∈ A, weight xs j = xs.sum := by
  rw [Partition.feasible_iff_doubled_sublist]
  simp_rw [mul_comm _ 2, ← weights_list]
  constructor
  · rintro ⟨s, hsub, hsum⟩
    obtain ⟨b, hb, he⟩ := SSVerify.exists_pick hsub
    let mask (j : Job xs) : Bool := b.get ⟨j, by simpa only [hb, List.length_ofFn] using j.isLt⟩
    have hb' : List.ofFn mask = b := by
      apply List.ext_getElem
      · simpa using hb.symm
      · intro i hi₁ hi₂
        simp [mask]
    refine ⟨univ.filter (fun j => mask j = true), ?_⟩
    rw [sum_filter, ← pick_ofFn_sum, hb', he]
    exact hsum
  · rintro ⟨A, hA⟩
    let mask (j : Job xs) : Bool := decide (j ∈ A)
    refine ⟨SSVerify.pick (List.ofFn (weight xs)) (List.ofFn mask),
      SSVerify.pick_sublist _ _, ?_⟩
    rw [pick_ofFn_sum]
    simpa only [mask, decide_eq_true_eq, ← sum_filter, filter_mem_eq_inter, univ_inter]
      using hA

-- In one parity class the start times are measured in pairs of time units.
private def Serial {n : ℕ} (w t : Fin n → ℕ) (A : Finset (Fin n)) : Prop :=
  ∀ j ∈ A, ∀ k ∈ A, j ≠ k → t j + w j ≤ t k ∨ t k + w k ≤ t j

private theorem serial_lower {n : ℕ} (w t : Fin n → ℕ) (hw : ∀ j, 0 < w j)
    (A : Finset (Fin n)) (h : Serial w t A) :
    (∑ j ∈ A, w j) ^ 2 + ∑ j ∈ A, w j ^ 2 ≤ ∑ j ∈ A, w j * (2 * (t j + w j)) ∧
    ∀ d, (∀ j ∈ A, t j + w j ≤ d) → ∑ j ∈ A, w j ≤ d := by
  induction A using Finset.induction_on_max_value t with
  | empty => simp
  | insert k A hk hmax ih =>
    have hold := ih (fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have hbefore (j) (hj : j ∈ A) : t j + w j ≤ t k := by
      rcases h j (mem_insert_of_mem hj) k (mem_insert_self _ _)
          (ne_of_mem_of_not_mem hj hk) with hb | hb
      · exact hb
      · have := hmax j hj
        have := hw k
        omega
    have hload := hold.2 (t k) hbefore
    simp only [sum_insert hk]
    refine ⟨?_, fun d hd => ?_⟩
    · nlinarith [hold.1, Nat.mul_le_mul_left (w k) hload]
    · have := hd k (mem_insert_self _ _)
      omega

private def packedStart {n : ℕ} (w : Fin n → ℕ) (A : Finset (Fin n)) (j : Fin n) : ℕ :=
  ∑ k ∈ A.filter (· < j), w k

private theorem packed_serial {n : ℕ} (w : Fin n → ℕ) (A : Finset (Fin n)) :
    Serial w (packedStart w A) A := by
  have before (j k : Fin n) (hj : j ∈ A) (hlt : j < k) :
      packedStart w A j + w j ≤ packedStart w A k := by
    have hs : insert j (A.filter (· < j)) ⊆ A.filter (· < k) := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_filter.mpr ⟨hj, hlt⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans hlt⟩
    have hh := sum_le_sum_of_subset hs (f := w)
    rwa [sum_insert (by simp), add_comm, ← packedStart, ← packedStart] at hh
  intro j hj k hk hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (before j k hj h)
  · exact Or.inr (before k j hk h)

private theorem packed_cost {n : ℕ} (w : Fin n → ℕ) (A : Finset (Fin n)) :
    ∑ j ∈ A, w j * (2 * (packedStart w A j + w j)) =
      (∑ j ∈ A, w j) ^ 2 + ∑ j ∈ A, w j ^ 2 := by
  induction A using Finset.induction_on_max_value (id : Fin n → Fin n) with
  | empty => simp
  | insert k A hk hmax ih =>
    have hlt (j) (hj : j ∈ A) : j < k :=
      lt_of_le_of_ne (hmax j hj) (ne_of_mem_of_not_mem hj hk)
    have hnew : packedStart w (insert k A) k = ∑ j ∈ A, w j := by
      unfold packedStart
      rw [filter_insert, ite_eq_right (lt_irrefl k), filter_eq_self.mpr hlt]
    have hkeep (j) (hj : j ∈ A) :
        packedStart w (insert k A) j = packedStart w A j := by
      unfold packedStart
      have hkj : ¬ k < j := not_lt_of_ge (hmax j hj)
      rw [filter_insert, ite_eq_right hkj]
    simp only [sum_insert hk, hnew]
    have keepCost : (∑ j ∈ A, w j * (2 * (packedStart w (insert k A) j + w j))) =
        ∑ j ∈ A, w j * (2 * (packedStart w A j + w j)) :=
      sum_congr rfl fun j hj => by rw [hkeep j hj]
    rw [keepCost, ih]
    ring

private theorem balanced {a b s q₀ q₁ c₀ c₁ : ℕ} (ht : a + b = 2 * s)
    (h₀ : a ^ 2 + q₀ ≤ c₀) (h₁ : b ^ 2 + q₁ ≤ c₁)
    (hcost : c₁ + c₀ + b ≤ 2 * s ^ 2 + (q₁ + q₀) + s) : b = s := by
  have hc : a ^ 2 + b ^ 2 + b ≤ 2 * s ^ 2 + s := by omega
  have ht' : (a : ℤ) = 2 * (s : ℤ) - b := by omega
  have hc' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + b ≤ 2 * (s : ℤ) ^ 2 + s := by exact_mod_cast hc
  rw [ht'] at hc'
  let d : ℤ := (b : ℤ) - s
  have hd : 2 * d ^ 2 + d ≤ 0 := by dsimp [d]; nlinarith only [hc']
  have hz : d = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hn | hp
    · have hh : 0 ≤ d * (d + 1) :=
        mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      nlinarith only [hd, hh, sq_pos_of_ne_zero h]
    · linarith only [hd, hp, sq_nonneg d]
  dsimp [d] at hz
  omega

private def Apart {n : ℕ} (w s : Fin n → ℕ) : Prop :=
  ∀ j k, j ≠ k → s j % 2 = s k % 2 →
    s j + 2 * w j ≤ s k ∨ s k + 2 * w k ≤ s j

private theorem shop_schedule (xs : List ℕ) (hw : ∀ j, 0 < weight xs j) :
    TwoMachineUnitNoWaitJobShopWeightedCompletionFeasible (shop xs) ↔
      ∃ s : Job xs → ℕ, Apart (weight xs) s ∧
        (∑ j, weight xs j * (s j + 2 * weight xs j)) ≤ threshold xs := by
  have hlen (j : Job xs) : ((shop xs).1.get j).2.1 = 2 * weight xs j := (job_fields xs j).2
  have hpos (j : Job xs) : 0 < ((shop xs).1.get j).2.1 := by rw [hlen]; have := hw j; omega
  have hm (o o' : Operation (shop xs)) :
      machine (shop xs) o = machine (shop xs) o' ↔ o.2.val % 2 = o'.2.val % 2 := by
    simp only [machine, shop, (job_fields xs o.1).1, (job_fields xs o'.1).1]
    split <;> split <;> omega
  constructor
  · rintro ⟨σ, hdisj, hstep, C, hfinish, hcost⟩
    let s (j : Job xs) := σ ⟨j, ⟨0, hpos j⟩⟩
    have hσ (j : Job xs) (k : ℕ) (hk : k < ((shop xs).1.get j).2.1) :
        σ ⟨j, ⟨k, hk⟩⟩ = s j + k := by
      induction k with
      | zero => simp [s]
      | succ k ih =>
        have hk' : k < ((shop xs).1.get j).2.1 := by omega
        have he := hstep j ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl
        rw [ih hk'] at he
        omega
    have hend (j : Job xs) : C j = s j + 2 * weight xs j := by
      let k := ((shop xs).1.get j).2.1 - 1
      have hk : k < ((shop xs).1.get j).2.1 := by have := hpos j; omega
      rw [hfinish j ⟨k, hk⟩ (by have := hpos j; dsimp [k]; omega), hσ, ← hlen]
      have := hpos j
      dsimp [k]
      omega
    refine ⟨s, ?_, ?_⟩
    · have before (j k) (hne : j ≠ k) (hpar : s j % 2 = s k % 2)
          (hle : s j ≤ s k) : s j + 2 * weight xs j ≤ s k := by
        by_contra! h
        have hidx : s k - s j < ((shop xs).1.get j).2.1 := by rw [hlen]; omega
        let p : Operation (shop xs) := ⟨j, ⟨s k - s j, hidx⟩⟩
        let q : Operation (shop xs) := ⟨k, ⟨0, hpos k⟩⟩
        have he := hdisj p q (fun h => hne (congrArg Sigma.fst h))
          ((hm p q).2 (by dsimp [p, q]; omega))
        have hp : σ p = s j + (s k - s j) := hσ _ _ _
        have hq : σ q = s k := rfl
        omega
      intro j k hne hpar
      rcases le_total (s j) (s k) with h | h
      · exact Or.inl (before j k hne hpar h)
      · exact Or.inr (before k j hne.symm hpar.symm h)
    · change (∑ j, weight xs j * C j) ≤ threshold xs at hcost
      simpa only [hend] using hcost
  · rintro ⟨s, hs, hc⟩
    refine ⟨fun o => s o.1 + o.2.val, ?_, ?_, fun j => s j + 2 * weight xs j, ?_, hc⟩
    · rintro ⟨j, p⟩ ⟨k, q⟩ hne he
      have hp : p.val < 2 * weight xs j := hlen j ▸ p.isLt
      have hq : q.val < 2 * weight xs k := hlen k ▸ q.isLt
      by_contra! h
      have heq : s j + p.val = s k + q.val := by dsimp at h; omega
      have hpar := (hm ⟨j, p⟩ ⟨k, q⟩).1 he
      dsimp at hpar
      by_cases hjk : j = k
      · subst k
        have hh : p = q := Fin.ext (by omega)
        exact hne (by rw [hh])
      · have := hs j k hjk (by omega)
        omega
    · intro j k k' hk
      dsimp
      omega
    · intro j k hk
      change k.val + 1 = ((shop xs).1.get j).2.1 at hk
      change s j + 2 * weight xs j = s j + k.val + 1
      exact (congrArg (s j + ·) (hk.trans (hlen j)).symm).trans (Nat.add_assoc _ _ _).symm

private theorem parity_serial {n : ℕ} (w t s : Fin n → ℕ) (A : Finset (Fin n))
    (h : ∀ j, s j = 2 * t j + if j ∈ A then 1 else 0) :
    Apart w s ↔ Serial w t A ∧ Serial w t Aᶜ := by
  have par (j) : s j % 2 = if j ∈ A then 1 else 0 := by
    rw [h]
    split <;> omega
  have equiv (j k) (hp : s j % 2 = s k % 2) :
      (s j + 2 * w j ≤ s k ∨ s k + 2 * w k ≤ s j) ↔
        (t j + w j ≤ t k ∨ t k + w k ≤ t j) := by
    rw [par, par] at hp
    have hj := h j
    have hk := h k
    omega
  constructor
  · intro hs
    constructor
    · intro j hj k hk hne
      have hp : s j % 2 = s k % 2 := by simp [par, hj, hk]
      exact (equiv j k hp).mp (hs j k hne hp)
    · intro j hj k hk hne
      have hp : s j % 2 = s k % 2 := by simp [par, mem_compl.mp hj, mem_compl.mp hk]
      exact (equiv j k hp).mp (hs j k hne hp)
  · rintro ⟨h₁, h₀⟩ j k hne hp
    apply (equiv j k hp).mpr
    by_cases hj : j ∈ A
    · have hk : k ∈ A := by
        by_contra hn
        simp [par, hj, hn] at hp
      exact h₁ j hj k hk hne
    · have hk : k ∉ A := by
        intro hm
        simp [par, hj, hm] at hp
      exact h₀ j (mem_compl.mpr hj) k (mem_compl.mpr hk) hne

private theorem parity_cost {n : ℕ} (w t s : Fin n → ℕ) (A : Finset (Fin n))
    (h : ∀ j, s j = 2 * t j + if j ∈ A then 1 else 0) :
    ∑ j, w j * (s j + 2 * w j) =
      (∑ j ∈ A, w j * (2 * (t j + w j))) +
      (∑ j ∈ Aᶜ, w j * (2 * (t j + w j))) + ∑ j ∈ A, w j := by
  rw [← sum_add_sum_compl A (fun j => w j * (s j + 2 * w j))]
  have h₁ : (∑ j ∈ A, w j * (s j + 2 * w j)) =
      ∑ j ∈ A, (w j * (2 * (t j + w j)) + w j) := by
    apply sum_congr rfl
    intro j hj
    rw [h, ite_eq_left hj]
    ring
  have h₀ : (∑ j ∈ Aᶜ, w j * (s j + 2 * w j)) =
      ∑ j ∈ Aᶜ, w j * (2 * (t j + w j)) := by
    apply sum_congr rfl
    intro j hj
    rw [h, ite_eq_right (mem_compl.mp hj)]
    ring
  rw [h₁, h₀, sum_add_distrib]
  omega

private theorem shop_correct (xs : List ℕ) (hx : ∀ a ∈ xs, 0 < a) :
    TwoMachineUnitNoWaitJobShopWeightedCompletionFeasible (shop xs) ↔ PartitionFeasible xs := by
  let w := weight xs
  have hw (j : Job xs) : 0 < w j := by
    have hh := ((shop_wellFormed xs hx) _ (List.get_mem (jobs xs) j)).2
    have hl := (job_fields xs j).2
    change 0 < ((jobs xs).get j).2.1 at hh
    change 0 < weight xs j
    omega
  rw [shop_schedule xs hw, partition_iff_load]
  obtain ⟨hsum, hsq⟩ := weight_sums xs
  have total (A : Finset (Job xs)) : (∑ j ∈ A, w j) + ∑ j ∈ Aᶜ, w j = 2 * xs.sum :=
    (sum_add_sum_compl A w).trans hsum
  have squares (A : Finset (Job xs)) :
      (∑ j ∈ A, w j ^ 2) + ∑ j ∈ Aᶜ, w j ^ 2 = 4 * (xs.map (· ^ 2)).sum :=
    (sum_add_sum_compl A _).trans hsq
  constructor
  · rintro ⟨s, hd, hc⟩
    let A := univ.filter fun j => s j % 2 = 1
    let t (j : Job xs) := s j / 2
    have h (j) : s j = 2 * t j + if j ∈ A then 1 else 0 := by
      simp only [A, mem_filter, mem_univ, true_and, t]
      split <;> omega
    obtain ⟨h₁, h₀⟩ := (parity_serial w t s A h).mp hd
    have lo₁ := (serial_lower w t hw A h₁).1
    have lo₀ := (serial_lower w t hw Aᶜ h₀).1
    rw [parity_cost w t s A h, threshold] at hc
    rw [← squares A] at hc
    exact ⟨A, balanced ((add_comm _ _).trans (total A)) lo₀ lo₁ hc⟩
  · rintro ⟨A, hA⟩
    let t (j : Job xs) := if j ∈ A then packedStart w A j else packedStart w Aᶜ j
    let s (j : Job xs) := 2 * t j + if j ∈ A then 1 else 0
    have ht₁ (j) (hj : j ∈ A) : t j = packedStart w A j := ite_eq_left hj
    have ht₀ (j) (hj : j ∈ Aᶜ) : t j = packedStart w Aᶜ j := ite_eq_right (mem_compl.mp hj)
    have hserial (B : Finset (Job xs)) (ht : ∀ j ∈ B, t j = packedStart w B j) :
        Serial w t B := by
      intro j hj k hk hne
      rw [ht j hj, ht k hk]
      exact packed_serial w B j hj k hk hne
    have hprice (B : Finset (Job xs)) (ht : ∀ j ∈ B, t j = packedStart w B j) :
        ∑ j ∈ B, w j * (2 * (t j + w j)) =
          (∑ j ∈ B, w j) ^ 2 + ∑ j ∈ B, w j ^ 2 := by
      calc
        _ = ∑ j ∈ B, w j * (2 * (packedStart w B j + w j)) :=
          sum_congr rfl fun j hj => by rw [ht j hj]
        _ = _ := packed_cost w B
    refine ⟨s, (parity_serial w t s A (fun _ => rfl)).mpr ⟨hserial A ht₁, hserial Aᶜ ht₀⟩, ?_⟩
    have hAc : ∑ j ∈ Aᶜ, w j = xs.sum := by
      change ∑ j ∈ A, w j = xs.sum at hA
      simpa only [hA, two_mul, Nat.add_left_cancel_iff] using total A
    rw [parity_cost w t s A (fun _ => rfl), hprice A ht₁, hprice Aᶜ ht₀, hA, hAc, threshold]
    rw [← squares A]
    omega

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyLengthLe)
open BinaryNatEncoding (length_encodeNat)

private theorem polyIdentity : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

-- Three nested frames reserve eight bits per unread input bit for the output chunks.
private def workspace (input output : Bits) : Bits :=
  delimit (delimit (delimit input ++ []) ++ []) ++ output

private theorem unread_workspace (x y : Bits) : (firstFrame^[3]) (workspace x y) = x := by
  change firstFrame (firstFrame (firstFrame (workspace x y))) = x
  simp only [workspace, firstFrame_delimit]

private theorem output_workspace (x y : Bits) : afterFrame (workspace x y) = y :=
  afterFrame_delimit _ _

private theorem workspace_length (x y : Bits) :
    (workspace x y).length = 8 * x.length + 7 + y.length := by
  simp only [workspace, List.length_append, length_delimit, List.length_nil]
  omega

private theorem polyWorkspace {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => workspace (f x) (g x)) :=
  polyPack (polyPack (polyPack hf (polyConst [])) (polyConst [])) hg

private def advance (emit : Bits → Bits) (s : Bits) : Bits :=
  let input := (firstFrame^[3]) s
  workspace (afterFrame input) (afterFrame s ++ emit (firstFrame input))

private def guarded (emit : Bits → Bits) (s : Bits) : Bits :=
  if ((firstFrame^[3]) s).isEmpty then s
  else if (advance emit s).length ≤ s.length + 16 then advance emit s else s

private theorem polyGuarded {emit : Bits → Bits} (he : IsPolyTime emit) :
    IsPolyTime (guarded emit) := by
  have hu : IsPolyTime (firstFrame^[3]) := (polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame
  have ha : IsPolyTime (advance emit) :=
    polyWorkspace (hu.comp polyAfterFrame) (polyAppend polyAfterFrame
      ((hu.comp polyFirstFrame).comp he))
  have hguard : IsPolyTime (fun s => decide ((advance emit s).length ≤ s.length + 16)) := by
    simpa only [Function.comp_def, id_eq, List.length_append, List.length_replicate] using
      (polyPair (polyAppend polyIdentity (polyConst (List.replicate 16 false))) ha).comp
        polyLengthLe
  unfold guarded
  simpa only [Function.comp_def, decide_eq_true_eq, id_eq] using
    polyIte (hu.comp polyIsEmpty) polyIdentity (polyIte hguard ha polyIdentity)

private def emitFrames (emit : Bits → Bits) (x : Bits) : Bits :=
  let s := workspace x []
  afterFrame ((guarded emit)^[(bitEncode s).length + 1] s)

private theorem polyEmitFrames {emit : Bits → Bits} (he : IsPolyTime emit) :
    IsPolyTime (emitFrames emit) := by
  have hi := (polyGuarded he).iterate 48 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold guarded
    split
    · omega
    · split <;> omega
  exact ((polyWorkspace polyIdentity (polyConst [])).comp hi).comp polyAfterFrame

private abbrev framed (ps : List Bits) : Bits := (ps.map delimit).flatten

private theorem emitFrames_spec {emit : Bits → Bits}
    (hlen : ∀ p : Bits, (emit p).length ≤ 8 * (delimit p).length + 16)
    (ps : List Bits) : emitFrames emit (framed ps) = ps.flatMap emit := by
  have step (p : Bits) (ps : List Bits) (out : Bits) :
      guarded emit (workspace (framed (p :: ps)) out) =
        workspace (framed ps) (out ++ emit p) := by
    have hne : (delimit p ++ framed ps).isEmpty = false := by cases p <;> rfl
    have hg : (workspace (framed ps) (out ++ emit p)).length ≤
        (workspace (delimit p ++ framed ps) out).length + 16 := by
      simp only [workspace_length, List.length_append]
      have := hlen p
      omega
    change guarded emit (workspace (delimit p ++ framed ps) out) = _
    simp only [guarded, unread_workspace, hne, Bool.false_eq_true, ↓reduceIte]
    have ha : advance emit (workspace (delimit p ++ framed ps) out) =
        workspace (framed ps) (out ++ emit p) := by
      rw [advance, unread_workspace, output_workspace, firstFrame_delimit, afterFrame_delimit]
    rw [ha, ite_eq_left hg]
  have run (ps : List Bits) (out : Bits) (k : ℕ) (hk : ps.length ≤ k) :
      afterFrame ((guarded emit)^[k] (workspace (framed ps) out)) = out ++ ps.flatMap emit := by
    induction ps generalizing out k with
    | nil =>
      have hfix : guarded emit (workspace [] out) = workspace [] out := by
        simp [guarded, unread_workspace]
      change afterFrame ((guarded emit)^[k] (workspace [] out)) = out ++ []
      rw [Function.iterate_fixed hfix, output_workspace, List.append_nil]
    | cons p ps ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply, step, ih _ _ (by simpa using hk), List.flatMap_cons,
          List.append_assoc]
  have hcount : ps.length ≤ (framed ps).length := length_le_length_flatten_delimit ps
  unfold emitFrames
  rw [run _ [] _ (by simp only [length_bitEncode_bits, workspace_length]; omega), List.nil_append]

private def jobChunk (p : Bits) : Bits :=
  if p.isEmpty then []
  else delimit (delimit (encodeNat 1) ++
    (delimit (encodeNat (4 * decodeNat p)) ++ encodeNat (2 * decodeNat p)))

private def squareChunk (p : Bits) : Bits := delimit (encodeNat (decodeNat p ^ 2))

private theorem polyJobChunk : IsPolyTime jobChunk := by
  have h₄ := polyEncodeMul (polyConst (encodeNat 4)) polyIdentity
  have h₂ := polyEncodeMul (polyConst (encodeNat 2)) polyIdentity
  have hpacked := (polyPack (polyConst (encodeNat 1)) (polyPack h₄ h₂)).comp polyDelimit
  unfold jobChunk
  simpa only [Function.comp_def, decode_encodeNat, id_eq] using
    polyIte polyIsEmpty (polyConst []) hpacked

private theorem polySquareChunk : IsPolyTime squareChunk := by
  unfold squareChunk
  simpa only [Function.comp_def, pow_two, id_eq] using
    (polyEncodeMul polyIdentity polyIdentity).comp polyDelimit

private theorem value_width (p : Bits) : (decodeNat p).size ≤ p.length + 1 := by
  simpa only [normalizeNat_eq_encode_decode, length_encodeNat] using length_normalizeNat_le p

private theorem jobChunk_width (p : Bits) : (jobChunk p).length ≤ 8 * (delimit p).length + 16 := by
  have h₄ : (4 * decodeNat p).size ≤ (decodeNat p).size + 2 := by
    rw [Nat.size_le, pow_add]
    rw [Nat.mul_comm (2 ^ (decodeNat p).size)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self (decodeNat p)) (by decide)
  have h₂ : (2 * decodeNat p).size ≤ (decodeNat p).size + 1 := by
    rw [Nat.size_le, pow_add]
    rw [Nat.mul_comm (2 ^ (decodeNat p).size)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self (decodeNat p)) (by decide)
  unfold jobChunk
  split
  · simp
  · rename_i hnonempty
    have hp : p ≠ [] := by
      rintro rfl
      exact hnonempty rfl
    have := List.length_pos_iff.mpr hp
    simp only [length_delimit, List.length_append, length_encodeNat]
    have := value_width p
    have : (1 : ℕ).size = 1 := rfl
    omega

private theorem squareChunk_width (p : Bits) :
    (squareChunk p).length ≤ 8 * (delimit p).length + 16 := by
  have h : (decodeNat p ^ 2).size ≤ (decodeNat p).size + (decodeNat p).size := by
    rw [Nat.size_le, pow_add, pow_two]
    exact Nat.mul_self_lt_mul_self (Nat.lt_size_self (decodeNat p))
  simp only [squareChunk, length_delimit, length_encodeNat]
  have := value_width p
  omega

private theorem jobFrames (ps : List Bits) :
    emitFrames jobChunk (framed ps) = bitEncode (jobs (positive (ps.map decodeNat))) := by
  rw [emitFrames_spec jobChunk_width]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp : p.isEmpty = true ↔ decodeNat p = 0 := by
      simp only [List.isEmpty_iff, decodeNat_eq_zero_iff]
    rw [List.flatMap_cons, ih]
    by_cases hz : decodeNat p = 0
    · simp [jobChunk, hp.mpr hz, positive, hz]
    · have hne : p.isEmpty = false := Bool.eq_false_of_not_eq_true (fun hb => hz (hp.mp hb))
      simp only [jobChunk, hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, positive,
        List.filter_cons, bne_iff_ne, ne_eq, hz, not_false_eq_true, jobs]
      have pairCode {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
          bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
      rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
      simp only [pairCode, BinaryNatEncoding.bitEncode_nat]

private theorem squareFrames (ps : List Bits) :
    emitFrames squareChunk (framed ps) = bitEncode ((ps.map decodeNat).map (· ^ 2)) := by
  rw [emitFrames_spec squareChunk_width]
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.flatMap_cons, ih]; rfl

private def sumPayload (x : Bits) : Bits := firstFrame (Partition.reduceToSubsetSum x)

private theorem polySumPayload : IsPolyTime sumPayload :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem sumPayload_eq {x : Bits} {xs : List ℕ} (h : bitDecode x = some xs) :
    sumPayload x = encodeNat xs.sum := by
  simp [sumPayload, Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS]

private def boundPayload (x : Bits) : Bits :=
  let s := decodeNat (sumPayload x)
  let q := decodeNat (sumPayload (emitFrames squareChunk x))
  encodeNat (2 * s ^ 2 + 4 * q + s)

private theorem polyBoundPayload : IsPolyTime boundPayload := by
  have hs := polySumPayload
  have hq := (polyEmitFrames polySquareChunk).comp polySumPayload
  have hss := polyEncodeMul hs hs
  have h₂ := polyEncodeMul (polyConst (encodeNat 2)) hss
  have h₄ := polyEncodeMul (polyConst (encodeNat 4)) hq
  unfold boundPayload
  simpa only [pow_two, decode_encodeNat, Function.comp_def] using
    polyEncodeAdd (polyEncodeAdd h₂ h₄) hs

private def reduction (x : Bits) : Bits :=
  if (undelimitBlocks x).isSome then
    delimit (emitFrames jobChunk x) ++ boundPayload x
  else [true]

private theorem reduction_time : IsPolyTime reduction :=
  polyIte polyUndelimitBlocksIsSome (polyPack (polyEmitFrames polyJobChunk) polyBoundPayload)
    (polyConst [true])

private theorem reduction_correct (x : Bits) :
    Partition.partitionDec x = twoMachineUnitNoWaitJobShopWeightedCompletionDec (reduction x) := by
  classical
  cases hx : undelimitBlocks x with
  | none =>
    have hd : bitDecode (α := List ℕ) x = none := by simp [decode_list_nat, hx]
    have hn : bitDecode (α := TwoMachineUnitNoWaitJobShopWeightedCompletionInstance)
        [true] = none := rfl
    simp [reduction, hx, Partition.partitionDec, hd,
      twoMachineUnitNoWaitJobShopWeightedCompletionDec, hn]
  | some ps =>
    let xs := ps.map decodeNat
    have hd : bitDecode x = some xs := by simp [xs, decode_list_nat, hx]
    have hraw : x = framed ps := blocks_decode_sound hx
    have hq : bitDecode (emitFrames squareChunk x) = some (xs.map (· ^ 2)) := by
      rw [hraw, squareFrames, bitDecode_bitEncode]
    have ht : threshold (positive xs) = threshold xs := by
      have hs : (positive xs).sum = xs.sum := by simpa using sum_positive id rfl xs
      rw [threshold, threshold, hs, sum_positive (· ^ 2) (by decide)]
    have hr : reduction x = bitEncode (shop (positive xs)) := by
      have hj : emitFrames jobChunk x = bitEncode (jobs (positive xs)) := by
        rw [hraw, jobFrames]
      simp only [reduction, hx, Option.isSome_some, ↓reduceIte, hj, boundPayload,
        sumPayload_eq hd, sumPayload_eq hq, decode_encodeNat]
      change delimit (bitEncode (jobs (positive xs))) ++ encodeNat (threshold xs) = _
      rw [← ht]
      rfl
    have hp : ∀ a ∈ positive xs, 0 < a := by
      intro a ha
      have hh := (List.mem_filter.mp ha).2
      simp only [bne_iff_ne, ne_eq] at hh
      omega
    rw [Partition.partitionDec, hd, hr, twoMachineUnitNoWaitJobShopWeightedCompletionDec,
      bitDecode_bitEncode, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
      and_iff_right (shop_wellFormed _ hp), shop_correct _ hp, partition_positive]

/-- **SAT reduces to TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME,.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (1998); Brucker and Knust, class table "Job-shop
problems with nowait". -/
public theorem satDec_polyManyOneRed_twoMachineUnitNoWaitJobShopWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoMachineUnitNoWaitJobShopWeightedCompletionDec
    := by
  have hsat := Partition.partition_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact hsat.trans ⟨reduction, reduction_time, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletion
