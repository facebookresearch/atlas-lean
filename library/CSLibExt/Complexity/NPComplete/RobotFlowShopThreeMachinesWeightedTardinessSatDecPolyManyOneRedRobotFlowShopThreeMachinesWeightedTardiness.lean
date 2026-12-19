/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardinessDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.MultipleKnapsackHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred

/-!
# SAT reduces to ROBOT FLOW SHOP, TOTAL WEIGHTED TARDINESS `F3;R1|p_ij=1;t_ik|Σw_iT_i`

This module proves `satDec_polyManyOneRed_robotFlowShopThreeMachinesWeightedTardiness`: a
polynomial-time many-one reduction from SAT to the robot flow shop with three machines, unit
operations and total weighted tardiness.

The reduction goes through PARTITION, which is NP-complete in this library. A PARTITION list
`a₁, …, aₙ` with sum `B` is sent, by the library's polynomial-time maps, first to SUBSET-SUM and
then to the MULTIPLE KNAPSACK instance with items `(2aᵢ, 2aᵢ)` and target `B`. A finite-state
rewriting of that encoding produces the scheduling instance. All second transports have length
`0`, so the robot only carries jobs from `M_1` to `M_2` and acts as a single machine:

* one job `(2aᵢ, 0, 0, 2aᵢ)` for each `aᵢ ≠ 0`;
* a separator job `(2^(2ℓ+5) - 3, 0, B + 2^(2ℓ+5), 2^(2ℓ+5) (2B + 1))`, where `ℓ` is the bit
  length of `B`;
* the bound `K = 2^(2ℓ+4) (2B + 1)`.

These numbers are concatenations of the bits of `B` with fixed and repeated chunks, so no
arithmetic is needed. A schedule within the bound must finish the separator by its due date, so
the jobs carried before it have total length at most `B`. Every job carried after it costs at
least the separator's length times its own length, which forces that total length to be at most
`B` too. Conversely, a partition gives a schedule within the bound. When the PARTITION list is
empty, or the input is not a list, the map writes instead a one-job instance that is feasible
exactly when `B = 0`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness

section Helpers

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap

/-! ### Basic facts on schedules -/

private theorem decision_bitEncode_iff
    (i : RobotFlowShopThreeMachinesWeightedTardinessInstance) :
    robotFlowShopThreeMachinesWeightedTardinessDec (bitEncode i) = true ↔
      RobotFlowShopThreeMachinesWeightedTardinessFeasible i := by
  classical
  simp [robotFlowShopThreeMachinesWeightedTardinessDec]

private theorem completion_lower_bound
    {i : RobotFlowShopThreeMachinesWeightedTardinessInstance} {a b c e f : Job i → ℕ}
    (h : IsRobotSchedule i a b c e f) (j : Job i) :
    3 + (i.1.get j).1 + (i.1.get j).2.1 ≤ f j + 1 := by
  obtain ⟨hab, hbc, hce, hef⟩ := h.1 j
  omega

private theorem weighted_tardiness_lower_bound
    {i : RobotFlowShopThreeMachinesWeightedTardinessInstance} {a b c e f : Job i → ℕ}
    (h : IsRobotSchedule i a b c e f) :
    ∑ j, (i.1.get j).2.2.2 *
        (3 + (i.1.get j).1 + (i.1.get j).2.1 - (i.1.get j).2.2.1) ≤
      ∑ j, (i.1.get j).2.2.2 * (f j + 1 - (i.1.get j).2.2.1) := by
  apply Finset.sum_le_sum
  intro j _
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (completion_lower_bound h j) _)

private theorem singleton_feasible_iff (t₁ t₂ d w K : ℕ) :
    RobotFlowShopThreeMachinesWeightedTardinessFeasible ([(t₁, t₂, d, w)], K) ↔
      w * (3 + t₁ + t₂ - d) ≤ K := by
  let : Subsingleton (Job ([(t₁, t₂, d, w)], K)) :=
    inferInstanceAs (Subsingleton (Fin 1))
  constructor
  · rintro ⟨a, b, c, e, f, hs, hcost⟩
    have hlower := (weighted_tardiness_lower_bound hs).trans hcost
    simpa [Job, Fin.sum_univ_one] using hlower
  · intro hK
    refine ⟨fun _ => 0, fun _ => 1, fun _ => 1 + t₁,
      fun _ => 2 + t₁, fun _ => 2 + t₁ + t₂, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        change 0 + 1 ≤ 1 ∧ 1 + t₁ ≤ 1 + t₁ ∧ 1 + t₁ + 1 ≤ 2 + t₁ ∧
          2 + t₁ + t₂ ≤ 2 + t₁ + t₂
        omega
      · intro j j' _
        exact Subsingleton.elim _ _
      · intro j j' _
        exact Subsingleton.elim _ _
      · intro j j' _
        exact Subsingleton.elim _ _
      · intro j j' hne
        exact (hne (Subsingleton.elim _ _)).elim
      · intro j j' hne
        exact (hne (Subsingleton.elim _ _)).elim
      · intro j j'
        have hj : j = 0 := Subsingleton.elim _ _
        have hj' : j' = 0 := Subsingleton.elim _ _
        subst j
        subst j'
        apply Finset.disjoint_left.mpr
        intro n hn hm
        change n ∈ Finset.Ico 1 (1 + t₁) at hn
        change n ∈ Finset.Ico (2 + t₁) (2 + t₁ + t₂) at hm
        simp only [Finset.mem_Ico] at hn hm
        omega
    · simpa [Job, Fin.sum_univ_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hK

private theorem positive_transports_separated {b b' p p' : ℕ}
    (hp : 0 < p) (hp' : 0 < p')
    (hd : Disjoint (Finset.Ico b (b + p)) (Finset.Ico b' (b' + p'))) :
    b + p ≤ b' ∨ b' + p' ≤ b := by
  rcases le_total b b' with h | h
  · left
    by_contra hnot
    have hmem : b' ∈ Finset.Ico b (b + p) := by
      simp only [Finset.mem_Ico]
      omega
    have hmem' : b' ∈ Finset.Ico b' (b' + p') := by
      simp only [Finset.mem_Ico]
      omega
    exact Finset.disjoint_left.mp hd hmem hmem'
  · right
    by_contra hnot
    have hmem : b ∈ Finset.Ico b (b + p) := by
      simp only [Finset.mem_Ico]
      omega
    have hmem' : b ∈ Finset.Ico b' (b' + p') := by
      simp only [Finset.mem_Ico]
      omega
    exact Finset.disjoint_left.mp hd hmem hmem'

/-- The first transports that start before job `z` fit, one after another, before it. -/
private theorem before_sum_le {i : RobotFlowShopThreeMachinesWeightedTardinessInstance}
    {a b c e f : Job i → ℕ} (hs : IsRobotSchedule i a b c e f)
    (hpos : ∀ j, 0 < (i.1.get j).1) (z : Job i) (S : Finset (Job i))
    (hS : ∀ j ∈ S, b j < b z) :
    ∑ j ∈ S, (i.1.get j).1 + 1 ≤ b z := by
  classical
  have hdisj : (S : Set (Job i)).PairwiseDisjoint
      (fun j => Finset.Ico (b j) (b j + (i.1.get j).1)) := by
    intro x _ y _ hxy
    exact hs.2.2.2.2.1 x y hxy
  have hcard := Finset.card_biUnion hdisj
  have hsub : S.biUnion (fun j => Finset.Ico (b j) (b j + (i.1.get j).1)) ⊆
      Finset.Ico 1 (b z) := by
    intro n hn
    rw [Finset.mem_biUnion] at hn
    obtain ⟨j, hj, hn⟩ := hn
    rw [Finset.mem_Ico] at hn ⊢
    have hjz := hS j hj
    have hne : j ≠ z := fun h => by
      rw [h] at hjz
      exact lt_irrefl _ hjz
    have hab := (hs.1 j).1
    rcases positive_transports_separated (hpos j) (hpos z) (hs.2.2.2.2.1 j z hne) with h | h <;>
      omega
  have hle := Finset.card_le_card hsub
  rw [hcard, Nat.card_Ico] at hle
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at hle
  have hb := (hs.1 z).1
  omega

/-! ### Schedules carrying the jobs in a prescribed order -/

private def startOf {n : ℕ} (l : Fin n → ℕ) (key : Fin n → ℕ) (t : Fin n) : ℕ :=
  ∑ s ∈ Finset.univ.filter (fun s => key s < key t), l s

private theorem prefix_add_le {n : ℕ} (l key : Fin n → ℕ) {s t : Fin n}
    (hst : key s < key t) : startOf l key s + l s ≤ startOf l key t := by
  classical
  unfold startOf
  rw [add_comm, ← Finset.sum_insert (s := Finset.univ.filter _) (a := s) (by simp)]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with rfl | hx
  · exact hst
  · exact hx.trans hst

private theorem prefix_complete_le {n : ℕ} (l key : Fin n → ℕ) (t : Fin n) :
    startOf l key t + l t ≤ ∑ s, l s := by
  classical
  unfold startOf
  rw [add_comm, ← Finset.sum_insert (s := Finset.univ.filter _) (a := t) (by simp)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem prefix_sep {n : ℕ} (l key : Fin n → ℕ) (hkey : Function.Injective key)
    {s t : Fin n} (hst : s ≠ t) :
    startOf l key s + l s ≤ startOf l key t ∨ startOf l key t + l t ≤ startOf l key s := by
  rcases lt_trichotomy (key s) (key t) with h | h | h
  · exact Or.inl (prefix_add_le l key h)
  · exact absurd (hkey h) hst
  · exact Or.inr (prefix_add_le l key h)

/-- The jobs of `A` first, then `z`, then the others. -/
private def orderKey {n : ℕ} (z : Fin n) (A : Finset (Fin n)) (j : Fin n) : ℕ :=
  if j = z then n else if j ∈ A then j.val else n + 1 + j.val

private theorem orderKey_injective {n : ℕ} (z : Fin n) (A : Finset (Fin n)) :
    Function.Injective (orderKey z A) := by
  intro s t h
  have hs := s.isLt
  have ht := t.isLt
  unfold orderKey at h
  split_ifs at h <;> exact Fin.ext (by omega)

private theorem orderKey_lt_iff {n : ℕ} (z : Fin n) (A : Finset (Fin n)) (hz : z ∉ A)
    (j : Fin n) : orderKey z A j < orderKey z A z ↔ j ∈ A := by
  have hj := j.isLt
  unfold orderKey
  by_cases h1 : j = z
  · subst h1
    simp [hz]
  · by_cases h2 : j ∈ A
    · simp only [h1, h2, ↓reduceIte, iff_true]
      omega
    · simp only [h1, h2, ↓reduceIte, iff_false]
      omega

/-! ### The gadget: a separator job and positive items -/

private theorem subset_of_feasible
    {i : RobotFlowShopThreeMachinesWeightedTardinessInstance} (z : Job i) {Lz T W R : ℕ}
    (hz : i.1.get z = (Lz, 0, T + Lz + 3, W))
    (hit : ∀ j, j ≠ z → (i.1.get j).2.1 = 0 ∧ (i.1.get j).2.2.1 = 0 ∧
      (i.1.get j).2.2.2 = (i.1.get j).1)
    (hpos : ∀ j, 0 < (i.1.get j).1)
    (hsum : ∑ j ∈ Finset.univ.erase z, (i.1.get j).1 = 2 * T)
    (hK : i.2 = Lz * T + R) (hR : R < Lz) (hW : Lz * T + R < W)
    (hf : RobotFlowShopThreeMachinesWeightedTardinessFeasible i) :
    ∃ A : Finset (Job i), z ∉ A ∧ ∑ j ∈ A, (i.1.get j).1 = T := by
  classical
  obtain ⟨a, b, c, e, f, hs, hcost⟩ := hf
  rw [hK] at hcost
  have hlz : (i.1.get z).1 = Lz := by rw [hz]
  have hzterm : (i.1.get z).2.2.2 * (f z + 1 - (i.1.get z).2.2.1) ≤ Lz * T + R :=
    (Finset.single_le_sum (f := fun j => (i.1.get j).2.2.2 * (f j + 1 - (i.1.get j).2.2.1))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ z)).trans hcost
  rw [hz] at hzterm
  dsimp only at hzterm
  have hfz : f z + 1 ≤ T + Lz + 3 := by
    by_contra h
    have h1 : W * 1 ≤ W * (f z + 1 - (T + Lz + 3)) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hstep := hs.1 z
  rw [hz] at hstep
  dsimp only at hstep
  have hbefore := before_sum_le hs hpos z ((Finset.univ.erase z).filter (fun j => b j < b z))
    (fun j hj => (Finset.mem_filter.mp hj).2)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase z)
    (fun j => b j < b z) (fun j => (i.1.get j).1)
  rw [hsum] at hsplit
  have hlower : Lz * ∑ j ∈ (Finset.univ.erase z).filter (fun j => ¬ b j < b z),
      (i.1.get j).1 ≤ Lz * T + R := by
    calc Lz * ∑ j ∈ (Finset.univ.erase z).filter (fun j => ¬ b j < b z), (i.1.get j).1
        = ∑ j ∈ (Finset.univ.erase z).filter (fun j => ¬ b j < b z),
            Lz * (i.1.get j).1 := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ (Finset.univ.erase z).filter (fun j => ¬ b j < b z),
            (i.1.get j).2.2.2 * (f j + 1 - (i.1.get j).2.2.1) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
          have hjz : j ≠ z := Finset.ne_of_mem_erase hj1
          obtain ⟨_, hd, hw⟩ := hit j hjz
          rw [hd, hw]
          have hjstep := hs.1 j
          have hpj := hpos j
          rcases positive_transports_separated (hpos j) (hpos z) (hs.2.2.2.2.1 j z hjz) with
            h | h
          · omega
          · rw [Nat.mul_comm]
            exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ ∑ j, (i.1.get j).2.2.2 * (f j + 1 - (i.1.get j).2.2.1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _)
      _ ≤ Lz * T + R := hcost
  refine ⟨(Finset.univ.erase z).filter (fun j => b j < b z), by simp, ?_⟩
  by_contra hne
  have hlate : T + 1 ≤
      ∑ j ∈ (Finset.univ.erase z).filter (fun j => ¬ b j < b z), (i.1.get j).1 := by
    omega
  have hmul := Nat.mul_le_mul_left Lz hlate
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

private theorem feasible_of_subset
    {i : RobotFlowShopThreeMachinesWeightedTardinessInstance} (z : Job i) {Lz T W R : ℕ}
    (hz : i.1.get z = (Lz, 0, T + Lz + 3, W))
    (hit : ∀ j, j ≠ z → (i.1.get j).2.1 = 0 ∧ (i.1.get j).2.2.1 = 0 ∧
      (i.1.get j).2.2.2 = (i.1.get j).1)
    (hpos : ∀ j, 0 < (i.1.get j).1)
    (hsum : ∑ j ∈ Finset.univ.erase z, (i.1.get j).1 = 2 * T)
    (hK : i.2 = Lz * T + R) (h3 : 3 * T ^ 2 + 6 * T ≤ R)
    (A : Finset (Job i)) (hzA : z ∉ A) (hA : ∑ j ∈ A, (i.1.get j).1 = T) :
    RobotFlowShopThreeMachinesWeightedTardinessFeasible i := by
  classical
  obtain ⟨st, hst⟩ : ∃ st : Job i → ℕ,
      st = startOf (fun j => (i.1.get j).1) (orderKey z A) := ⟨_, rfl⟩
  have hsep : ∀ s t, s ≠ t → st s + (i.1.get s).1 ≤ st t ∨ st t + (i.1.get t).1 ≤ st s := by
    intro s t hne
    rw [hst]
    exact prefix_sep _ _ (orderKey_injective z A) hne
  have hq : ∀ j, (i.1.get j).2.1 = 0 := by
    intro j
    by_cases h : j = z
    · rw [h, hz]
    · exact (hit j h).1
  have hlz : (i.1.get z).1 = Lz := by rw [hz]
  have hstz : st z = T := by
    rw [hst, startOf, ← hA]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact orderKey_lt_iff z A hzA j
  have hearly : ∀ j ∈ A, st j + (i.1.get j).1 ≤ T := by
    intro j hj
    rw [← hstz, hst]
    exact prefix_add_le _ _ ((orderKey_lt_iff z A hzA j).mpr hj)
  have htot : ∀ j, st j + (i.1.get j).1 ≤ Lz + 2 * T := by
    intro j
    have h := Finset.add_sum_erase Finset.univ (fun j => (i.1.get j).1) (Finset.mem_univ z)
    rw [hsum, hlz] at h
    have hc := prefix_complete_le (fun j => (i.1.get j).1) (orderKey z A) j
    rw [← hst] at hc
    omega
  refine ⟨st, fun j => st j + 1, fun j => st j + 1 + (i.1.get j).1,
    fun j => st j + 2 + (i.1.get j).1, fun j => st j + 2 + (i.1.get j).1,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    have := hq j
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  · intro s t h
    by_contra hne
    have := hpos s
    have := hpos t
    rcases hsep s t hne with h' | h' <;> omega
  · intro s t h
    have h' : st s + 1 + (i.1.get s).1 = st t + 1 + (i.1.get t).1 := h
    by_contra hne
    have := hpos s
    have := hpos t
    rcases hsep s t hne with h'' | h'' <;> omega
  · intro s t h
    have h' : st s + 2 + (i.1.get s).1 = st t + 2 + (i.1.get t).1 := h
    by_contra hne
    have := hpos s
    have := hpos t
    rcases hsep s t hne with h'' | h'' <;> omega
  · intro s t hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_Ico] at hx hx'
    dsimp only at hx hx'
    rcases hsep s t hne with h | h <;> omega
  · intro s t _
    simp only [hq, Nat.add_zero, Finset.Ico_self, Finset.disjoint_empty_left]
  · intro s t
    simp only [hq, Nat.add_zero, Finset.Ico_self, Finset.disjoint_empty_right]
  · change ∑ j, (i.1.get j).2.2.2 * (st j + 2 + (i.1.get j).1 + 1 - (i.1.get j).2.2.1) ≤ i.2
    rw [hK, ← Finset.add_sum_erase _ _ (Finset.mem_univ z), hz, hstz]
    dsimp only
    rw [show T + 2 + Lz + 1 - (T + Lz + 3) = 0 by omega, Nat.mul_zero, Nat.zero_add]
    have hfA : (Finset.univ.erase z).filter (fun j => j ∈ A) = A := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨fun h' => hzA (h' ▸ h), h⟩
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase z)
      (fun j => j ∈ A) (fun j => (i.1.get j).1)
    rw [hsum, hfA, hA] at hsplit
    calc ∑ j ∈ Finset.univ.erase z,
          (i.1.get j).2.2.2 * (st j + 2 + (i.1.get j).1 + 1 - (i.1.get j).2.2.1)
        ≤ ∑ j ∈ Finset.univ.erase z, if j ∈ A then (i.1.get j).1 * (T + 3)
            else (i.1.get j).1 * (Lz + 2 * T + 3) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjz := Finset.ne_of_mem_erase hj
          obtain ⟨_, hd, hw⟩ := hit j hjz
          rw [hd, hw]
          split_ifs with hjA
          · exact Nat.mul_le_mul_left _ (by have := hearly j hjA; omega)
          · exact Nat.mul_le_mul_left _ (by have := htot j; omega)
      _ = (T + 3) * T + (Lz + 2 * T + 3) * T := by
          rw [Finset.sum_ite, hfA, ← Finset.sum_mul, ← Finset.sum_mul, hA]
          rw [show ∑ j ∈ (Finset.univ.erase z).filter (fun j => ¬ j ∈ A), (i.1.get j).1 = T by
            omega]
          ring
      _ ≤ Lz * T + R := by nlinarith [h3]

/-! ### Instances with the separator first -/

/-- The job written for an item of length `d`. -/
private def itemJob (d : ℕ) : ℕ × ℕ × ℕ × ℕ := (d, 0, 0, d)

private theorem sum_get_fst (zs : List (ℕ × ℕ × ℕ × ℕ)) :
    ∑ k : Fin zs.length, (zs.get k).1 = (zs.map Prod.fst).sum := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (fun k : Fin (zs.length + 1) => ((z :: zs).get k).1)

private theorem exists_finset_iff_sublist (xs : List (ℕ × ℕ × ℕ × ℕ)) (B : ℕ) :
    (∃ A : Finset (Fin xs.length), (∑ i ∈ A, (xs.get i).1) = B) ↔
      ∃ s : List ℕ, s.Sublist (xs.map Prod.fst) ∧ s.sum = B := by
  classical
  induction xs generalizing B with
  | nil =>
    constructor
    · rintro ⟨A, rfl⟩
      exact ⟨[], List.Sublist.slnil, (Finset.sum_eq_zero fun i _ => i.elim0).symm⟩
    · rintro ⟨s, hs, rfl⟩
      rw [List.sublist_nil.mp hs]
      exact ⟨∅, by simp⟩
  | cons x xs ih =>
    rw [List.map_cons]
    constructor
    · rintro ⟨A, rfl⟩
      obtain ⟨s, hs, hsum⟩ := (ih (∑ i ∈ Finset.univ.filter
        (fun i : Fin xs.length => i.succ ∈ A), (xs.get i).1)).mp ⟨_, rfl⟩
      have hsplit : (∑ i ∈ A, ((x :: xs).get i).1) =
          (if (0 : Fin (xs.length + 1)) ∈ A then x.1 else 0) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin xs.length => i.succ ∈ A), (xs.get i).1 := by
        have e1 : (∑ i ∈ A, ((x :: xs).get i).1) =
            ∑ i : Fin (xs.length + 1), if i ∈ A then ((x :: xs).get i).1 else 0 := by
          rw [← Finset.sum_filter]
          congr 1
          ext
          simp
        rw [e1, Fin.sum_univ_succ, Finset.sum_filter]
        simp
      rw [hsplit, ← hsum]
      by_cases h0 : (0 : Fin (xs.length + 1)) ∈ A
      · exact ⟨x.1 :: s, hs.cons_cons x.1, by simp [h0]⟩
      · exact ⟨s, hs.cons x.1, by simp [h0]⟩
    · rintro ⟨s, hs, rfl⟩
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
      · obtain ⟨A, hA⟩ := (ih s.sum).mpr ⟨s, hs, rfl⟩
        refine ⟨A.map (Fin.succEmb _), ?_⟩
        rw [Finset.sum_map]
        simpa using hA
      · obtain ⟨A, hA⟩ := (ih r.sum).mpr ⟨r, hr, rfl⟩
        refine ⟨insert 0 (A.map (Fin.succEmb _)), ?_⟩
        rw [Finset.sum_insert (by simp), Finset.sum_map]
        simpa using hA

private theorem exists_head_iff (x : ℕ × ℕ × ℕ × ℕ) (zs : List (ℕ × ℕ × ℕ × ℕ)) (B : ℕ) :
    (∃ A : Finset (Fin (zs.length + 1)), (0 : Fin (zs.length + 1)) ∉ A ∧
      ∑ j ∈ A, ((x :: zs).get j).1 = B) ↔
      ∃ s : List ℕ, s.Sublist (zs.map Prod.fst) ∧ s.sum = B := by
  classical
  rw [← exists_finset_iff_sublist]
  constructor
  · rintro ⟨A, hA0, rfl⟩
    refine ⟨Finset.univ.filter (fun k : Fin zs.length => k.succ ∈ A), ?_⟩
    have e1 : (∑ i ∈ A, ((x :: zs).get i).1) =
        ∑ i : Fin (zs.length + 1), if i ∈ A then ((x :: zs).get i).1 else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext
      simp
    rw [e1, Fin.sum_univ_succ, Finset.sum_filter]
    simp [hA0]
  · rintro ⟨A, rfl⟩
    refine ⟨A.map (Fin.succEmb _), by simp, ?_⟩
    rw [Finset.sum_map]
    rfl

private theorem cons_feasible_iff (x : ℕ × ℕ × ℕ × ℕ) (ys : List ℕ) (K : ℕ) {Lz T W R : ℕ}
    (hx : x = (Lz, 0, T + Lz + 3, W)) (hys : ∀ d ∈ ys, 0 < d) (hLz : 0 < Lz)
    (hsum : ys.sum = 2 * T) (hK : K = Lz * T + R) (hR : R < Lz) (hW : Lz * T + R < W)
    (h3 : 3 * T ^ 2 + 6 * T ≤ R) :
    RobotFlowShopThreeMachinesWeightedTardinessFeasible (x :: ys.map itemJob, K) ↔
      ∃ s : List ℕ, s.Sublist ys ∧ s.sum = T := by
  have hfst : (ys.map itemJob).map Prod.fst = ys := by
    simp [List.map_map, Function.comp_def, itemJob]
  have hz : (x :: ys.map itemJob, K).1.get (0 : Fin ((ys.map itemJob).length + 1)) =
      (Lz, 0, T + Lz + 3, W) := hx
  have hsucc : ∀ k : Fin (ys.map itemJob).length,
      (x :: ys.map itemJob, K).1.get k.succ = itemJob ((ys.map itemJob).get k).1 := by
    intro k
    change (ys.map itemJob).get k = _
    simp [itemJob]
  have hit : ∀ j : Fin ((ys.map itemJob).length + 1), j ≠ 0 →
      ((x :: ys.map itemJob, K).1.get j).2.1 = 0 ∧
        ((x :: ys.map itemJob, K).1.get j).2.2.1 = 0 ∧
          ((x :: ys.map itemJob, K).1.get j).2.2.2 = ((x :: ys.map itemJob, K).1.get j).1 := by
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    rw [hsucc]
    simp [itemJob]
  have hpos : ∀ j : Fin ((ys.map itemJob).length + 1),
      0 < ((x :: ys.map itemJob, K).1.get j).1 := by
    intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · rw [hz]
      exact hLz
    · rw [hsucc]
      change 0 < ((ys.map itemJob).get k).1
      simp only [List.get_eq_getElem, List.getElem_map, itemJob]
      exact hys _ (List.getElem_mem _)
  have hsum' : ∑ j ∈ Finset.univ.erase (0 : Fin ((ys.map itemJob).length + 1)),
      ((x :: ys.map itemJob, K).1.get j).1 = 2 * T := by
    have h := Finset.add_sum_erase (Finset.univ : Finset (Fin ((ys.map itemJob).length + 1)))
      (fun j => ((x :: ys.map itemJob, K).1.get j).1) (Finset.mem_univ 0)
    rw [Fin.sum_univ_succ] at h
    have h2 : ∑ k : Fin (ys.map itemJob).length,
        ((x :: ys.map itemJob, K).1.get k.succ).1 = 2 * T := by
      rw [← hsum]
      have := sum_get_fst (ys.map itemJob)
      rw [hfst] at this
      exact this
    omega
  constructor
  · intro hf
    obtain ⟨A, hA0, hA⟩ := subset_of_feasible (i := (x :: ys.map itemJob, K))
      (0 : Fin ((ys.map itemJob).length + 1)) hz hit hpos hsum' hK hR hW hf
    rw [← hfst]
    exact (exists_head_iff x (ys.map itemJob) T).mp ⟨A, hA0, hA⟩
  · intro hs
    rw [← hfst] at hs
    obtain ⟨A, hA0, hA⟩ := (exists_head_iff x (ys.map itemJob) T).mpr hs
    exact feasible_of_subset (i := (x :: ys.map itemJob, K))
      (0 : Fin ((ys.map itemJob).length + 1)) hz hit hpos hsum' hK h3 A hA0 hA

/-! ### Subsets of the doubled list -/

private theorem sum_filter_ne_zero (l : List ℕ) : (l.filter (· ≠ 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : a = 0 <;> simp_all

private theorem doubled_iff (as : List ℕ) :
    (∃ s : List ℕ, s.Sublist ((as.map (· * 2)).filter (· ≠ 0)) ∧ s.sum = as.sum) ↔
      ∃ s : List ℕ, s.Sublist as ∧ s.sum * 2 = as.sum := by
  constructor
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨s₀, hs₀, rfl⟩ := List.sublist_map_iff.mp (hs.trans List.filter_sublist)
    refine ⟨s₀, hs₀, ?_⟩
    rw [← hsum, List.sum_map_mul_right]
    simp
  · rintro ⟨s, hs, hsum⟩
    refine ⟨(s.map (· * 2)).filter (· ≠ 0), (hs.map _).filter _, ?_⟩
    rw [sum_filter_ne_zero, List.sum_map_mul_right]
    simpa using hsum

/-! ### Binary numbers -/

private theorem num_pos (n : ℕ) (h : 0 < n) :
    ∃ p : PosNum, (n : Num) = .pos p ∧ (p : ℕ) = n := by
  cases e : (n : Num) with
  | zero => exfalso; have := congrArg (fun m : Num => (m : ℕ)) e; simp at this; omega
  | pos p =>
      refine ⟨p, rfl, ?_⟩
      have := congrArg (fun m : Num => (m : ℕ)) e
      simpa only [Num.to_of_nat, Num.cast_pos] using this.symm

private theorem encNat_zero : encodeNat 0 = [] := rfl

private theorem encNat_one : encodeNat 1 = [true] := rfl

private theorem encNat_bit1 (n : ℕ) : encodeNat (2 * n + 1) = true :: encodeNat n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  obtain ⟨p, hp, hpn⟩ := num_pos n hn
  have : ((2 * n + 1 : ℕ) : Num) = Num.pos (PosNum.bit1 p) := by
    apply Num.to_nat_inj.1
    rw [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit1, hpn]; omega
  unfold encodeNat; rw [this, hp]; rfl

private theorem encNat_three : encodeNat 3 = [true, true] := encNat_bit1 1

private theorem encNat_bit0 (n : ℕ) (hn : 0 < n) : encodeNat (2 * n) = false :: encodeNat n := by
  obtain ⟨p, hp, hpn⟩ := num_pos n hn
  have : ((2 * n : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
    apply Num.to_nat_inj.1
    rw [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit0, hpn]; omega
  unfold encodeNat; rw [this, hp]; rfl

private theorem encNat_ne_nil {n : ℕ} (hn : n ≠ 0) : encodeNat n ≠ [] := by
  intro h
  have := decode_encodeNat n
  rw [h] at this
  exact hn this.symm

private theorem encNat_two_pow_mul (m : ℕ) (hm : 0 < m) (k : ℕ) :
    encodeNat (2 ^ k * m) = List.replicate k false ++ encodeNat m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show 2 ^ k * 2 * m = 2 * (2 ^ k * m) by ring,
      encNat_bit0 _ (Nat.mul_pos (Nat.two_pow_pos k) hm), ih, List.replicate_succ]
    rfl

private theorem encNat_ones (m : ℕ) : encodeNat (2 ^ m - 1) = List.replicate m true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [show 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 by rw [pow_succ]; omega, encNat_bit1, ih,
      List.replicate_succ]

private theorem encNat_add_shift (m B : ℕ) :
    encodeNat (B + 2 ^ (encodeNat B).length * m) = encodeNat B ++ encodeNat m := by
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    rcases Nat.even_or_odd' B with ⟨c, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp [encNat_zero]
      · have h := ih c (by omega)
        rw [encNat_bit0 c hc, List.length_cons, pow_succ,
          show 2 * c + 2 ^ (encodeNat c).length * 2 * m =
            2 * (c + 2 ^ (encodeNat c).length * m) by ring,
          encNat_bit0 _ (Nat.add_pos_left hc _), h]
        rfl
    · have h := ih c (by omega)
      rw [encNat_bit1 c, List.length_cons, pow_succ,
        show 2 * c + 1 + 2 ^ (encodeNat c).length * 2 * m =
          2 * (c + 2 ^ (encodeNat c).length * m) + 1 by ring,
        encNat_bit1, h]
      rfl

private theorem lt_two_pow_length (B : ℕ) : B < 2 ^ (encodeNat B).length := by
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    rcases Nat.even_or_odd' B with ⟨c, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp
      · have h := ih c (by omega)
        rw [encNat_bit0 c hc, List.length_cons, pow_succ]
        omega
    · have h := ih c (by omega)
      rw [encNat_bit1 c, List.length_cons, pow_succ]
      omega

/-! ### The numbers of the gadget -/

private def pw (t : ℕ) : ℕ := 2 ^ (2 * (encodeNat t).length + 4)

private def lsep (t : ℕ) : ℕ := 2 * pw t - 3

private def bound (t : ℕ) : ℕ := pw t * (2 * t + 1)

private def wsep (t : ℕ) : ℕ := 2 * bound t

private def rsl (t : ℕ) : ℕ := pw t + 3 * t

private theorem pw_facts (t : ℕ) :
    16 ≤ pw t ∧ 3 * t + 3 < pw t ∧ 3 * t ^ 2 + 3 * t ≤ pw t := by
  have h := lt_two_pow_length t
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (encodeNat t).length := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_two_pow
  rw [← hP] at h
  have he : pw t = 16 * P ^ 2 := by
    unfold pw
    rw [hP]
    ring
  rw [he]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private theorem lsep_pos (t : ℕ) : 0 < lsep t := by
  have := (pw_facts t).1
  unfold lsep
  omega

private theorem bound_eq (t : ℕ) : bound t = lsep t * t + rsl t := by
  have := (pw_facts t).1
  obtain ⟨m, hm⟩ : ∃ m, pw t = m + 3 := ⟨pw t - 3, by omega⟩
  unfold bound lsep rsl
  rw [hm, show 2 * (m + 3) - 3 = 2 * m + 3 by omega]
  ring

private theorem rsl_lt_lsep (t : ℕ) : rsl t < lsep t := by
  have := (pw_facts t).2.1
  unfold rsl lsep
  omega

private theorem three_le_rsl (t : ℕ) : 3 * t ^ 2 + 6 * t ≤ rsl t := by
  have := (pw_facts t).2.2
  unfold rsl
  omega

private theorem bound_lt_wsep (t : ℕ) : lsep t * t + rsl t < wsep t := by
  have := (pw_facts t).1
  rw [← bound_eq]
  have hb : 0 < bound t := Nat.mul_pos (by omega) (by omega)
  unfold wsep
  omega

/-! ### The instances written by the map -/

private def gadgetInst (ds : List ℕ) (t : ℕ) :
    RobotFlowShopThreeMachinesWeightedTardinessInstance :=
  ((lsep t, 0, t + lsep t + 3, wsep t) :: (ds.filter (· ≠ 0)).map itemJob, bound t)

private def altInst (t : ℕ) : RobotFlowShopThreeMachinesWeightedTardinessInstance :=
  ([(t, 0, 3, 1)], 0)

private theorem gadgetInst_feasible_iff (as : List ℕ) :
    RobotFlowShopThreeMachinesWeightedTardinessFeasible
        (gadgetInst (as.map (· * 2)) as.sum) ↔
      ∃ s : List ℕ, s.Sublist as ∧ s.sum * 2 = as.sum := by
  rw [← doubled_iff]
  have hys : ∀ d ∈ (as.map (· * 2)).filter (· ≠ 0), 0 < d := by
    intro d hd
    have h2 := (List.mem_filter.mp hd).2
    simp only [ne_eq, decide_eq_true_eq] at h2
    omega
  have hsum : ((as.map (· * 2)).filter (· ≠ 0)).sum = 2 * as.sum := by
    rw [sum_filter_ne_zero, List.sum_map_mul_right]
    simp [mul_comm]
  exact cons_feasible_iff _ _ _ rfl hys (lsep_pos _) hsum (bound_eq _) (rsl_lt_lsep _)
    (bound_lt_wsep _) (three_le_rsl _)

private theorem altInst_feasible_iff (t : ℕ) :
    RobotFlowShopThreeMachinesWeightedTardinessFeasible (altInst t) ↔ t = 0 := by
  unfold altInst
  rw [singleton_feasible_iff]
  omega

/-! ### Bit strings -/

private theorem bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = (l.map fun a => delimit (bitEncode a)).flatten := by
  change ((l.map bitEncode).map delimit).flatten = _
  simp [List.map_map, Function.comp_def]

private theorem polyConst (c : List Bool) : IsPolyTime fun _ : List Bool => c := by
  have h : scan (fun (_ : Unit) (_ : Bool) => ((), ([] : List Bool))) (fun _ => c) () =
      fun _ => c := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  exact h ▸ polyScan _ _ _

private theorem polyFlatMap (f : Bool → List Bool) :
    IsPolyTime fun x : List Bool => x.flatMap f := by
  have h : scan (fun (_ : Unit) b => ((), f b)) (fun _ => []) () = fun x => x.flatMap f := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  exact h ▸ polyScan _ _ _

private theorem polyId : IsPolyTime (id : List Bool → List Bool) :=
  ⟨Turing.idComputableInPolyTime _⟩

/-- A copy of the chunk `c` for each bit of `e`. -/
private def fill (c : List Bool) (e : List Bool) : List Bool := e.flatMap fun _ => c

private theorem fill_replicate (k : ℕ) (b : Bool) (e : List Bool) :
    fill (List.replicate k b) e = List.replicate (k * e.length) b := by
  induction e with
  | nil => simp [fill]
  | cons x e ih =>
    rw [fill, List.flatMap_cons, ← fill, ih, ← List.replicate_add, List.length_cons]
    congr 1
    ring

private theorem polyFill (c : List Bool) : IsPolyTime (fill c) := polyFlatMap _

/-- The bits of `lsep t` from the bits `e` of `t`. -/
private def encL (e : List Bool) : List Bool :=
  [true, false] ++ (fill (List.replicate 2 true) e ++ [true, true, true])

/-- The bits of `t + lsep t + 3` from the bits `e` of `t`. -/
private def encD (e : List Bool) : List Bool :=
  e ++ (fill (List.replicate 1 false) e ++ [false, false, false, false, false, true])

/-- The bits of `wsep t` from the bits `e` of `t`. -/
private def encW (e : List Bool) : List Bool :=
  fill (List.replicate 2 false) e ++ ([false, false, false, false, false, true] ++ e)

/-- The bits of `bound t` from the bits `e` of `t`. -/
private def encK (e : List Bool) : List Bool :=
  fill (List.replicate 2 false) e ++ ([false, false, false, false, true] ++ e)

private theorem encL_eq (t : ℕ) : encL (encodeNat t) = encodeNat (lsep t) := by
  have h8 : 8 ≤ 2 ^ (2 * (encodeNat t).length + 3) :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hl : lsep t = 2 * (2 * (2 ^ (2 * (encodeNat t).length + 3) - 1)) + 1 := by
    unfold lsep pw
    rw [show 2 * (encodeNat t).length + 4 = (2 * (encodeNat t).length + 3) + 1 by ring,
      pow_succ]
    omega
  rw [hl, encNat_bit1, encNat_bit0 _ (by omega), encNat_ones, encL, fill_replicate]
  simp [List.replicate_add]

private theorem encD_eq (t : ℕ) : encD (encodeNat t) = encodeNat (t + lsep t + 3) := by
  have h16 := (pw_facts t).1
  have hd : lsep t + 3 = 2 ^ (encodeNat t).length * 2 ^ ((encodeNat t).length + 5) := by
    rw [show 2 ^ (encodeNat t).length * 2 ^ ((encodeNat t).length + 5) = 2 * pw t by
      unfold pw
      ring]
    unfold lsep
    omega
  rw [Nat.add_assoc, hd, encNat_add_shift,
    show 2 ^ ((encodeNat t).length + 5) = 2 ^ ((encodeNat t).length + 5) * 1 by ring,
    encNat_two_pow_mul 1 (by norm_num), encD, fill_replicate, encNat_one]
  simp [List.replicate_add]

private theorem encW_eq (t : ℕ) : encW (encodeNat t) = encodeNat (wsep t) := by
  rw [wsep, bound, pw, show 2 * (2 ^ (2 * (encodeNat t).length + 4) * (2 * t + 1)) =
      2 ^ (2 * (encodeNat t).length + 5) * (2 * t + 1) by ring,
    encNat_two_pow_mul _ (by omega), encNat_bit1, encW, fill_replicate]
  simp [List.replicate_add]

private theorem encK_eq (t : ℕ) : encK (encodeNat t) = encodeNat (bound t) := by
  rw [bound, pw, encNat_two_pow_mul _ (by omega), encNat_bit1, encK, fill_replicate]
  simp [List.replicate_add]

private theorem polyEncL : IsPolyTime encL :=
  polyAppend (polyConst _) (polyAppend (polyFill _) (polyConst _))

private theorem polyEncD : IsPolyTime encD :=
  polyAppend polyId (polyAppend (polyFill _) (polyConst _))

private theorem polyEncW : IsPolyTime encW :=
  polyAppend (polyFill _) (polyAppend (polyConst _) polyId)

private theorem polyEncK : IsPolyTime encK :=
  polyAppend (polyFill _) (polyAppend (polyConst _) polyId)

/-- The frame of the separator job, from the bits of `t`. -/
private def sepBits (e : List Bool) : List Bool :=
  delimit (delimit (encL e) ++ (delimit [] ++ (delimit (encD e) ++ encW e)))

private theorem polySepBits : IsPolyTime sepBits :=
  (polyAppend (polyEncL.comp polyDelimit)
    (polyAppend (polyConst _) (polyAppend (polyEncD.comp polyDelimit) polyEncW))).comp
    polyDelimit

private theorem sepBits_eq (t : ℕ) :
    sepBits (encodeNat t) =
      delimit (bitEncode ((lsep t, 0, t + lsep t + 3, wsep t) : ℕ × ℕ × ℕ × ℕ)) := by
  rw [sepBits, encL_eq, encD_eq, encW_eq]
  rfl

/-- The job of the one-job instance, from the bits of `t`. -/
private def altBits (e : List Bool) : List Bool :=
  delimit (delimit e ++ (delimit [] ++ (delimit [true, true] ++ [true])))

private theorem polyAltBits : IsPolyTime altBits :=
  (polyAppend polyDelimit (polyConst _)).comp polyDelimit

/-! ### Rewriting the item frames -/

private inductive ISt
  | start
  | inBit
  | afterBit
  | copy
  | dead

private def ISt.toFin : ISt → Fin 5
  | .start => 0
  | .inBit => 1
  | .afterBit => 2
  | .copy => 3
  | .dead => 4

private instance : Finite ISt :=
  Finite.of_injective ISt.toFin (by
    intro a b h
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

/-- Copy the first field of an item frame `(d, d)`, insert two empty fields and copy the second
field; an item with empty first field (`d = 0`) writes nothing. -/
private def itemStep : ISt → Bool → ISt × List Bool
  | .start, true => (.inBit, [true])
  | .start, false => (.dead, [])
  | .inBit, b => (.afterBit, [b])
  | .afterBit, true => (.inBit, [true])
  | .afterBit, false => (.copy, [false, false, false])
  | .copy, b => (.copy, [b])
  | .dead, _ => (.dead, [])

private def itemFin : ISt → List Bool := fun _ => []

private theorem item_copy (r : List Bool) : scan itemStep itemFin .copy r = r := by
  induction r with
  | nil => rfl
  | cons b r ih => simp [scan, itemStep, ih]

private theorem item_after (p r : List Bool) :
    scan itemStep itemFin .afterBit (delimit p ++ r) =
      delimit p ++ ([false, false] ++ scan itemStep itemFin .copy r) := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [scan, itemStep, ih, delimit]

private theorem item_scan (a : ℕ) :
    scan itemStep itemFin .start (bitEncode (a, a)) =
      if a = 0 then [] else bitEncode (itemJob a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rfl
  · simp only [ha, ↓reduceIte, itemJob, bitEncode_pair,
      MetaMathlibExt.BinaryNatEncoding.bitEncode_nat]
    obtain ⟨b, e, he⟩ := List.exists_cons_of_ne_nil (encNat_ne_nil ha)
    rw [he, encNat_zero]
    simp only [delimit, List.cons_append, scan, itemStep]
    rw [item_after, item_copy]
    simp

/-- Drop the empty frames of a sequence of frames. -/
private def dropStep : Option Bool → Bool → Option Bool × List Bool
  | none, false => (none, [])
  | none, true => (some false, [true])
  | some false, b => (some true, [b])
  | some true, true => (some false, [true])
  | some true, false => (none, [false])

private theorem drop_after (p r : List Bool) :
    scan dropStep (fun _ => []) (some true) (delimit p ++ r) =
      delimit p ++ scan dropStep (fun _ => []) none r := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [scan, dropStep, ih, delimit]

private theorem drop_frame (p r : List Bool) :
    scan dropStep (fun _ => []) none (delimit p ++ r) =
      (if p = [] then [] else delimit p) ++ scan dropStep (fun _ => []) none r := by
  cases p with
  | nil => rfl
  | cons c p => simp [scan, dropStep, drop_after, delimit]

/-- The item frames of the scheduling instance, from the item frames of the knapsack
instance. -/
private def itemsOut (x : List Bool) : List Bool :=
  scan dropStep (fun _ => []) none (frameMap itemStep itemFin .start x)

private theorem polyItemsOut : IsPolyTime itemsOut :=
  (polyFrameMap itemStep itemFin .start).comp (polyScan _ _ _)

private theorem itemsOut_eq (ds : List ℕ) :
    itemsOut (bitEncode (ds.map fun a => (a, a))) =
      bitEncode ((ds.filter (· ≠ 0)).map itemJob) := by
  unfold itemsOut
  change scan dropStep (fun _ => []) none (frameMap itemStep itemFin .start
    ((((ds.map fun a => (a, a)).map bitEncode).map delimit).flatten)) = _
  rw [frameMap_frames, bitEncode_list]
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [drop_frame, ih, item_scan]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have hne : bitEncode (itemJob a) ≠ [] := by
        rw [itemJob, bitEncode_pair]
        cases h : bitEncode a <;> simp [delimit]
      simp [ha, hne]

/-! ### The map -/

/-- The bits of the target of a knapsack encoding (its last field). -/
private def targetOf (y : List Bool) : List Bool := field false true (field false true y)

/-- The scheduling instance written when the knapsack instance has items. -/
private def mainOut (y : List Bool) : List Bool :=
  delimit (sepBits (targetOf y) ++ itemsOut (field true false y)) ++ encK (targetOf y)

/-- The one-job instance written when the knapsack instance has no items. -/
private def altOut (y : List Bool) : List Bool := delimit (altBits (targetOf y))

private def gateStep (keep : Bool) : Option Bool → Bool → Option Bool × List Bool
  | none, b => (some (b == keep), [])
  | some m, b => (some m, if m then [b] else [])

private theorem gate_some (keep m : Bool) (z : List Bool) :
    scan (gateStep keep) (fun _ => []) (some m) z = if m then z else [] := by
  induction z with
  | nil => cases m <;> rfl
  | cons b z ih => cases m <;> simp_all [scan, gateStep]

private def firstStep : Bool → Bool → Bool × List Bool := fun q b => (false, if q then [b] else [])

private theorem first_false (z : List Bool) : scan firstStep (fun _ => []) false z = [] := by
  induction z with
  | nil => rfl
  | cons b z ih => simpa [scan, firstStep] using ih

/-- Choose `mainOut` or `altOut` by the first bit. -/
private def core (y : List Bool) : List Bool :=
  scan (gateStep true) (fun _ => []) none (scan firstStep (fun _ => []) true y ++ mainOut y) ++
    scan (gateStep false) (fun _ => []) none (scan firstStep (fun _ => []) true y ++ altOut y)

private theorem core_cons (b : Bool) (z : List Bool) :
    core (b :: z) = if b then mainOut (b :: z) else altOut (b :: z) := by
  unfold core
  simp only [scan, firstStep, ite_true, first_false, List.singleton_append, gateStep, gate_some]
  cases b <;> simp

private theorem polyTarget : IsPolyTime targetOf :=
  (polyField false true).comp (polyField false true)

private theorem polyCore : IsPolyTime core := by
  have hfirst : IsPolyTime (scan firstStep (fun _ => []) true) := polyScan _ _ _
  have hmain : IsPolyTime mainOut :=
    polyAppend ((polyAppend (polyTarget.comp polySepBits)
      ((polyField true false).comp polyItemsOut)).comp polyDelimit) (polyTarget.comp polyEncK)
  have halt : IsPolyTime altOut := (polyTarget.comp polyAltBits).comp polyDelimit
  exact polyAppend ((polyAppend hfirst hmain).comp (polyScan _ _ _))
    ((polyAppend hfirst halt).comp (polyScan _ _ _))

/-- The reduction from PARTITION. -/
private def reduce : List Bool → List Bool :=
  core ∘ (MultipleKnapsack.reduceFromSubsetSum ∘ Partition.reduceToSubsetSum)

private theorem polyReduce : IsPolyTime reduce :=
  (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    MultipleKnapsack.HardnessMachine.isPolyTime_reduceFromSubsetSum).comp
    polyCore

private theorem target_eq (ds : List ℕ) (t : ℕ) :
    targetOf (bitEncode (MultipleKnapsack.fromSubsetSum ds t)) = encodeNat t := by
  change field false true (field false true (delimit (bitEncode (ds.map fun a => (a, a))) ++
    (delimit (bitEncode [t]) ++ bitEncode t))) = _
  simp [field_delimit]

private theorem core_nil (t : ℕ) :
    core (bitEncode (MultipleKnapsack.fromSubsetSum [] t)) = bitEncode (altInst t) := by
  have hy : bitEncode (MultipleKnapsack.fromSubsetSum [] t) =
      false :: (delimit (bitEncode [t]) ++ bitEncode t) := rfl
  rw [hy, core_cons, ← hy]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [altOut, target_eq]
  simp [altBits, altInst, bitEncode_pair, bitEncode_list, encNat_three, encNat_one,
    encNat_zero, MetaMathlibExt.BinaryNatEncoding.bitEncode_nat]

private theorem core_ne_nil (ds : List ℕ) (t : ℕ) (hds : ds ≠ []) :
    core (bitEncode (MultipleKnapsack.fromSubsetSum ds t)) = bitEncode (gadgetInst ds t) := by
  have hy : bitEncode (MultipleKnapsack.fromSubsetSum ds t) =
      delimit (bitEncode (ds.map fun a => (a, a))) ++
        (delimit (bitEncode [t]) ++ bitEncode t) := rfl
  obtain ⟨a, ds', rfl⟩ := List.exists_cons_of_ne_nil hds
  have hne : bitEncode ((a :: ds').map fun a => (a, a)) ≠ [] := by
    rw [bitEncode_list, List.map_cons, List.map_cons, List.flatten_cons]
    cases h : delimit (bitEncode (a, a)) with
    | nil => cases hb : bitEncode (a, a) <;> simp [hb, delimit] at h
    | cons _ _ => simp
  obtain ⟨c, z, hz⟩ := List.exists_cons_of_ne_nil hne
  have hhead : bitEncode (MultipleKnapsack.fromSubsetSum (a :: ds') t) =
      true :: ((c :: delimit z) ++ (delimit (bitEncode [t]) ++ bitEncode t)) := by
    rw [hy, hz]
    rfl
  rw [hhead, core_cons, ← hhead]
  simp only [↓reduceIte]
  rw [mainOut, target_eq, hy]
  simp only [field_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil]
  rw [itemsOut_eq, sepBits_eq, encK_eq]
  rfl

private theorem partitionRed : Cslib.Complexity.PolyManyOneRed
    Partition.partitionDec robotFlowShopThreeMachinesWeightedTardinessDec := by
  classical
  refine ⟨reduce, polyReduce, fun x => ?_⟩
  have hmk (ds : List ℕ) (t : ℕ) :
      MultipleKnapsack.reduceFromSubsetSum (Cslib.Complexity.Karp.encodeSS ds t) =
        bitEncode (MultipleKnapsack.fromSubsetSum ds t) := by
    unfold MultipleKnapsack.reduceFromSubsetSum
    rw [Cslib.Complexity.Karp.SSVerify.decodeSS_eq_some.mpr rfl]
  rw [Bool.eq_iff_iff]
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    have hr : reduce x = bitEncode (altInst 1) := by
      change core (MultipleKnapsack.reduceFromSubsetSum (Partition.reduceToSubsetSum x)) = _
      rw [Partition.reduceToSubsetSum, h]
      change core (MultipleKnapsack.reduceFromSubsetSum
        (Cslib.Complexity.Karp.encodeSS [] 1)) = _
      rw [hmk, core_nil]
    rw [hr, decision_bitEncode_iff, altInst_feasible_iff]
    simp [Partition.partitionDec, h]
  | some as =>
    have hr : reduce x =
        core (bitEncode (MultipleKnapsack.fromSubsetSum (as.map (· * 2)) as.sum)) := by
      change core (MultipleKnapsack.reduceFromSubsetSum (Partition.reduceToSubsetSum x)) = _
      rw [Partition.reduceToSubsetSum, h]
      exact congrArg core (hmk _ _)
    have hp : Partition.partitionDec x = true ↔
        ∃ s : List ℕ, s.Sublist as ∧ s.sum * 2 = as.sum := by
      unfold Partition.partitionDec
      rw [h]
      exact decide_eq_true_iff
    rw [hp, hr]
    rcases as with _ | ⟨a, as'⟩
    · rw [List.map_nil, List.sum_nil, core_nil, decision_bitEncode_iff, altInst_feasible_iff]
      simp
    · rw [core_ne_nil _ _ (by simp), decision_bitEncode_iff, gadgetInst_feasible_iff]

end Helpers

/-- **SAT reduces to ROBOT FLOW SHOP, TOTAL WEIGHTED TARDINESS `F3;R1|p_ij=1;t_ik|Σw_iT_i`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Knust (1999), as recorded by Brucker and Knust; Hurink and
Knust (2001) for the model. -/
public theorem satDec_polyManyOneRed_robotFlowShopThreeMachinesWeightedTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopThreeMachinesWeightedTardinessDec
    := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    (MetaMathlibExt.Complexity.NPComplete.Partition.partition_npComplete.2 _
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP) partitionRed

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness
