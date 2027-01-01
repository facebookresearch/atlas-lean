/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FLOW SHOP `F3|p_ij=1;chains|Σw_iC_i` is NP-complete

Source:
V. S. Tanaev, Y. N. Sotskov and V. A. Strusevich, *Scheduling Theory. Multi-Stage Systems*,
Mathematics and its Applications 285, Kluwer Academic Publishers, Dordrecht (1994),
doi:10.1007/978-94-011-1192-8; recorded as strongly NP-hard (a minimal NP-hard problem) in
P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Flow-shop problems
without preemption" (University of Osnabrück,
http://www2.informatik.uni-osnabrueck.de/knust/class/), problem `F3|p_ij=1;chains|Σw_iC_i`,
credited to Tanaev et al. (1994).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletionDefs
public import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletionDefs
import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# FLOW SHOP `F3|p_ij=1;chains|Σw_iC_i` is NP-complete

There are three machines `M₁, M₂, M₃` in a flow shop and `n` jobs. Each job `i` consists of three
operations `O_i1, O_i2, O_i3` with unit processing times (`p_ij = 1`); `O_ij` is processed on
`M_j`, and `O_i,j+1` cannot start before `O_ij` is completed. Each machine processes at most one
operation at a time. The jobs are subject to precedence constraints forming chains (every job
has at most one immediate predecessor and at most one immediate successor): if `i` precedes `j`,
then `j` cannot start before `i` is completed. `C_i` is the completion time of the last operation
of job `i`. Each job has a weight `w_i`. Given an integer `K`, the question is whether some
feasible schedule has total weighted completion time `Σw_iC_i ≤ K`.

The chain conditions and the schedule predicate are those of `F3UnitChainsLateJobsDefs`
(`F3|p_ij=1;chains|ΣU_i`). Binary encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletionMemNP`. This module proves the
remaining polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletion

open F3UnitChainsLateJobs (IsSchedule)

/-- Every job of a schedule can be moved to run without waiting, ending at its old completion
time. -/
theorem isSchedule_noWait {n : ℕ} {e : List (ℕ × ℕ)} {S : Fin n → Fin 3 → ℕ}
    (hs : IsSchedule n e S) :
    IsSchedule n e (fun j k => S j 2 - 2 + (k : ℕ)) ∧ ∀ j, 2 ≤ S j 2 := by
  have two (j : Fin n) : 2 ≤ S j 2 := by have := hs.1 j; omega
  refine ⟨⟨fun j => ?_, fun k j j' h => ?_, fun j j' h => ?_⟩, two⟩
  · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; omega
  · have := two j; have := two j'
    dsimp only
    rcases hs.2.1 2 j j' h with h' | h' <;> [left; right] <;> omega
  · have := hs.2.2 j j' h; have := hs.1 j'; have := two j
    simp only [Fin.isValue, Fin.val_two, Fin.val_zero]; omega

/-- Feasibility as a choice of distinct start slots on a single machine: consecutive jobs of a
chain are at least three slots apart, and job `j` completes at its slot plus three. -/
theorem feasible_iff_slots (i : F3UnitChainsWeightedCompletionInstance) :
    F3UnitChainsWeightedCompletionFeasible i ↔
      ∃ s : Fin i.1.length → ℕ, Function.Injective s ∧
        (∀ a b : Fin i.1.length, ((a : ℕ), (b : ℕ)) ∈ i.2.1 → s a + 3 ≤ s b) ∧
        ∑ j, i.1.get j * (s j + 3) ≤ i.2.2 := by
  constructor
  · rintro ⟨S, hs, hk⟩
    obtain ⟨hnw, two⟩ := isSchedule_noWait hs
    refine ⟨fun j => S j 2 - 2, fun a b hab => ?_, fun a b h => ?_, ?_⟩
    · by_contra hne
      rcases hnw.2.1 0 a b hne with h | h <;> simp only [Fin.val_zero, add_zero] at h <;>
        dsimp only at hab <;> omega
    · exact hnw.2.2 a b h
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hk
      have := two j; dsimp only; congr 1; omega
  · rintro ⟨s, hinj, hch, hk⟩
    refine ⟨fun j k => s j + (k : ℕ), ⟨fun j => ?_, fun k a b h => ?_, fun a b h => ?_⟩, ?_⟩
    · simp
    · have := hinj.ne h; dsimp only; omega
    · have := hch a b h; dsimp only; simp only [Fin.isValue, Fin.val_two, Fin.val_zero]; omega
    · simpa using hk

open Finset
open UnitFlowShopChainsWeightedCompletion (unitFlowShopChainsWeightedCompletionDec)

-- Occupied slots and weighted prefixes.
private theorem packing_bound {n : ℕ} {s : ℕ → ℕ} (hs : Set.InjOn s ↑(range n)) :
    (∑ j ∈ range n, j) ≤ ∑ j ∈ range n, s j ∧
    ((∑ j ∈ range n, s j) ≤ ∑ j ∈ range n, j → (range n).image s = range n) := by
  let t := (range n).image s
  have ht : t.card = n := (card_image_iff.mpr hs).trans (card_range _)
  have hc : (range n \ t).card = (t \ range n).card := by
    apply card_sdiff_comm; simp [ht]
  have h₁ : (∑ j ∈ range n \ t, j) + (range n \ t).card ≤ (range n \ t).card * n := by
    have hl : (∑ j ∈ range n \ t, (j + 1)) ≤ ∑ _ ∈ range n \ t, n :=
      sum_le_sum fun _ hj => Nat.succ_le_of_lt (mem_range.mp (mem_sdiff.mp hj).1)
    rw [sum_add_distrib, sum_const, sum_const] at hl
    simpa using hl
  have h₂ : (t \ range n).card * n ≤ ∑ j ∈ t \ range n, j := by
    simpa using (sum_le_sum (s := t \ range n) (f := fun _ => n) (g := fun j => j)
      fun j hj => not_lt.mp (mt mem_range.mpr (mem_sdiff.mp hj).2))
  have h₃ := sum_sdiff (f := id) (inter_subset_left (s₁ := range n) (s₂ := t))
  have h₄ := sum_sdiff (f := id) (inter_subset_right (s₁ := range n) (s₂ := t))
  rw [show range n \ (range n ∩ t) = range n \ t by ext; simp] at h₃
  rw [show t \ (range n ∩ t) = t \ range n by ext; simp] at h₄
  have he : (∑ j ∈ t, j) = ∑ j ∈ range n, s j := sum_image hs
  simp only [id_eq] at h₃ h₄
  rw [hc] at h₁
  refine ⟨by omega, fun h => ?_⟩
  have hzero : (t \ range n).card = 0 := by omega
  exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hzero))
    (by rw [ht, card_range])

private theorem priority_order {n : ℕ} {s : ℕ → ℕ} (hs : Set.InjOn s ↑(range n)) :
    (∑ j ∈ range n, (n - j) * j) ≤ ∑ j ∈ range n, (n - j) * s j ∧
    ((∑ j ∈ range n, (n - j) * s j) ≤ ∑ j ∈ range n, (n - j) * j →
      ∀ j < n, s j = j) := by
  have expand (f : ℕ → ℕ) (k : ℕ) : (∑ j ∈ range k, (k - j) * f j) =
      ∑ i ∈ range k, ∑ j ∈ range (i + 1), f j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ (fun i => ∑ j ∈ range (i + 1), f j), ← ih,
        sum_range_succ f, ← add_assoc, ← sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [show k + 1 - j = k - j + 1 by omega, add_mul, one_mul]
      · simp
  rw [expand (fun i => i) n, expand s n]
  have aux (k : ℕ) (hk : k ≤ n) := packing_bound
    (hs.mono (show (range k : Set ℕ) ⊆ ↑(range n) from coe_subset.mpr (range_mono hk)))
  have hle (j : ℕ) (hj : j ∈ range n) := (aux (j + 1) (mem_range.mp hj)).1
  refine ⟨sum_le_sum hle, fun h j hj => ?_⟩
  have eq := (sum_eq_sum_iff_of_le hle).mp (le_antisymm (sum_le_sum hle) h)
  have he := eq j (mem_range.mpr hj)
  have hp : (∑ i ∈ range j, i) = ∑ i ∈ range j, s i := by
    cases j with
    | zero => simp
    | succ k => exact eq k (mem_range.mpr (by omega))
  rw [sum_range_succ, sum_range_succ, hp] at he
  omega

-- A row has two frame blocks of length n + 3 and one input block of length n + 4.
-- The three columns have offsets 1, 2 and 0 modulo 3 respectively.
private def span (n : ℕ) := 3 * (n + 3)
private def step (n : ℕ) := span n + 1
private def area (n : ℕ) := step n * n

private def reward (n : ℕ) (f g : ℕ → ℕ) :=
  ∑ j ∈ range n, (n - j) * (f j + g j + 6)

private def ideal (n : ℕ) :=
  ∑ j ∈ range n, (n - j) * (2 * (step n * j) + 9)

-- Row offsets are measured from `span n * j` in row j.
private theorem ordered_rows {n : ℕ} (r : ℕ → Fin 3 → ℕ)
    (within : ∀ j < n, Function.Injective (fun p => r j p % 3))
    (next : ∀ j, j + 1 < n → ∀ p q, r j p % 3 = r (j + 1) q % 3 →
      r j p + (if p = 0 then 3 else 0) ≤ r (j + 1) q)
    (last : ∀ j < n, j + 1 = n → ∀ p, r j p + (if p = 0 then 3 else 0) ≤ n + 2) :
    (∀ j < n, (∑ p, r j p) ≤ 3 * j + 3) ∧ Set.InjOn (fun j => r j 0) ↑(range n) := by
  let phase (j : ℕ) (p : Fin 3) : Fin 3 := ⟨r j p % 3, by omega⟩
  have perm (j : ℕ) (hj : j < n) : Function.Bijective (phase j) :=
    (Finite.injective_iff_bijective).mp fun _ _ h => within j hj (congrArg Fin.val h)
  have between (j : ℕ) (_ : j < n) (k : ℕ) (hk : k < n) (hjk : j < k) (p q : Fin 3)
      (he : r j p % 3 = r k q % 3) : r j p + (if p = 0 then 3 else 0) ≤ r k q := by
    induction k generalizing q with
    | zero => omega
    | succ k ih =>
      by_cases h : j = k
      · subst k; exact next j hk p q he
      obtain ⟨z, hz⟩ := (perm k (by omega)).surjective (phase (k+1) q)
      have he' : r k z % 3 = r (k+1) q % 3 := congrArg Fin.val hz
      exact (ih (by omega) (by omega) z (he.trans he'.symm)).trans
        ((Nat.le_add_right _ _).trans (next k hk z q he'))
  have inc (j : ℕ) (hj : j < n) :
      (∑ p, r j p) + 3 ≤ if j + 1 = n then 3 * n + 3 else ∑ p, r (j + 1) p := by
    have hs : (∑ p, r j p) + 3 = ∑ p, (r j p + if p = 0 then 3 else 0) := by
      rw [sum_add_distrib]; simp
    rw [hs]
    split
    · rename_i he
      have h₀ := last j hj he 0
      have h₁ := last j hj he 1
      have h₂ := last j hj he 2
      have ne₁ := (within j hj).ne (show (0 : Fin 3) ≠ 1 by decide)
      have ne₂ := (within j hj).ne (show (0 : Fin 3) ≠ 2 by decide)
      have ne₃ := (within j hj).ne (show (1 : Fin 3) ≠ 2 by decide)
      simp only [Fin.sum_univ_three, Fin.isValue, ite_true, one_ne_zero,
        show (2 : Fin 3) ≠ 0 by decide, ite_false, add_zero] at h₀ h₁ h₂ ⊢
      have h01 : r j 0 + 3 ≠ r j 1 := fun h => ne₁ (by rw [← h, Nat.add_mod_right])
      have h02 : r j 0 + 3 ≠ r j 2 := fun h => ne₂ (by rw [← h, Nat.add_mod_right])
      have h12 : r j 1 ≠ r j 2 := fun h => ne₃ (by rw [h])
      clear ne₁ ne₂ ne₃
      omega
    · rename_i he
      let e := (Equiv.ofBijective (phase j) (perm j hj)).trans
        (Equiv.ofBijective (phase (j+1)) (perm (j+1) (by omega))).symm
      rw [← Equiv.sum_comp e (r (j + 1))]
      apply sum_le_sum
      intro p _
      apply between j hj (j+1) (by omega) (by omega) p (e p)
      have ep : phase (j + 1) (e p) = phase j p :=
        (Equiv.ofBijective (phase (j+1)) (perm (j+1) (by omega))).apply_symm_apply _
      exact congrArg Fin.val ep.symm
  constructor
  · intro j hj
    suffices ∀ d k, k + d = n → k < n → (∑ p, r k p) ≤ 3 * k + 3 from
      this (n-j) j (by omega) hj
    intro d
    induction d with
    | zero => intros; omega
    | succ d ih =>
      intro k h hk
      have hk' := inc k hk
      split at hk'
      · omega
      · have := ih (k+1) (by omega) (by omega); omega
  · intro j hj k hk he
    replace hj := mem_range.mp hj
    replace hk := mem_range.mp hk
    change r j 0 = r k 0 at he
    rcases lt_trichotomy j k with h|h|h
    · have := between j hj k hk h 0 0 (by rw [he]); simp [he] at this
    · exact h
    · have := between k hk j hj h 0 0 (by rw [he]); simp [he] at this

private structure Rods (n : ℕ) (s : ℕ → Fin 3 → ℕ) : Prop where
  finish : ∀ i < n, ∀ p, s i p + span n + (if p = 0 then 3 else 0) ≤ area n + 2
  chain : ∀ i, i + 1 < n → ∀ p, p ≠ 0 → s i p + span n ≤ s (i+1) p
  sep : ∀ i < n, ∀ k < n, ∀ p q, (i, p) ≠ (k, q) → s i p % 3 = s k q % 3 →
    s i p + span n + (if p = 0 then 3 else 0) ≤ s k q ∨
    s k q + span n + (if q = 0 then 3 else 0) ≤ s i p

private theorem rods_layers {n : ℕ} {s : ℕ → Fin 3 → ℕ} (R : Rods n s) :
    ∃ d : ℕ → ℕ, Set.InjOn d ↑(range n) ∧ (range n).image d = range n ∧
      ∀ i < n, ∀ p, let j := if p = 0 then d i else i
                    span n * j ≤ s i p ∧ s i p < span n * (j + 1) := by
  have h : n + 2 < span n := by unfold span; omega
  have hn : area n = span n * n + n := by simp [area, step, add_mul]
  have chain (i k : ℕ) (hi : i ≤ k) (hk : k < n) (p : Fin 3) (hp : p ≠ 0) :
      s i p + span n * k ≤ s k p + span n * i := by
    induction k with
    | zero => have : i = 0 := by omega
              subst i; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hi with he|he
      · subst i; exact le_rfl
      have := ih (by omega) (by omega)
      have := R.chain k hk p hp
      rw [Nat.mul_succ]; omega
  let d (i : ℕ) := s i 0 / span n
  have dh (i : ℕ) (hi : i < n) : d i < n := by
    have := R.finish i hi 0
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < span n)).mpr
    rw [mul_comm n]; omega
  have bounds (i : ℕ) (hi : i < n) (p : Fin 3) :
      let j := if p = 0 then d i else i
      span n * j ≤ s i p ∧ s i p < span n * (j + 1) := by
    dsimp only
    split
    · rename_i he; subst p
      have hmod := Nat.mod_lt (s i 0) (show 0 < span n by omega)
      have hd := Nat.div_add_mod (s i 0) (span n)
      unfold d; rw [Nat.mul_succ]; omega
    · rename_i hp
      have lo := chain 0 i (by omega) hi p hp
      have up := chain i (n-1) (by omega) (by omega) p hp
      have ef := R.finish (n-1) (by omega) p
      have hm : span n * n = span n * (n-1) + span n := by
        rw [← Nat.mul_succ, show (n-1).succ = n by omega]
      rw [Nat.mul_succ]; rw [mul_zero] at lo; omega
  have inj : Set.InjOn d ↑(range n) := by
    intro i hi k hk he
    replace hi := mem_range.mp hi
    replace hk := mem_range.mp hk
    have hj := dh i hi
    have unique (a b : ℕ) (ha : a < n) (hb : b < n) (p q : Fin 3)
        (h₁ : (if p = 0 then d a else a) = d i) (h₂ : (if q = 0 then d b else b) = d i)
        (hne : (a,p) ≠ (b,q)) : s a p % 3 ≠ s b q % 3 := by
      intro hmod
      have hx := bounds a ha p
      have hy := bounds b hb q
      dsimp only at hx hy
      rw [h₁, Nat.mul_succ] at hx
      rw [h₂, Nat.mul_succ] at hy
      have := R.sep a ha b hb p q hne hmod
      omega
    by_contra hne
    have u := unique i k hi hk 0 0 rfl (by simp [he]) (by simp [hne])
    have v := unique i (d i) hi hj 0 1 rfl (by simp) (by simp)
    have w := unique i (d i) hi hj 0 2 rfl (by simp) (by simp)
    have x := unique k (d i) hk hj 0 1 (by simp [he]) (by simp) (by simp)
    have y := unique k (d i) hk hj 0 2 (by simp [he]) (by simp) (by simp)
    have z := unique (d i) (d i) hj hj 1 2 (by simp) (by simp) (by simp)
    omega
  exact ⟨d, inj, eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i hi => mem_range.mpr (dh i (mem_range.mp hi)))
    (card_image_iff.mpr inj).ge, bounds⟩

private theorem clock {n : ℕ} {s : ℕ → Fin 3 → ℕ} (R : Rods n s) :
    reward n (s · 1) (s · 2) ≤ ideal n ∧
    (ideal n ≤ reward n (s · 1) (s · 2) → ∃ d : ℕ → ℕ, Set.InjOn d ↑(range n) ∧
      (∀ i < n, d i < n) ∧ ∀ i < n, s i 0 = step n * d i) := by
  obtain ⟨d, hd, him, hb⟩ := rods_layers R
  have dh (i : ℕ) (hi : i < n) : d i < n := mem_range.mp
    (him ▸ mem_image_of_mem d (mem_range.mpr hi) : d i ∈ range n)
  have inv : ∀ j : ℕ, ∃ i : ℕ, j < n → i < n ∧ d i = j := by
    intro j
    by_cases hj : j < n
    · have hm : j ∈ (range n).image d := by rw [him]; exact mem_range.mpr hj
      obtain ⟨i, hi, h⟩ := mem_image.mp hm
      exact ⟨i, fun _ => ⟨mem_range.mp hi, h⟩⟩
    · exact ⟨0, fun h => False.elim (hj h)⟩
  choose t ht using inv
  let u (j : ℕ) (p : Fin 3) := if p = 0 then t j else j
  let r (j : ℕ) (p : Fin 3) := s (u j p) p - span n * j
  have hu (j : ℕ) (hj : j < n) (p : Fin 3) : u j p < n := by
    unfold u; split <;> [exact (ht j hj).1; exact hj]
  have hr (j : ℕ) (hj : j < n) (p : Fin 3) : s (u j p) p = span n * j + r j p ∧
      r j p < span n ∧ s (u j p) p % 3 = r j p % 3 := by
    have h := hb (u j p) (hu j hj p) p
    dsimp only at h
    have he : (if p = 0 then d (u j p) else u j p) = j := by
      by_cases hh : p = 0 <;> simp [hh, u, (ht j hj).2]
    rw [he, Nat.mul_succ] at h
    have e : s (u j p) p = span n * j + r j p := by unfold r; omega
    refine ⟨e, by omega, ?_⟩
    rw [e, span, mul_assoc, Nat.mul_add_mod]
  have within (j : ℕ) (hj : j < n) : Function.Injective (fun p => r j p % 3) := by
    intro p q he
    by_contra hne
    obtain ⟨ep, lp, mp⟩ := hr j hj p
    obtain ⟨eq, lq, mq⟩ := hr j hj q
    have := R.sep _ (hu j hj p) _ (hu j hj q) p q (by simp [hne])
      (mp.trans (he.trans mq.symm))
    omega
  have next (j : ℕ) (hj : j + 1 < n) (p q : Fin 3) (he : r j p % 3 = r (j + 1) q % 3) :
      r j p + (if p = 0 then 3 else 0) ≤ r (j + 1) q := by
    obtain ⟨ep, lp, mp⟩ := hr j (by omega) p
    obtain ⟨eq, lq, mq⟩ := hr (j + 1) hj q
    rw [Nat.mul_succ] at eq
    have ne : (u j p, p) ≠ (u (j+1) q, q) := by
      intro heq
      have := congrArg (fun z : ℕ × Fin 3 => s z.1 z.2) heq
      dsimp only at this; omega
    have := R.sep _ (hu j (by omega) p) _ (hu _ hj q) p q ne (mp.trans (he.trans mq.symm))
    omega
  have last (j : ℕ) (hj : j < n) (hf : j + 1 = n) (p : Fin 3) :
      r j p + (if p = 0 then 3 else 0) ≤ n + 2 := by
    have := R.finish _ (hu j hj p) p
    have hn : area n = span n * j + span n + n := by
      unfold area step; rw [add_mul, one_mul, ← Nat.mul_succ, show j.succ = n from hf]
    have := (hr j hj p).1
    omega
  obtain ⟨sum, inj⟩ := ordered_rows r within next last
  have total : reward n (s · 1) (s · 2) + (∑ j ∈ range n, (n-j) * r j 0) ≤
      ideal n + ∑ j ∈ range n, (n-j) * j := by
    unfold reward ideal
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    replace hj := mem_range.mp hj
    have h := sum j hj
    rw [Fin.sum_univ_three] at h
    have e1 := (hr j hj 1).1
    have e2 := (hr j hj 2).1
    change s j 1 = _ at e1
    change s j 2 = _ at e2
    dsimp only
    rw [← mul_add, ← mul_add, step, add_mul, one_mul]
    apply Nat.mul_le_mul_left; omega
  obtain ⟨hle, he⟩ := priority_order inj
  refine ⟨by omega, fun hk => ⟨d, hd, dh, fun i hi => ?_⟩⟩
  have eq := (hr (d i) (dh i hi) 0).1
  have et := hd (mem_range.mpr (ht (d i) (dh i hi)).1) (mem_range.mpr hi)
    (ht (d i) (dh i hi)).2
  simpa [u, et, he (by omega) (d i) (dh i hi), step, add_mul] using eq

-- A common weight, an endpoint premium, and a reward on frame starts.
private def baseTime (n : ℕ) := ∑ k ∈ range (area n), (k + 3)
private def scale (n K : ℕ) := span n * step n * K
private def bonus (n K : ℕ) := scale n K + 1
private def force (n K : ℕ) := bonus n K * (n * baseTime n + 1)
private def unitCost (n K : ℕ) :=
  force n K + bonus n K * n + (2 * span n - 1) * K + bonus n K * ideal n
private def fixedTime (n : ℕ) := span n + (span n - 3) + (span n - 3)
private def limit (n K : ℕ) :=
  unitCost n K * baseTime n + force n K * (n * fixedTime n) + scale n K - bonus n K * ideal n

private def inputPremium (n w : ℕ) := (2 * span n - 1) * w
private def debit (n K w i k : ℕ) :=
  (if k = 0 then force n K + inputPremium n w else 0) +
  (if k = 1 then force n K + bonus n K * (n - i) else 0) +
  (if k = 2 then force n K + bonus n K * (n - i) else 0)
private def credit (n K w k : ℕ) :=
  (if k = 0 then span n * w else 0) +
  (if k = span n then force n K + inputPremium n w else 0) +
  (if k = span n - 2 then force n K else 0) +
  (if k = span n - 1 then force n K else 0)
private def price (n K w i k : ℕ) := unitCost n K + credit n K w k - debit n K w i k

private def rowSlack (n : ℕ) (z : ℕ → ℕ) :=
  (z (span n) - (z 0 + span n)) + (z (span n - 2) - (z 1 + (span n - 3))) +
  (z (span n - 1) - (z 2 + (span n - 3)))

private def rowCharge (n K w : ℕ) (z : ℕ → ℕ) :=
  span n * w * (z 0 + 2 * step n) + force n K * rowSlack n z +
  inputPremium n w * (z (span n) - (z 0 + span n))

private theorem price_row (n K w i : ℕ) (hw : w ≤ K) (z : ℕ → ℕ)
    (h₀ : z 0 + span n ≤ z (span n)) (h₁ : z 1 + (span n - 3) ≤ z (span n - 2))
    (h₂ : z 2 + (span n - 3) ≤ z (span n - 1)) :
    (∑ k ∈ range (step n), price n K w i k * (z k + 3)) +
      bonus n K * ((n - i) * (z 1 + z 2 + 6)) =
      unitCost n K * (∑ k ∈ range (step n), (z k + 3)) +
      force n K * fixedTime n + rowCharge n K w z := by
  have hs : 8 < span n := by unfold span; omega
  have small (k : ℕ) : debit n K w i k ≤ unitCost n K := by
    have e : inputPremium n w ≤ (2 * span n - 1) * K := Nat.mul_le_mul_left _ hw
    have d := Nat.mul_le_mul_left (bonus n K) (Nat.sub_le n i)
    unfold debit unitCost
    split_ifs <;> omega
  have balance : (∑ k ∈ range (step n), price n K w i k * (z k + 3)) +
      (∑ k ∈ range (step n), debit n K w i k * (z k + 3)) =
      unitCost n K * (∑ k ∈ range (step n), (z k + 3)) +
      (∑ k ∈ range (step n), credit n K w k * (z k + 3)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← add_mul, ← add_mul, price, Nat.sub_add_cancel ((small k).trans (Nat.le_add_right _ _))]
  have deb : (∑ k ∈ range (step n), debit n K w i k * (z k + 3)) =
      (force n K + inputPremium n w) * (z 0 + 3) +
      (force n K + bonus n K * (n-i)) * (z 1 + 3) +
      (force n K + bonus n K * (n-i)) * (z 2 + 3) := by
    simp only [debit, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_range]
    simp [step, show 0 < span n + 1 by omega, show 1 < span n + 1 by omega,
      show 2 < span n + 1 by omega]
  have cre : (∑ k ∈ range (step n), credit n K w k * (z k + 3)) =
      span n * w * (z 0 + 3) + (force n K + inputPremium n w) * (z (span n) + 3) +
      force n K * (z (span n - 2) + 3) + force n K * (z (span n - 1) + 3) := by
    simp only [credit, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_range]
    simp [step, show span n - 2 < span n + 1 by omega,
      show span n - 1 < span n + 1 by omega]
  rw [deb, cre] at balance
  have e₀ := Nat.sub_add_cancel h₀
  have e₁ := Nat.sub_add_cancel h₁
  have e₂ := Nat.sub_add_cancel h₂
  have ep : inputPremium n w + w = 2 * span n * w := by
    unfold inputPremium; rw [← Nat.succ_mul, show (2 * span n - 1).succ = 2 * span n by omega]
  unfold rowCharge rowSlack fixedTime
  unfold step at balance ⊢
  linear_combination (norm := ring) balance - force n K * e₀ - force n K * e₁ -
    force n K * e₂ - inputPremium n w * e₀ + span n * ep

-- A table gives the start slot of each job, indexed by row and position within the row.
private abbrev Table := ℕ → ℕ → ℕ
private def total (n : ℕ) (z : Table) :=
  ∑ i ∈ range n, ∑ k ∈ range (step n), (z i k + 3)
private def cost (n K : ℕ) (w : ℕ → ℕ) (z : Table) :=
  ∑ i ∈ range n, ∑ k ∈ range (step n), price n K (w i) i k * (z i k + 3)
private def gain (n : ℕ) (z : Table) := reward n (z · 1) (z · 2)
private def ColumnSteps (n : ℕ) (z : Table) :=
  ∀ i < n, ∀ k, k + 3 < step n → z i k + 3 ≤ z i (k + 3)

private theorem column_bounds {n : ℕ} {z : Table} (hz : ColumnSteps n z)
    (i : ℕ) (hi : i < n) (a b : ℕ) (hab : a ≤ b) (hb : b < step n)
    (hm : a % 3 = b % 3) : z i a + (b-a) ≤ z i b := by
  obtain ⟨d, hd⟩ : ∃ d, b = a + 3*d := ⟨b/3 - a/3, by omega⟩
  subst b
  clear hab hm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, ← add_assoc] at hb ⊢
    have := hz i hi _ hb
    have := ih (by omega)
    omega

private theorem accounting {n K : ℕ} {w : ℕ → ℕ} {z : Table}
    (hw : ∀ i < n, w i ≤ K) (hz : ColumnSteps n z) :
    cost n K w z + bonus n K * gain n z = unitCost n K * total n z +
      force n K * (n * fixedTime n) + ∑ i ∈ range n, rowCharge n K (w i) (z i) := by
  have h (i : ℕ) (hi : i ∈ range n) := by
    have hs : span n = 3 * (n + 3) := rfl
    have cb := column_bounds hz i (mem_range.mp hi)
    have e₀ := cb 0 (span n) (by omega) (by unfold step; omega) (by omega)
    have e₁ := cb 1 (span n - 2) (by omega) (by unfold step; omega) (by omega)
    have e₂ := cb 2 (span n - 1) (by omega) (by unfold step; omega) (by omega)
    exact price_row n K (w i) i (hw i (mem_range.mp hi)) (z i) (by omega) (by omega) (by omega)
  have e := sum_congr (s₁ := range n) rfl h
  unfold cost total gain reward
  simpa only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul] using e

private theorem budget_forces {n K : ℕ} (hn : 0 < n) {w : ℕ → ℕ} {z : Table}
    (hw : ∀ i < n, w i ≤ K) (hz : ColumnSteps n z) (lower : baseTime n ≤ total n z)
    (hc : cost n K w z ≤ limit n K) :
    total n z = baseTime n ∧ (∀ i < n, rowSlack n (z i) = 0) ∧ ideal n ≤ gain n z ∧
    (gain n z ≤ ideal n → (∑ i ∈ range n, rowCharge n K (w i) (z i)) ≤ scale n K) := by
  have hb : 1 ≤ baseTime n := by
    have : 0 < area n := Nat.mul_pos (Nat.succ_pos _) hn
    unfold baseTime; rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]; omega
  have hmax : gain n z ≤ n * total n z := by
    unfold gain reward total
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have sm : 3 ≤ step n := by unfold step span; omega
    have e : step n = 3 + (step n - 3) := by omega
    rw [e, sum_range_add]
    apply Nat.mul_le_mul (Nat.sub_le _ _)
    simp only [sum_range_succ, sum_range_zero]; omega
  let Q := ∑ i ∈ range n, rowCharge n K (w i) (z i)
  have lim : bonus n K * ideal n ≤ unitCost n K * baseTime n :=
    (show bonus n K * ideal n ≤ unitCost n K from Nat.le_add_left _ _).trans
      (Nat.le_mul_of_pos_right _ hb)
  unfold limit at hc
  have eq := accounting hw hz
  have a : unitCost n K * total n z + Q + bonus n K * ideal n ≤
      unitCost n K * baseTime n + scale n K + bonus n K * gain n z := by
    unfold Q; omega
  have m := Nat.mul_le_mul_left (bonus n K) hmax
  rw [← mul_assoc] at m
  have small : total n z = baseTime n := by
    by_contra hne
    have hm := Nat.mul_le_mul_left (force n K + (2 * span n - 1) * K + bonus n K * ideal n)
      (show baseTime n + 1 ≤ total n z by omega)
    have he : force n K = bonus n K * n * baseTime n + (scale n K + 1) := by
      unfold force bonus; ring
    unfold unitCost at a
    rw [mul_add _ (baseTime n) 1] at hm
    simp only [add_mul, mul_one] at hm a
    omega
  rw [small] at a m
  have hf : force n K = bonus n K * n * baseTime n + (scale n K + 1) := by
    unfold force bonus; ring
  have hQ : Q < force n K := by omega
  refine ⟨small, ?_, ?_, fun he => ?_⟩
  · intro i hi
    have l : rowCharge n K (w i) (z i) ≤ Q := single_le_sum
      (f := fun j => rowCharge n K (w j) (z j)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    by_contra hne
    have := Nat.le_mul_of_pos_right (force n K) (Nat.pos_of_ne_zero hne)
    unfold rowCharge at l; omega
  · by_contra hne
    have p := Nat.mul_le_mul_left (bonus n K) (show gain n z + 1 ≤ ideal n by omega)
    rw [Nat.mul_succ] at p
    have : bonus n K = scale n K + 1 := rfl
    omega
  · have := Nat.mul_le_mul_left (bonus n K) he
    change Q ≤ _; omega

private def CellInj (n : ℕ) (z : Table) := ∀ i < n, ∀ k < step n, ∀ j < n, ∀ l < step n,
  z i k = z j l → i = j ∧ k = l

private def FrameLinks (n : ℕ) (z : Table) := ∀ i, i + 1 < n → ∀ p : Fin 3, p ≠ 0 →
  z i (p.val + (span n - 3)) + 3 ≤ z (i+1) p.val

private theorem get_rods {n : ℕ} {z : Table} (hi : CellInj n z) (hz : ColumnSteps n z)
    (hf : FrameLinks n z) (hs : ∀ i < n, rowSlack n (z i) = 0)
    (ht : ∀ i < n, ∀ k < step n, z i k < area n) : Rods n (fun i p => z i p.val) := by
  let len (p : Fin 3) := span n - 3 + (if p = 0 then 3 else 0)
  have size : span n = 3 * (n + 3) := rfl
  have endpt (p : Fin 3) : p.val + len p < step n ∧ (p.val + len p) % 3 = p.val % 3 ∧
      len p + 3 = span n + (if p = 0 then 3 else 0) := by
    unfold len step; split <;> omega
  have rigid (i : ℕ) (hi' : i < n) (p : Fin 3) (k : ℕ) (h : k ≤ len p) (hm : k % 3 = 0) :
      z i (p.val + k) = z i p.val + k := by
    have e := endpt p
    have hb := column_bounds hz i hi' p.val (p.val+k) (by omega) (by omega) (by omega)
    have hu := column_bounds hz i hi' (p.val+k) (p.val+len p) (by omega) e.1 (by omega)
    have he : z i (p.val + len p) ≤ z i p.val + len p := by
      have hh := hs i hi'
      unfold rowSlack at hh
      fin_cases p <;> simp [len] <;>
        simp only [show span n - 3 + 3 = span n by omega,
          show 1 + (span n - 3) = span n - 2 by omega,
          show 2 + (span n - 3) = span n - 1 by omega] <;> omega
    omega
  constructor
  · intro i h p
    have e := endpt p
    have hh := ht i h _ e.1
    have := rigid i h p (len p) le_rfl (by omega)
    omega
  · intro i h p hp
    have hlen : len p = span n - 3 := by simp [len, hp]
    have hr := rigid i (by omega) p (span n - 3) (by omega) (by omega)
    have := hf i h p hp
    omega
  · have dis (i j : ℕ) (ha : i < n) (hb : j < n) (p q : Fin 3) (hne : (i,p) ≠ (j,q))
        (hmod : z i p.val % 3 = z j q.val % 3) (hle : z i p.val ≤ z j q.val) :
        z i p.val + span n + (if p = 0 then 3 else 0) ≤ z j q.val := by
      have e := endpt p
      by_contra hn
      let k := z j q.val - z i p.val
      have hk : k ≤ len p := by dsimp [k]; omega
      have hm : k % 3 = 0 := by dsimp [k]; omega
      have he : z i (p.val + k) = z j q.val := by rw [rigid i ha p k hk hm]; dsimp [k]; omega
      obtain ⟨hij, hpq⟩ := hi _ ha _ (by omega) _ hb _ (by unfold step; omega) he
      exact hne (Prod.ext hij (Fin.ext (by dsimp only; omega)))
    intro i ha j hb p q hne hmod
    rcases le_total (z i p.val) (z j q.val) with h|h
    · exact Or.inl (dis i j ha hb p q hne hmod h)
    · exact Or.inr (dis j i hb ha q p (Ne.symm hne) hmod.symm h)

private abbrev Edges := List (ℕ × ℕ)
private def Slots (n K : ℕ) (w : ℕ → ℕ) (es : Edges) :=
  ∃ d : ℕ → ℕ, Set.InjOn d ↑(range n) ∧ (∀ i < n, d i < n) ∧
    (∀ e ∈ es, d e.1 + 2 ≤ d e.2) ∧ (∑ i ∈ range n, w i * (d i + 2)) ≤ K

private def Grid (n K : ℕ) (w : ℕ → ℕ) (es : Edges) :=
  ∃ z : Table, CellInj n z ∧ ColumnSteps n z ∧ FrameLinks n z ∧
    (∀ e ∈ es, z e.1 (span n) + 3 ≤ z e.2 0) ∧ cost n K w z ≤ limit n K

private def addr (n i k : ℕ) := step n * i + k
private def flat (n : ℕ) (z : Table) (x : ℕ) := z (x / step n) (x % step n)

private theorem cell {n i k : ℕ} (hi : i < n) (hk : k < step n) :
    addr n i k < area n ∧ addr n i k / step n = i ∧ addr n i k % step n = k := by
  have hp : 0 < step n := Nat.succ_pos _
  unfold addr area
  refine ⟨?_, ?_, ?_⟩
  · exact (show step n * i + k < step n * (i+1) by rw [Nat.mul_succ]; omega).trans_le
      (Nat.mul_le_mul_left _ hi)
  · rw [add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hk, zero_add]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

private theorem splitSum (n : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ range (area n), f x) = ∑ i ∈ range n, ∑ k ∈ range (step n), f (addr n i k) := by
  unfold area addr
  generalize step n = L
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ (fun i => ∑ k ∈ range L, f (L*i+k))]

private theorem count_cells {n : ℕ} {z : Table} (hi : CellInj n z) :
    baseTime n ≤ total n z ∧ (total n z ≤ baseTime n → ∀ i < n, ∀ k < step n, z i k < area n) := by
  have hp : 0 < step n := Nat.succ_pos _
  have bound (x : ℕ) (hx : x ∈ range (area n)) : x / step n < n := by
    rw [Nat.div_lt_iff_lt_mul hp, mul_comm]; exact mem_range.mp hx
  have hinj : Set.InjOn (flat n z) ↑(range (area n)) := by
    intro x hx y hy he
    obtain ⟨e, e'⟩ := hi _ (bound x hx) _ (Nat.mod_lt x hp) _ (bound y hy) _ (Nat.mod_lt y hp) he
    calc x = step n * (x / step n) + x % step n := (Nat.div_add_mod _ _).symm
         _ = y := by rw [e, e', Nat.div_add_mod]
  have sb : total n z = ∑ x ∈ range (area n), (flat n z x + 3) := by
    rw [splitSum]
    refine sum_congr rfl fun i hi' => sum_congr rfl fun k hk => ?_
    obtain ⟨-, e, e'⟩ := cell (mem_range.mp hi') (mem_range.mp hk)
    rw [flat, e, e']
  obtain ⟨l, e⟩ := packing_bound hinj
  rw [sb, baseTime, sum_add_distrib, sum_add_distrib]
  refine ⟨by omega, fun h i hi' k hk => ?_⟩
  obtain ⟨lt, div, md⟩ := cell hi' hk
  have hm := mem_image_of_mem (flat n z) (mem_range.mpr lt)
  rw [e (by omega), mem_range, flat, div, md] at hm
  exact hm

private theorem read_grid {n K : ℕ} {w : ℕ → ℕ} {es : Edges} (hn : 0 < n)
    (hw : ∀ i < n, w i ≤ K) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Grid n K w es → Slots n K w es := by
  rintro ⟨z, hi, hz, hf, he, hc⟩
  obtain ⟨low, bound⟩ := count_cells hi
  obtain ⟨eq, rigid, max, bill⟩ := budget_forces hn hw hz low hc
  obtain ⟨le, opt⟩ := clock (get_rods hi hz hf rigid (bound eq.le))
  obtain ⟨d, hd, small, t⟩ := opt max
  change ∀ i < n, z i 0 = step n * d i at t
  have hspan : 8 < span n := by unfold span; omega
  refine ⟨d, hd, small, ?_, ?_⟩
  · intro e hm
    obtain ⟨ha, hbb⟩ := hb e hm
    have hy := he e hm
    have hx := column_bounds hz e.1 ha 0 (span n) (Nat.zero_le _) (Nat.lt_succ_self _)
      (by simp [span])
    rw [t _ ha] at hx
    rw [t _ hbb] at hy
    by_contra hne
    have h := Nat.mul_le_mul_left (step n) (show d e.2 ≤ d e.1 + 1 by omega)
    rw [Nat.mul_succ] at h
    have : step n = span n + 1 := rfl
    omega
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < span n * step n from
      Nat.mul_pos (by omega) (Nat.succ_pos _))
    rw [mul_sum]
    refine le_trans (sum_le_sum fun i hm => ?_) (bill le)
    unfold rowCharge
    rw [t i (mem_range.mp hm)]
    have ea : span n * step n * (w i * (d i + 2)) =
        span n * w i * (step n * d i + 2 * step n) := by ring
    rw [ea]; omega

private theorem write_grid {n K : ℕ} {w : ℕ → ℕ} {es : Edges} (hw : ∀ i < n, w i ≤ K) :
    Slots n K w es → Grid n K w es := by
  rintro ⟨d, hd, small, arcs, budget⟩
  let z (i k : ℕ) := addr n (if k % 3 = 0 then d i else i) k
  have hs : span n = 3 * (n + 3) := rfl
  have hp : 0 < step n := Nat.succ_pos _
  have hi : CellInj n z := by
    intro i hi k hk j hj l hl e
    have left : (if k % 3 = 0 then d i else i) < n := by split <;> [exact small i hi; exact hi]
    have right : (if l % 3 = 0 then d j else j) < n := by split <;> [exact small j hj; exact hj]
    obtain ⟨-, a, b⟩ := cell left hk
    obtain ⟨-, c, d'⟩ := cell right hl
    unfold z at e
    rw [e, c] at a
    rw [e, d'] at b
    subst l
    refine ⟨?_, rfl⟩
    split at a
    · exact hd (mem_range.mpr hi) (mem_range.mpr hj) a.symm
    · exact a.symm
  have hz : ColumnSteps n z := by
    intro i _ k _
    simp [z, addr, Nat.add_assoc]
  refine ⟨z, hi, hz, ?_, ?_, ?_⟩
  · intro i _ p hne
    have h₁ : p.val % 3 ≠ 0 := by omega
    have h₂ : (p.val + (span n - 3)) % 3 ≠ 0 := by omega
    simp only [z, addr, ite_eq_right h₁, ite_eq_right h₂, Nat.mul_succ]
    have : step n = span n + 1 := rfl
    omega
  · intro e he
    have := Nat.mul_le_mul_left (step n) (arcs e he)
    rw [mul_add, mul_two] at this
    have h : step n = span n + 1 := rfl
    simp only [z, addr, show span n % 3 = 0 by omega, Nat.zero_mod, ite_true]
    omega
  have hd' : (range n).image d = range n := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i hm => mem_range.mpr (small i (mem_range.mp hm)))
    (card_image_iff.mpr hd).ge
  have ht : total n z = baseTime n := by
    unfold total baseTime
    rw [splitSum, sum_comm, sum_comm (s := range n)]
    refine sum_congr rfl fun k _ => ?_
    by_cases he : k % 3 = 0
    · simpa only [hd', z, he, ite_true] using
        (sum_image (f := fun i => addr n i k + 3) hd).symm
    · simp [z, he]
  have hg : gain n z = ideal n := by
    unfold gain reward ideal
    refine sum_congr rfl fun i _ => ?_
    apply congrArg ((n - i) * ·)
    change step n * i + 1 + (step n * i + 2) + 6 = _
    ring
  have hc : (∑ i ∈ range n, rowCharge n K (w i) (z i)) ≤ scale n K := by
    refine le_trans ?_ (Nat.mul_le_mul_left (span n * step n) budget)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have h₀ : z i (span n) = z i 0 + span n := by simp [z, addr, hs]
    have h₁ : z i (span n - 2) = z i 1 + (span n - 3) := by
      simp only [z, addr, ite_eq_right (show (span n-2) % 3 ≠ 0 by omega),
        ite_eq_right (show 1 % 3 ≠ 0 by decide)]
      omega
    have h₂ : z i (span n - 1) = z i 2 + (span n - 3) := by
      simp only [z, addr, ite_eq_right (show (span n-1) % 3 ≠ 0 by omega),
        ite_eq_right (show 2 % 3 ≠ 0 by decide)]
      omega
    simp only [rowCharge, rowSlack, h₀, h₁, h₂, Nat.sub_self, mul_zero, add_zero]
    change span n * w i * (step n * d i + 2 * step n) ≤ _
    exact le_of_eq (by ring)
  have h := accounting hw hz
  rw [ht, hg] at h
  unfold limit
  omega

-- Padding the two-machine input.
private abbrev Data := F3UnitChainsWeightedCompletionInstance
private def rows (x : Data) := 2 * x.1.length + 1
private def wt (x : Data) (i : ℕ) := x.1.getD i 0

private def Degree (es : Edges) :=
  (∀ a ∈ es, ∀ b ∈ es, a.1 = b.1 → a = b) ∧ (∀ a ∈ es, ∀ b ∈ es, a.2 = b.2 → a = b)
private def Good (x : Data) :=
  (∀ e ∈ x.2.1, e.1 < x.1.length ∧ e.2 < x.1.length) ∧ (∀ a ∈ x.1, a ≤ x.2.2)

private theorem extend_times {m n : ℕ} (h : m ≤ n) (v : Fin m → ℕ)
    (hi : Function.Injective v) (hb : ∀ i, v i < n) :
    ∃ d : ℕ → ℕ, Set.InjOn d ↑(range n) ∧ (∀ i < n, d i < n) ∧ ∀ i : Fin m, d i = v i := by
  let f (i : ℕ) := if h : i < m then v ⟨i,h⟩ else 0
  suffices ∀ k, m ≤ k → k ≤ n → ∃ d : ℕ → ℕ, Set.InjOn d ↑(range k) ∧
      (∀ i < k, d i < n) ∧ ∀ i : Fin m, d i = v i from this n h le_rfl
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    refine ⟨f, ?_, fun i hi' => by simp [f, hi', hb], fun i => by simp [f]⟩
    intro i ha j hb' he
    have ha := mem_range.mp ha
    have hb' := mem_range.mp hb'
    simp only [f, dite_eq_left ha, dite_eq_left hb'] at he
    exact congrArg Fin.val (hi he)
  | succ k hk ih =>
    intro hkn
    obtain ⟨d, hd, hb', he⟩ := ih (by omega)
    obtain ⟨a, ha, hn⟩ : ∃ a ∈ range n, a ∉ (range k).image d := by
      by_contra! hbad
      have := card_le_card (show range n ⊆ (range k).image d from hbad)
      rw [card_image_iff.mpr hd, card_range, card_range] at this
      omega
    have ne (i : ℕ) (hi' : i < k) : d i ≠ a := by
      intro e; exact hn (mem_image.mpr ⟨i, mem_range.mpr hi', e⟩)
    refine ⟨fun i => if i = k then a else d i, ?_, ?_, ?_⟩
    · intro i hi' j hj eq
      replace hi' := mem_range.mp hi'
      replace hj := mem_range.mp hj
      dsimp only at eq
      split_ifs at eq with hi₀ hj₀ hj₀
      · omega
      · exact False.elim (ne j (by omega) eq.symm)
      · exact False.elim (ne i (by omega) eq)
      · exact hd (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq
    · intro i hi'; dsimp only; split <;> [exact mem_range.mp ha; exact hb' i (by omega)]
    · intro i; dsimp only; rw [ite_eq_right (show i.val ≠ k by omega), he]

private theorem padded_sum (x : Data) (d : ℕ → ℕ) :
    (∑ i ∈ range (rows x), wt x i * (d i + 2)) =
      ∑ i : Fin x.1.length, x.1.get i * (d i + 2) := by
  rw [show rows x = x.1.length + (x.1.length + 1) by unfold rows; omega, sum_range_add]
  have h : (∑ i ∈ range (x.1.length + 1), wt x (x.1.length + i) * (d (x.1.length + i) + 2)) = 0 :=
    sum_eq_zero fun i _ => by rw [wt, List.getD_eq_default _ _ (by omega), zero_mul]
  rw [h, add_zero, ← Fin.sum_univ_eq_sum_range (fun i => wt x i * (d i + 2))]
  exact sum_congr rfl fun i _ => by rw [wt, List.getD_eq_getElem _ _ i.isLt]; rfl

open UnitFlowShopChainsWeightedCompletion (UnitFlowShopChainsWeightedCompletionFeasible weight)
open TwoProcessorUnitFlowShopChainsTardiness (Arc)

private theorem source (x : Data) :
    TwoProcessorUnitFlowShopChainsTardiness.WellFormed x ∧
      UnitFlowShopChainsWeightedCompletionFeasible x ↔
    Good x ∧ Degree x.2.1 ∧ Slots (rows x) x.2.2 (wt x) x.2.1 := by
  constructor
  · rintro ⟨⟨bounds, tails, heads, -⟩, σ, ⟨hm, hf⟩, ha, hc⟩
    let U := (univ.image (σ 0)) ∪ (univ.image (σ 1))
    let v (t : ℕ) := (U.filter (· < t)).card
    have small (t : ℕ) : v t < rows x := by
      have hU : U.card ≤ x.1.length + x.1.length := (card_union_le _ _).trans
        (Nat.add_le_add
          (card_image_le.trans (by simp [TwoProcessorUnitFlowShopChainsTardiness.Job]))
          (card_image_le.trans (by simp [TwoProcessorUnitFlowShopChainsTardiness.Job])))
      have := card_filter_le U (· < t)
      unfold v rows; omega
    have lt (a b : ℕ) (ha' : a ∈ U) (hab : a < b) : v a < v b := by
      apply card_lt_card
      refine ⟨fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2.trans hab⟩, ?_⟩
      intro hbad
      exact lt_irrefl a (mem_filter.mp (hbad (mem_filter.mpr ⟨ha', hab⟩))).2
    have left (i : Fin x.1.length) : σ 0 i ∈ U := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    have right (i : Fin x.1.length) : σ 1 i ∈ U :=
      mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    have vinj : Function.Injective (fun i => v (σ 0 i)) := by
      intro i j he
      rcases lt_trichotomy (σ 0 i) (σ 0 j) with h|h|h
      · exact False.elim ((lt _ _ (left i) h).ne he)
      · exact (hm 0).1 h
      · exact False.elim ((lt _ _ (left j) h).ne he.symm)
    obtain ⟨d, hd, hdn, he⟩ := extend_times (show x.1.length ≤ rows x by unfold rows; omega)
      (fun i => v (σ 0 i)) vinj (fun i => small _)
    refine ⟨⟨bounds, ?_⟩, ⟨tails, heads⟩, d, hd, hdn, ?_, ?_⟩
    · intro a ham
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ham
      have c := single_le_sum (s := univ) (f := fun j => weight x j * (σ 1 j + 1))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (c.trans hc)
    · rintro ⟨a,b⟩ h
      obtain ⟨ha', hb'⟩ := bounds _ h
      let i : Fin x.1.length := ⟨a, ha'⟩
      let j : Fin x.1.length := ⟨b, hb'⟩
      change d i + 2 ≤ d j
      rw [he i, he j]
      have h₀ := lt _ _ (left i) (show σ 0 i < σ 1 i from hf i)
      have h₁ := lt _ _ (right i) (show σ 1 i < σ 0 j from ha i j h)
      omega
    · rw [padded_sum]
      refine (sum_le_sum fun i _ => ?_).trans hc
      rw [he i]
      apply Nat.mul_le_mul_left
      have hle : v (σ 0 i) ≤ σ 0 i := (card_le_card (show U.filter (· < σ 0 i) ⊆
        range (σ 0 i) from fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le
      have := hf i; omega
  · rintro ⟨⟨bounds, -⟩, ⟨tails, heads⟩, d, hd, -, ha, hc⟩
    have lt (i j : Fin x.1.length) (h : Arc x i j) : d i < d j := by
      have h' : d i + 2 ≤ d j := ha _ h
      omega
    have acyc (i j : Fin x.1.length) (h : Relation.TransGen (Arc x) i j) : d i < d j := by
      induction h with
      | single h => exact lt _ _ h
      | tail _ h ih => exact ih.trans (lt _ _ h)
    refine ⟨⟨bounds, tails, heads, fun i h => lt_irrefl _ (acyc i i h)⟩,
      fun m i => d i + m.val, ⟨fun m => ⟨?_, ?_⟩, fun i => by simp⟩, ?_, ?_⟩
    · intro a b he
      exact Fin.ext (hd (mem_range.mpr (show a.val < rows x by unfold rows; omega))
        (mem_range.mpr (show b.val < rows x by unfold rows; omega)) (Nat.add_right_cancel he))
    · intro a b h; exact h
    · intro a b h; exact ha (a.val,b.val) h
    · rw [padded_sum] at hc
      simpa [weight] using hc

-- Arcs in row-major order. The input may repeat arcs; the output lists each pair once.
private def edgeAt (n : ℕ) (es : Edges) (i k j l : ℕ) : Prop :=
  (j = i ∧ l = k + 3) ∨ (j = i + 1 ∧ 0 < l ∧ l < 3 ∧ k = l + (span n - 3)) ∨
    ((i,j) ∈ es ∧ k = span n ∧ l = 0)

private def testEdge (n : ℕ) (es : Edges) (e : ℕ × ℕ) : Bool :=
  let i := e.1 / step n
  let k := e.1 % step n
  let j := e.2 / step n
  let l := e.2 % step n
  ((j == i) && (l == k + 3)) ||
    ((j == i + 1) && decide (0 < l) && decide (l < 3) && (k == l + (span n - 3))) ||
    (es.any (fun a => a.1 == i && a.2 == j) && (k == span n) && (l == 0))

private def pairs (m : ℕ) :=
  (List.range m).flatMap fun a => (List.range m).map fun b => (a,b)
private def edges (n : ℕ) (es : Edges) := (pairs (area n)).filter (testEdge n es)
private def jobs (n K : ℕ) (w : ℕ → ℕ) :=
  (List.range (area n)).map (flat n (fun i k => price n K (w i) i k))

private theorem edges_nodup (n : ℕ) (es : Edges) : (edges n es).Nodup := by
  apply List.Nodup.filter
  unfold pairs
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => List.Nodup.map (fun _ _ h => congrArg Prod.snd h) List.nodup_range, ?_⟩
  apply List.nodup_range.imp
  intro a b h
  change a ≠ b at h
  intro e he he'
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
  obtain ⟨y, -, heq⟩ := List.mem_map.mp he'
  exact h (congrArg Prod.fst heq.symm)

private theorem edge_iff {n : ℕ} {es : Edges} {a b : ℕ} :
    (a,b) ∈ edges n es ↔ a < area n ∧ b < area n ∧
      edgeAt n es (a / step n) (a % step n) (b / step n) (b % step n) := by
  have any (i j : ℕ) : es.any (fun e => e.1 == i && e.2 == j) = true ↔ (i,j) ∈ es := by
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨x,y⟩, hm, rfl, rfl⟩; exact hm
    · exact fun h => ⟨(i,j),h,rfl,rfl⟩
  simp only [edges, pairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    Prod.mk.injEq, testEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    any, edgeAt]
  simp [and_assoc, or_assoc]

private theorem cell_edge {n i k j l : ℕ} {es : Edges} (hi : i < n) (hk : k < step n)
    (hj : j < n) (hl : l < step n) :
    (addr n i k, addr n j l) ∈ edges n es ↔ edgeAt n es i k j l := by
  obtain ⟨h, h₁, h₂⟩ := cell hi hk
  obtain ⟨h', h₁', h₂'⟩ := cell hj hl
  simp only [edge_iff, h, h', h₁, h₂, h₁', h₂', true_and]

private theorem degree_equiv {n : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Degree (edges n es) ↔ Degree es := by
  have hs : span n = 3 * (n + 3) := rfl
  have hp : 0 < step n := Nat.succ_pos _
  constructor
  · intro hd
    let lift (e : ℕ × ℕ) := (addr n e.1 (span n), addr n e.2 0)
    have mem (e : ℕ × ℕ) (he : e ∈ es) : lift e ∈ edges n es :=
      (cell_edge (hb e he).1 (Nat.lt_succ_self _) (hb e he).2 hp).mpr (Or.inr (Or.inr ⟨he,rfl,rfl⟩))
    have unlift (e : ℕ × ℕ) (he : e ∈ es) :
        ((lift e).1 / step n, (lift e).2 / step n) = e :=
      Prod.ext (cell (hb e he).1 (Nat.lt_succ_self _)).2.1 (cell (hb e he).2 hp).2.1
    constructor <;> intro a ha b hb' h <;> rw [← unlift a ha, ← unlift b hb']
    · rw [hd.1 _ (mem a ha) _ (mem b hb') (by simp [lift,h])]
    · rw [hd.2 _ (mem a ha) _ (mem b hb') (by simp [lift,h])]
  · intro hd
    have recov (a b : ℕ) (h : a / step n = b / step n) (h' : a % step n = b % step n) : a = b :=
      by simpa only [h, h', Nat.div_add_mod] using (Nat.div_add_mod a (step n)).symm
    constructor
    · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc (h : a = c)
      subst c
      obtain ⟨-, -, h₁⟩ := edge_iff.mp ha
      obtain ⟨-, -, h₂⟩ := edge_iff.mp hc
      have h₃ := Nat.mod_lt a hp
      have h₄ := Nat.mod_lt b hp
      have h₅ := Nat.mod_lt d hp
      have h₆ : step n = span n + 1 := rfl
      refine Prod.ext rfl (recov b d ?_ ?_)
      · rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂ <;> try omega
        exact congrArg Prod.snd (hd.1 _ h₁.1 _ h₂.1 rfl)
      · unfold edgeAt at h₁ h₂; omega
    · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc (h : b = d)
      subst d
      obtain ⟨-, -, h₁⟩ := edge_iff.mp ha
      obtain ⟨-, -, h₂⟩ := edge_iff.mp hc
      refine Prod.ext (recov a c ?_ ?_) rfl
      · rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂ <;> try omega
        exact congrArg Prod.fst (hd.2 _ h₁.1 _ h₂.1 rfl)
      · unfold edgeAt at h₁ h₂; omega

private def make (n K : ℕ) (w : ℕ → ℕ) (es : Edges) : Data :=
  (jobs n K w, edges n es, limit n K)

private def Plan (n K : ℕ) (w : ℕ → ℕ) (es : Edges) :=
  ∃ s : ℕ → ℕ, Set.InjOn s ↑(range (area n)) ∧
    (∀ e ∈ edges n es, s e.1 + 3 ≤ s e.2) ∧
    (∑ a ∈ range (area n), flat n (fun i k => price n K (w i) i k) a * (s a + 3)) ≤ limit n K

private theorem flat_plan {n K : ℕ} {w : ℕ → ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (make n K w es) ∧ F3UnitChainsWeightedCompletionFeasible (make n K w es) ↔
    Degree es ∧ Plan n K w es := by
  let x := make n K w es
  let f := flat n (fun i k => price n K (w i) i k)
  have len : x.1.length = area n := by simp [x, make, jobs]
  have bounds (e : ℕ × ℕ) (he : e ∈ edges n es) : e.1 < x.1.length ∧ e.2 < x.1.length := by
    rw [len]; exact ⟨(edge_iff.mp he).1, (edge_iff.mp he).2.1⟩
  have sums (s : ℕ → ℕ) : (∑ i : Fin x.1.length, x.1.get i * (s i + 3)) =
      ∑ a ∈ range (area n), f a * (s a + 3) := by
    rw [← len, ← Fin.sum_univ_eq_sum_range (fun a => f a * (s a + 3))]
    apply sum_congr rfl
    intro i _
    change x.1[i.val] * _ = f i * _
    simp [x, make, jobs, f]
  rw [feasible_iff_slots, ← degree_equiv hb]
  constructor
  · rintro ⟨⟨-, -, ht, hh, -⟩, t, hinj, lag, hk⟩
    let s (a : ℕ) := if h : a < x.1.length then t ⟨a,h⟩ else 0
    have st (i : Fin x.1.length) : s i = t i := by simp [s]
    refine ⟨⟨ht,hh⟩, s, ?_, ?_, ?_⟩
    · rw [← len]
      intro a ha b hb' he
      simp only [s, dite_eq_left (mem_range.mp ha), dite_eq_left (mem_range.mp hb')] at he
      exact congrArg Fin.val (hinj he)
    · intro e he
      obtain ⟨ha, hb'⟩ := bounds e he
      simp only [s, dite_eq_left ha, dite_eq_left hb']
      exact lag ⟨e.1,ha⟩ ⟨e.2,hb'⟩ he
    · change (∑ a ∈ range (area n), f a * (s a + 3)) ≤ _
      rw [← sums]
      simpa only [st] using (show (∑ i : Fin x.1.length, x.1.get i * (t i + 3)) ≤ limit n K from hk)
  · rintro ⟨⟨ht, hh⟩, s, hi, lag, hk⟩
    have path (a b : ℕ) (h : Relation.TransGen (fun i j => (i,j) ∈ edges n es) a b) :
        s a < s b := by
      induction h with
      | @single j h => have h' : s a + 3 ≤ s j := lag (a,j) h; omega
      | @tail i j _ h ih => have h' : s i + 3 ≤ s j := lag (i,j) h; omega
    refine ⟨⟨edges_nodup _ _, bounds, ht, hh, fun i h => lt_irrefl _ (path i i h)⟩,
      fun i => s i, ?_, fun a b h => lag (a.val, b.val) h, ?_⟩
    · rw [← len] at hi
      exact fun a b h => Fin.ext (hi (mem_range.mpr a.isLt) (mem_range.mpr b.isLt) h)
    · exact (sums s).le.trans hk

private theorem grid_plan {n K : ℕ} {w : ℕ → ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Plan n K w es ↔ Grid n K w es := by
  have hs : span n = 3 * (n + 3) := rfl
  have hc : step n = span n + 1 := rfl
  have bound (a : ℕ) (ha : a < area n) : a / step n < n ∧ a % step n < step n := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < step n), mul_comm]; exact ⟨ha,Nat.mod_lt a (by omega)⟩
  have sums (s : ℕ → ℕ) (z : Table) (he : ∀ i < n, ∀ k < step n, s (addr n i k) = z i k) :
      (∑ a ∈ range (area n), flat n (fun i k => price n K (w i) i k) a * (s a + 3)) =
        cost n K w z := by
    rw [splitSum]
    refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
    obtain ⟨-, h₁, h₂⟩ := cell (mem_range.mp hi) (mem_range.mp hk)
    rw [flat, h₁, h₂, he _ (mem_range.mp hi) _ (mem_range.mp hk)]
  constructor
  · rintro ⟨s, hi, lag, hk⟩
    refine ⟨fun i k => s (addr n i k), ?_, ?_, ?_, ?_,
      (sums s _ (fun _ _ _ _ => rfl)).ge.trans hk⟩
    · intro i hi' k hk' j hj l hl he
      obtain ⟨a, b, c⟩ := cell hi' hk'
      obtain ⟨x, y, z⟩ := cell hj hl
      have eq := hi (mem_range.mpr a) (mem_range.mpr x) he
      rw [eq, y] at b; rw [eq, z] at c
      exact ⟨b.symm, c.symm⟩
    · intro i hi' k h
      exact lag (_,_) ((cell_edge hi' (by omega : k < step n) hi' h).mpr (Or.inl ⟨rfl,rfl⟩))
    · intro i h p hp
      exact lag (_,_) ((cell_edge (by omega : i < n) (by omega : p.val + (span n-3) < step n)
        h (by omega : p.val < step n)).mpr (Or.inr (Or.inl ⟨rfl,by omega,p.isLt,rfl⟩)))
    · intro e he
      exact lag (_,_) ((cell_edge (hb e he).1 (by omega : span n < step n) (hb e he).2
        (by omega : 0 < step n)).mpr (Or.inr (Or.inr ⟨he,rfl,rfl⟩)))
  · rintro ⟨z, hi, hz, hf, ha, hk⟩
    have fe (i : ℕ) (hi' : i < n) (k : ℕ) (hk' : k < step n) : flat n z (addr n i k) = z i k := by
      rw [flat, (cell hi' hk').2.1, (cell hi' hk').2.2]
    refine ⟨flat n z, ?_, ?_, (sums _ _ fe).le.trans hk⟩
    · intro a ha' b hb' he
      obtain ⟨i,k⟩ := bound a (mem_range.mp ha')
      obtain ⟨j,l⟩ := bound b (mem_range.mp hb')
      obtain ⟨e,d⟩ := hi _ i _ k _ j _ l he
      exact (Nat.div_add_mod a (step n)).symm.trans (by rw [e,d,Nat.div_add_mod])
    · rintro ⟨a,b⟩ hab
      obtain ⟨h₁,h₂,hed⟩ := edge_iff.mp hab
      obtain ⟨hi',hk'⟩ := bound a h₁
      obtain ⟨hj,hl⟩ := bound b h₂
      simp only [flat]
      rcases hed with ⟨e,d⟩|⟨e,lo,up,d⟩|⟨h,e,d⟩
      · rw [e,d]; rw [d] at hl; exact hz _ hi' _ hl
      · rw [e,d]; rw [e] at hj
        exact hf _ hj ⟨b % step n,up⟩ (fun h => lo.ne' (congrArg Fin.val h))
      · rw [e,d]; exact ha (_,_) h

private def reject : Data := ([], [(0,0)], 0)
private def ok (x : Data) :=
  !(x.2.1.any fun e => !(decide (e.1 < x.1.length) && decide (e.2 < x.1.length))) &&
  !(x.1.any fun a => decide (x.2.2 < a))
private def translate (x : Data) :=
  if ok x then make (rows x) x.2.2 (wt x) x.2.1 else reject

private theorem reject_false : ¬ WellFormed reject := by
  intro h
  have h' : 0 < 0 := (h.2.1 (0,0) (by simp [reject])).1
  exact lt_irrefl _ h'

private theorem translate_correct (x : Data) :
    TwoProcessorUnitFlowShopChainsTardiness.WellFormed x ∧
      UnitFlowShopChainsWeightedCompletionFeasible x ↔
    WellFormed (translate x) ∧ F3UnitChainsWeightedCompletionFeasible (translate x) := by
  have hok : ok x = true ↔ Good x := by
    simp [ok, Good, List.any_eq_false]
  rw [source, translate]
  split
  · rename_i h
    obtain ⟨bounds, weights⟩ := hok.mp h
    have hb (e : ℕ × ℕ) (he : e ∈ x.2.1) : e.1 < rows x ∧ e.2 < rows x := by
      have := bounds e he; unfold rows; omega
    have hw (i : ℕ) (_ : i < rows x) : wt x i ≤ x.2.2 := by
      unfold wt
      by_cases hi : i < x.1.length
      · rw [List.getD_eq_getElem _ _ hi]; exact weights _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    rw [flat_plan hb, grid_plan hb, and_iff_right (hok.mp h)]
    exact and_congr_right fun _ => ⟨write_grid hw, read_grid (Nat.succ_pos _) hw hb⟩
  · rename_i h
    simp [mt hok.mpr h, reject_false]

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding
open PolyRaw (natAdd natMul natDiv natSub natLt natEq const pair fst snd snd_fst snd_snd boolOp)

private theorem base_eq (n : ℕ) : baseTime n = area n * (area n + 5) / 2 := by
  unfold baseTime
  generalize area n = m
  apply Nat.eq_div_of_mul_eq_right (by decide)
  induction m with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, ih]; ring

private theorem ideal_eq (n : ℕ) :
    ideal n = n * (n+1) * (2 * step n * (n-1) + 27) / 6 := by
  have aux (m c b : ℕ) :
      6 * (∑ i ∈ range m, (m-i) * (2*c*i + b)) = m * (m+1) * (2*c*(m-1) + 3*b) := by
    induction m generalizing b with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ', mul_add]
      have e (i : ℕ) : (m + 1 - (i + 1)) * (2*c*(i+1)+b) =
          (m-i)*(2*c*i+(2*c+b)) := by rw [Nat.add_sub_add_right]; ring
      simp_rw [e]
      rw [ih]
      cases m <;> simp only [Nat.add_sub_cancel, Nat.zero_sub, Nat.sub_zero] <;> ring
  apply Nat.eq_div_of_mul_eq_right (by decide)
  simpa only [ideal, mul_assoc, show (3 : ℕ) * 9 = 27 by decide] using aux n (step n) 9

-- Polynomial time for the canonical binary encoding.
section Computation
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem pmod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x % g x) := (pair hf hg).comp BinaryNatArith.natMod_raw

private theorem peq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x == g x) :=
  ((pair hf hg).comp natEq).congr fun a => by rw [Bool.eq_iff_iff]; simp

private theorem pfilter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun x : α × β => p x.1 x.2)) : PolyRaw (fun a => (l a).filter (p a)) := by
  have hf := PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (hp.ite (PolyRaw.singleton snd) PolyRaw.nil)
  refine hf.congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b bs ih => cases he : p a b <;> simp [he, ih]

private theorem pany {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun x : α × β => p x.1 x.2)) : PolyRaw (fun a => (l a).any (p a)) := by
  refine ((pair (const 0) ((pfilter (p := p) hl hp).comp PolyRaw.length)).comp natLt).congr ?_
  intro a
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_pos_iff, List.any_eq_true]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨b, List.mem_filter.mp hb⟩
  · rintro ⟨b, hb, he⟩ hn
    have h := List.mem_filter.mpr (show b ∈ l a ∧ p a b = true from ⟨hb, he⟩)
    rw [hn] at h
    exact List.not_mem_nil h

private theorem pget : PolyRaw (fun q : List ℕ × ℕ => q.1.getD q.2 0) := by
  have ht := PolyRaw.dropTakeOne (β := ℕ)
  obtain ⟨f,hf,he⟩ := ht
  refine ⟨_, hf.comp FrameLoop.polyFirstFrame, fun q => ?_⟩
  simp only [Function.comp_apply, he]
  by_cases h : q.2 < q.1.length
  · rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero,
      PolyRaw.encode_cons, FrameLoop.firstFrame_delimit, List.getD_eq_getElem _ _ h]
  · rw [List.drop_eq_nil_of_le (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

private theorem pspan {f : α → ℕ} (hf : PolyRaw f) : PolyRaw (fun a => span (f a)) :=
  natMul (const 3) (natAdd hf (const 3))
private theorem pstep {f : α → ℕ} (hf : PolyRaw f) : PolyRaw (fun a => step (f a)) :=
  natAdd (pspan hf) (const 1)
private theorem parea {f : α → ℕ} (hf : PolyRaw f) : PolyRaw (fun a => area (f a)) :=
  natMul (pstep hf) hf
private theorem pbase {f : α → ℕ} (hf : PolyRaw f) : PolyRaw (fun a => baseTime (f a)) :=
  (natDiv (natMul (parea hf) (natAdd (parea hf) (const 5))) (const 2)).congr
    fun _ => (base_eq _).symm
private theorem pideal {f : α → ℕ} (hf : PolyRaw f) : PolyRaw (fun a => ideal (f a)) :=
  (natDiv (natMul (natMul hf (natAdd hf (const 1))) (natAdd
    (natMul (natMul (const 2) (pstep hf)) (natSub hf (const 1))) (const 27))) (const 6)).congr
      fun _ => (ideal_eq _).symm

private theorem pscale {n K : α → ℕ} (hn : PolyRaw n) (hK : PolyRaw K) :
    PolyRaw (fun x => scale (n x) (K x)) := natMul (natMul (pspan hn) (pstep hn)) hK
private theorem pbonus {n K : α → ℕ} (hn : PolyRaw n) (hK : PolyRaw K) :
    PolyRaw (fun x => bonus (n x) (K x)) := natAdd (pscale hn hK) (const 1)
private theorem pforce {n K : α → ℕ} (hn : PolyRaw n) (hK : PolyRaw K) :
    PolyRaw (fun x => force (n x) (K x)) :=
  natMul (pbonus hn hK) (natAdd (natMul hn (pbase hn)) (const 1))
private theorem punit {n K : α → ℕ} (hn : PolyRaw n) (hK : PolyRaw K) :
    PolyRaw (fun x => unitCost (n x) (K x)) :=
  natAdd (natAdd (natAdd (pforce hn hK) (natMul (pbonus hn hK) hn))
    (natMul (natSub (natMul (const 2) (pspan hn)) (const 1)) hK))
    (natMul (pbonus hn hK) (pideal hn))
private theorem plimit {n K : α → ℕ} (hn : PolyRaw n) (hK : PolyRaw K) :
    PolyRaw (fun x => limit (n x) (K x)) := by
  have hs := pspan hn
  have ht := natSub hs (const 3)
  have hf := natAdd (natAdd hs ht) ht
  exact natSub (natAdd (natAdd (natMul (punit hn hK) (pbase hn))
    (natMul (pforce hn hK) (natMul hn hf))) (pscale hn hK)) (natMul (pbonus hn hK) (pideal hn))

private theorem pcase {a b c : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c) :
    PolyRaw (fun x => if a x = b x then c x else 0) := by
  exact (((pair ha hb).comp natEq).ite hc (const 0)).congr fun x => by simp

private theorem pprice {n K w i k : α → ℕ} (hn : PolyRaw n) (hK : PolyRaw K)
    (hw : PolyRaw w) (hi : PolyRaw i) (hk : PolyRaw k) :
    PolyRaw (fun x => price (n x) (K x) (w x) (i x) (k x)) := by
  have hs := pspan hn
  have hf := pforce hn hK
  have hp := natAdd hf (natMul (natSub (natMul (const 2) hs) (const 1)) hw)
  have hb := natAdd hf (natMul (pbonus hn hK) (natSub hn hi))
  have hd := natAdd (natAdd (pcase hk (const 0) hp) (pcase hk (const 1) hb)) (pcase hk (const 2) hb)
  have hc := natAdd (natAdd (natAdd (pcase hk (const 0) (natMul hs hw)) (pcase hk hs hp))
    (pcase hk (natSub hs (const 2)) hf)) (pcase hk (natSub hs (const 1)) hf)
  exact natSub (natAdd (punit hn hK) hc) hd

private theorem prows : PolyRaw rows :=
  natAdd (natMul (const 2) (fst.comp PolyRaw.length)) (const 1)

private theorem prange : PolyRaw (fun x : Data => List.range (area (rows x))) := by
  suffices h : PolyRaw (fun l : List ℕ => List.range (area (2*l.length+1))) from fst.comp h
  open Polynomial in
    refine PolyRaw.range (parea (natAdd (natMul (const 2) PolyRaw.length) (const 1)))
      ((3 * ((2*X+1)+3) + 1) * (2*X+1)) ?_
  intro l
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_one, area, step, span]
  have := PolyRaw.length_le_encode_list l
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem pjobs : PolyRaw (fun x : Data => jobs (rows x) x.2.2 (wt x)) := by
  refine PolyRaw.listMap (f := fun x a => flat (rows x)
    (fun i k => price (rows x) x.2.2 (wt x i) i k) a) prange ?_
  have hn : PolyRaw (fun p : Data × ℕ => rows p.1) := fst.comp prows
  have hi := natDiv snd (pstep hn)
  have hw := (pair (fst.comp fst) hi).comp pget
  exact pprice hn (fst.comp snd_snd) hw hi (pmod snd (pstep hn))

private theorem ptest {n : α → ℕ} {es : α → Edges} {e : α → ℕ × ℕ}
    (hn : PolyRaw n) (hl : PolyRaw es) (he : PolyRaw e) :
    PolyRaw (fun x => testEdge (n x) (es x) (e x)) := by
  have hi := natDiv (he.comp fst) (pstep hn)
  have hk := pmod (he.comp fst) (pstep hn)
  have hj := natDiv (he.comp snd) (pstep hn)
  have hm := pmod (he.comp snd) (pstep hn)
  have hmem := pany (p := fun x a => a.1 == (e x).1 / step (n x) && a.2 == (e x).2 / step (n x)) hl
    (boolOp (· && ·) (peq snd_fst (fst.comp hi)) (peq snd_snd (fst.comp hj)))
  have h₁ := boolOp (· && ·) (peq hj hi) (peq hm (natAdd hk (const 3)))
  have h₂ := boolOp (· && ·) (boolOp (· && ·) (boolOp (· && ·) (peq hj (natAdd hi (const 1)))
    ((pair (const 0) hm).comp natLt)) ((pair hm (const 3)).comp natLt))
    (peq hk (natAdd hm (natSub (pspan hn) (const 3))))
  have h₃ := boolOp (· && ·) (boolOp (· && ·) hmem (peq hk (pspan hn))) (peq hm (const 0))
  exact boolOp (· || ·) (boolOp (· || ·) h₁ h₂) h₃

private theorem pedges : PolyRaw (fun x : Data => edges (rows x) x.2.1) := by
  have hp : PolyRaw (fun x : Data => pairs (area (rows x))) := by
    refine PolyRaw.listFlatMap (f := fun x a => (List.range (area (rows x))).map
      fun b => (a,b)) prange ?_
    have ht : PolyRaw (fun p : (Data × ℕ) × ℕ => (p.1.2, p.2)) := pair (fst.comp snd) snd
    exact PolyRaw.listMap (f := fun (p : Data × ℕ) (b : ℕ) => (p.2,b)) (fst.comp prange) ht
  exact pfilter (p := fun x => testEdge (rows x) x.2.1) hp
    (ptest (fst.comp prows) (fst.comp snd_fst) snd)

private theorem pnot {a : α → Bool} (ha : PolyRaw a) : PolyRaw (fun x => !(a x)) :=
  boolOp (fun p _ => !p) ha (const false)

private theorem ptranslate : PolyRaw translate := by
  have hed := pany (p := fun (x : Data) (e : ℕ × ℕ) =>
      !(decide (e.1 < x.1.length) && decide (e.2 < x.1.length))) snd_fst
    (pnot (boolOp (· && ·) ((pair snd_fst (fst.comp (fst.comp PolyRaw.length))).comp natLt)
      ((pair snd_snd (fst.comp (fst.comp PolyRaw.length))).comp natLt)))
  have hwt := pany (p := fun (x : Data) (a : ℕ) => decide (x.2.2 < a)) fst
    ((pair (fst.comp snd_snd) snd).comp natLt)
  have hok : PolyRaw ok := boolOp (· && ·) (pnot hed) (pnot hwt)
  exact hok.ite (pair pjobs (pair pedges (plimit prows snd_snd))) (const reject)

end Computation

public theorem unitFlowShopChainsWeightedCompletionDec_polyManyOneRed_f3 :
    Cslib.Complexity.PolyManyOneRed unitFlowShopChainsWeightedCompletionDec
      f3UnitChainsWeightedCompletionDec := by
  have hc : PolyCanonical Data := polyCanonical_prod (polyCanonical_list polyCanonical_nat)
    (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  open FrameLoop in
    have hd : PolyDecodable Data := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        polyDecodable_nat)
    have hp := PolyRaw.decodeElim hc hd ptranslate reject
    refine ⟨_, hp.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun y => ?_⟩
    simp only [Function.comp_apply, unitFlowShopChainsWeightedCompletionDec,
      f3UnitChainsWeightedCompletionDec, bitDecode_bitEncode]
    cases he : bitDecode (α := Data) y with
    | none => simp [reject_false]
    | some x =>
      classical
      rw [Bool.eq_iff_iff]
      simp only [Option.elim_some, decide_eq_true_eq]
      exact (translate_correct x).trans ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

/-- **SAT reduces to FLOW SHOP `F3|p_ij=1;chains|Σw_iC_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: per the Brucker–Knust classification (*Complexity results for
scheduling problems*, class "Flow-shop problems without preemption", minimal NP-hard),
$F3|p_{ij} = 1; \mathrm{chains}|\sum w_i C_i$ is NP-hard in the strong sense (citing Tanaev, Sotskov
and Strusevich (1994)). -/
public theorem satDec_polyManyOneRed_f3UnitChainsWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec f3UnitChainsWeightedCompletionDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    UnitFlowShopChainsWeightedCompletion.satDec_polyManyOneRed_unitFlowShopChainsWeightedCompletion
    unitFlowShopChainsWeightedCompletionDec_polyManyOneRed_f3

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletion
