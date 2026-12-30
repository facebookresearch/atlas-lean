/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.PackingTraces
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-!
# Packing set families of bounded VC-dimension

Double counting the gains when one coordinate is added to a sample gives the VC packing bound.
-/

namespace MathlibExt.Combinatorics.VCPacking

open Finset

variable {V : Type*} [DecidableEq V]

private theorem gain_of_mem (F : Finset (Finset V)) {S : Finset V} {a : V} (ha : a ∈ S) :
    gain F S a = 0 := by
  apply sum_eq_zero
  intro p _
  by_cases h : a ∈ p
  · have e : ((fiber F S p).filter fun s => a ∉ s) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hr, hn⟩ := mem_filter.mp hr
      have he := (mem_filter.mp hr).2
      exact hn (inter_subset_right (he ▸ h))
    simp [cut, e]
  · have e : ((fiber F S p).filter fun s => a ∈ s) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hr, hy⟩ := mem_filter.mp hr
      exact h ((mem_filter.mp hr).2 ▸ mem_inter.mpr ⟨ha, hy⟩)
    simp [cut, e]

private theorem incidence_sum [Fintype V] (k : ℕ) (g : Finset V → V → ℕ) :
    ∑ S ∈ univ.powersetCard k, ∑ a ∈ Sᶜ, g S a =
      ∑ U ∈ univ.powersetCard (k + 1), ∑ a ∈ U, g (U.erase a) a := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, a⟩ hp
    simp only [mem_sigma, mem_powersetCard_univ, mem_compl] at hp
    simp [hp.1, hp.2]
  · rintro ⟨U, a⟩ hp
    obtain ⟨hcard, ha⟩ := mem_sigma.mp hp
    simp [ha, card_erase_of_mem, mem_powersetCard_univ.mp hcard]
  · rintro ⟨S, a⟩ hp
    simp [erase_insert (mem_compl.mp (mem_sigma.mp hp).2)]
  · rintro ⟨U, a⟩ hp
    simp [insert_erase (mem_sigma.mp hp).2]
  · rintro ⟨S, a⟩ hp
    simp [erase_insert (mem_compl.mp (mem_sigma.mp hp).2)]

/-- The number of traces on a sample of size `k` from a VC-dimension at most `d` family is
bounded by the binomial sum up through `d`, independently of the original ground set size. -/
public theorem card_traces_le (F : Finset (Finset V)) (S : Finset V) {d : ℕ} (hd : F.vcDim ≤ d) :
    (traces F S).card ≤ ∑ j ∈ range (d + 1), S.card.choose j := by
  apply (traces F S).card_le_card_shatterer.trans
  simp_rw [← card_powersetCard]
  apply (card_le_card ?_).trans card_biUnion_le
  intro p hp
  have hs := mem_shatterer.mp hp
  obtain ⟨q, hq, hsub⟩ := hs.exists_superset
  obtain ⟨r, _, rfl⟩ := mem_image.mp hq
  exact mem_biUnion.mpr ⟨p.card, mem_range.mpr (Nat.lt_succ_of_le
    ((shatters_of_traces hs).card_le_vcDim.trans hd)), mem_powersetCard.mpr
      ⟨hsub.trans inter_subset_left, rfl⟩⟩

private theorem sample_averaging [Fintype V] (F : Finset (Finset V)) {D k d B : ℕ}
    (hd : F.vcDim ≤ d) (hD : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → D ≤ (s \ t).card + (t \ s).card)
    (hB : ∀ S : Finset V, S.card = k → (traces F S).card ≤ B) :
    (Fintype.card V).choose k * (D * (F.card - B)) ≤
      2 * ((Fintype.card V).choose (k + 1) * (d * F.card)) := by
  let samples (j : ℕ) := (univ : Finset V).powersetCard j
  have lower (S : Finset V) (hs : S ∈ samples k) :
      D * (F.card - B) ≤ 2 * ∑ a ∈ Sᶜ, gain F S a := by
    have he : ∑ a ∈ Sᶜ, gain F S a = ∑ a, gain F S a := sum_subset (subset_univ _) fun a _ h =>
      gain_of_mem F (by simpa using h)
    rw [he]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (hB _ (mem_powersetCard_univ.mp hs)) _)).trans
      (sum_gain_lower _ _ _ hD)
  have upper (U : Finset V) : ∑ a ∈ U, gain F (U.erase a) a ≤ d * F.card :=
    (sum_gain_erase_le ..).trans (Nat.mul_le_mul_right _ hd)
  have h₁ := sum_le_sum lower
  have h₂ := sum_le_sum (s := samples (k + 1)) (fun U _ => upper U)
  simp only [samples, sum_const, card_powersetCard, card_univ, ← mul_sum, incidence_sum] at h₁ h₂
  exact h₁.trans (Nat.mul_le_mul_left 2 h₂)

/-- Discrete VC packing bound: for a family of VC-dimension at most `d` and minimum symmetric
difference `D > 0` on an `n`-element ground set, a sample size `k` with `4dn ≤ D(k+1)` and
`k ≤ n` bounds the family size by twice the Sauer–Shelah sum on `k` coordinates. -/
public theorem card_le_two_mul_sum_choose [Fintype V] (F : Finset (Finset V)) {D k d : ℕ}
    (hd : F.vcDim ≤ d) (hD : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → D ≤ (s \ t).card + (t \ s).card)
    (hpos : 0 < D) (hk : k ≤ Fintype.card V) (hs : 4 * d * Fintype.card V ≤ D * (k + 1)) :
    F.card ≤ 2 * ∑ j ∈ range (d + 1), k.choose j := by
  let n := Fintype.card V
  let B := ∑ j ∈ range (d + 1), k.choose j
  have hb := sample_averaging (k := k) (B := B) F hd hD fun S he => by
    simpa [B, he] using card_traces_le F S hd
  have hb' : n.choose k * ((D * (k + 1)) * (F.card - B)) ≤
      n.choose k * (2 * (n - k) * d * F.card) := by
    calc
      _ = (n.choose k * (D * (F.card - B))) * (k + 1) := by ring
      _ ≤ (2 * (n.choose (k + 1) * (d * F.card))) * (k + 1) := Nat.mul_le_mul_right _ hb
      _ = 2 * (n.choose (k + 1) * (k + 1)) * d * F.card := by ring
      _ = _ := by rw [Nat.choose_succ_right_eq]; ring
  have h₀ := Nat.le_of_mul_le_mul_left hb' (Nat.choose_pos hk)
  have bound : (D * (k + 1)) * (2 * (F.card - B)) ≤ (D * (k + 1)) * F.card := by
    calc
      _ = 2 * ((D * (k + 1)) * (F.card - B)) := by ring
      _ ≤ 2 * (2 * (n - k) * d * F.card) := Nat.mul_le_mul_left 2 h₀
      _ = (4 * d * (n - k)) * F.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.sub_le n k)).trans hs)
  have small := Nat.le_of_mul_le_mul_left bound (Nat.mul_pos hpos (Nat.succ_pos k))
  change F.card ≤ 2 * B
  omega

/-- For natural numbers `d` and `k`, the sum of the first `d + 1` binomial coefficients
`k.choose j` is at most `(d + 1) * (k + 1) ^ d`. -/
public theorem choose_sum_le (d k : ℕ) :
    ∑ j ∈ range (d + 1), k.choose j ≤ (d + 1) * (k + 1) ^ d := by
  calc
    _ ≤ ∑ _j ∈ range (d + 1), (k + 1) ^ d := sum_le_sum fun j hj =>
      (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ k) j).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (mem_range.mp hj))))
    _ = _ := by simp

/-- A `D`-separated family of VC-dimension at most `d` on at most `q * D` points has size at most
`2(d+1)(4dq+1)^d`, even when the sample used in the counting argument exceeds the ground size. -/
public theorem card_le_of_mul_separation [Fintype V] (F : Finset (Finset V)) {d D q : ℕ}
    (hd : F.vcDim ≤ d) (hD : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → D ≤ (s \ t).card + (t \ s).card)
    (hq : Fintype.card V ≤ q * D) : F.card ≤ 2 * (d + 1) * (4 * d * q + 1) ^ d := by
  let k := 4 * d * q
  by_cases hk : k ≤ Fintype.card V ∧ 0 < D
  · have hs : 4 * d * Fintype.card V ≤ D * (k + 1) := calc
      _ ≤ 4 * d * (q * D) := Nat.mul_le_mul_left _ hq
      _ = D * k := by dsimp [k]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ k)
    rw [mul_assoc]
    exact (card_le_two_mul_sum_choose F hd hD hk.2 hk.1 hs).trans
      (Nat.mul_le_mul_left 2 (choose_sum_le d k))
  · have hkn : Fintype.card V ≤ k := by
      by_cases h : D = 0
      · simp [h] at hq
        omega
      · omega
    have he : traces F univ = F := by simp [traces]
    have h₁ := card_traces_le F univ hd
    rw [he, card_univ] at h₁
    have h₂ := Nat.pow_le_pow_left (Nat.succ_le_succ hkn) d
    have hu := (h₁.trans (choose_sum_le ..)).trans (Nat.mul_le_mul_left _ h₂)
    change F.card ≤ 2 * (d + 1) * (k + 1) ^ d
    rw [mul_assoc]
    exact hu.trans (Nat.le_mul_of_pos_left _ (by decide))

end MathlibExt.Combinatorics.VCPacking
