/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.HarmonicMass
import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.Resolution.Valuations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reserving primes for disjoint corrections

Choose at most `√T` primes in `(T/10, T]` and take products of 24 distinct
members for the first corrections. The last corrections use separate primes
in `(T^7/10, T^7]`. For sufficiently large `T` this gives enough choices for
up to `T³` sets while the reciprocal sum of all reserved primes can be made
arbitrarily small.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.DisjointUnitSums

open EventuallyGreedyEgyptianUnderapproxErdosProblem206Wanted
  renaming unitFractionSum → weight
open Finset Filter Real SmallModularInversesSumsErdosProblem1180Wanted

/-- A sparse set `R` of odd primes and two families indexed by `Fin k`. The tags are distinct
nonempty subsets of `R` with elements at most `T` and products in `[T^20, T^24]`. The primes
`τ i` are distinct members of `R` in `(T, T^7]`. -/
structure Labels (T k : ℕ) where
  R : Finset ℕ
  B : Fin k → Finset ℕ
  τ : Fin k → ℕ
  odd : OddPrimes R
  sparse : Sparse R
  tag : ∀ i, Tag R T (B i)
  nonempty : ∀ i, (B i).Nonempty
  bounds : ∀ i, T ^ 20 ≤ label (B i) ∧ label (B i) ≤ T ^ 24
  inj : Function.Injective B
  large : ∀ i, τ i ∈ R ∧ T < τ i ∧ τ i ≤ T ^ 7
  distinct : Function.Injective τ

private theorem thin {U : Finset ℕ} {X : ℝ} (hx : 20 ≤ X)
    (hu : U ⊆ window X) (hc : (U.card : ℝ) ≤ √X) :
    OddPrimes U ∧ weight U ≤ 10 / √X ∧
      ∀ y : ℝ, 1 ≤ y → ((U.filter fun n : ℕ => (n : ℝ) ≤ y).card : ℝ) ≤
        5 * y ^ ((9 : ℝ) / 10) := by
  have hp : 0 < X := by linarith
  have mem (p) (h : p ∈ U) := (mem_window hp.le).mp (hu h)
  refine ⟨fun p h => ⟨(mem p h).1, ?_⟩, ?_, ?_⟩
  · exact_mod_cast (show (2 : ℝ) < p by linarith [(mem p h).2.1])
  · simp only [weight, one_div]
    have h := sum_le_card_nsmul U (fun p : ℕ => (p : ℝ)⁻¹) (X / 10)⁻¹
      (fun p h => inv_anti₀ (by positivity) (mem p h).2.1.le)
    rw [nsmul_eq_mul] at h
    refine h.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
    field_simp
    nlinarith [sq_sqrt hp.le]
  intro y hy
  by_cases h : (U.filter fun n : ℕ => (n : ℝ) ≤ y).Nonempty
  · obtain ⟨n, hn⟩ := h
    obtain ⟨hn, hn'⟩ := mem_filter.mp hn
    refine ((Nat.cast_le.mpr (card_filter_le U _)).trans hc).trans ?_
    have hxy : √X ≤ 5 * √y := by
      apply (sqrt_le_left (by positivity)).mpr
      rw [mul_pow, sq_sqrt (by linarith : 0 ≤ y)]
      linarith [(mem n hn).2.1]
    rw [sqrt_eq_rpow y] at hxy
    exact hxy.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hy (by norm_num)) (by norm_num))
  rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
  positivity

private theorem enough : ∀ᶠ T : ℝ in atTop,
    ⌊√T⌋₊ ≤ (window T).card ∧ T ^ 3 ≤ (⌊√T⌋₊.choose 24 : ℝ) ∧
      T ^ 3 ≤ √(T ^ 7) ∧ √(T ^ 7) ≤ (window (T ^ 7)).card := by
  have windows : ∀ᶠ X : ℝ in atTop, √X ≤ (window X).card := by
    filter_upwards [window_large 1 zero_le_one, eventually_ge_atTop 1] with X hX hx
    rw [one_mul] at hX
    rw [sqrt_eq_rpow]
    exact (rpow_le_rpow_of_exponent_le hx (by norm_num)).trans hX
  filter_upwards [windows, (tendsto_pow_atTop (by decide : 7 ≠ 0)).eventually windows,
    absorb (show (1 : ℝ) / 4 < 1 / 2 by norm_num) (cost 24 + 1), eventually_ge_atTop 1]
    with T h₁ h₂ h₃ hT
  have ht : 0 ≤ T := by linarith
  refine ⟨Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (by positivity)).trans h₁), ?_, ?_, h₂⟩
  · have ha := one_le_rpow hT (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← sqrt_eq_rpow] at h₃
    have hc : cost 24 * T ^ ((1 : ℝ) / 4) ≤ ⌊√T⌋₊ := by
      linarith only [Nat.lt_floor_add_one (√T), h₃, ha]
    refine le_trans ?_ (choose_lower (by decide : 1 ≤ 24) ha hc)
    rw [← rpow_mul_natCast ht, ← rpow_natCast T 3]
    exact rpow_le_rpow_of_exponent_le hT (by norm_num)
  · apply (le_sqrt (by positivity) (by positivity)).mpr
    rw [← pow_mul]
    exact pow_le_pow_right₀ hT (by decide)

private theorem label_bounds {T : ℕ} (ht : 10 ^ 6 ≤ T)
    {B : Finset ℕ} (hb : B ⊆ window T) (hc : B.card = 24) :
    T ^ 20 ≤ label B ∧ label B ≤ T ^ 24 := by
  have mem (p) (hp : p ∈ B) := (mem_window (Nat.cast_nonneg T)).mp (hb hp)
  constructor
  · have hl : T ^ 24 ≤ 10 ^ 24 * label B := by
      have h : ∏ _p ∈ B, T ≤ ∏ p ∈ B, 10 * p := by
        apply Finset.prod_le_prod
        intro p hp
        exact_mod_cast (show (T : ℝ) ≤ 10 * p by linarith [(mem p hp).2.1])
      rw [Finset.prod_mul_distrib, prod_const, prod_const, hc] at h
      exact h
    have h : 10 ^ 24 ≤ T ^ 4 := by
      simpa only [← pow_mul] using Nat.pow_le_pow_left ht 4
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10 ^ 24)
    exact (Nat.mul_le_mul_right _ h).trans (by rw [← pow_add]; exact hl)
  · have h : ∏ p ∈ B, p ≤ ∏ _p ∈ B, T :=
      Finset.prod_le_prod fun p hp => Nat.cast_le.mp (mem p hp).2.2
    simpa only [prod_const, hc, label] using h

/-- For each positive `η`, all sufficiently large naturals `T` support
labels for every `k ≤ T³` with reserved reciprocal sum at most `η`. -/
theorem labels_exist {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop, ∀ k ≤ T ^ 3, ∃ L : Labels T k, weight L.R ≤ η := by
  have hlim : Tendsto (fun X : ℝ => 10 / √X) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  have hw := hlim.eventually (gt_mem_nhds (half_pos hη))
  have far : Tendsto (fun T : ℕ => (T : ℝ) ^ 7) atTop atTop :=
    (tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (10 ^ 6),
    tendsto_natCast_atTop_atTop.eventually enough, tendsto_natCast_atTop_atTop.eventually hw,
    far.eventually hw] with T ht caps h₁ h₂
  intro k hk
  have ht' : (20 : ℝ) ≤ T := by exact_mod_cast (show 20 ≤ T by omega)
  have ht₀ : (1 : ℝ) ≤ T := by linarith
  have ht₇ : (20 : ℝ) ≤ (T : ℝ) ^ 7 :=
    ht'.trans (le_self_pow₀ ht₀ (by decide))
  have hk' : (k : ℝ) ≤ (T : ℝ) ^ 3 := by exact_mod_cast hk
  obtain ⟨hU, hB, hV, hV'⟩ := caps
  obtain ⟨U, hu, hu'⟩ := exists_subset_card_eq hU
  obtain ⟨V, hv, hv'⟩ := exists_subset_card_eq
    (Nat.cast_le.mp ((hk'.trans hV).trans hV'))
  obtain ⟨b⟩ : Nonempty (Fin k ↪ ↥(U.powersetCard 24)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe, card_powersetCard, hu']
    exact Nat.cast_le.mp (hk'.trans hB)
  obtain ⟨t⟩ : Nonempty (Fin k ↪ ↥V) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe, hv']
  obtain ⟨hpu, hwu, hsu⟩ := thin ht' hu (hu' ▸ Nat.floor_le (by positivity))
  obtain ⟨hpv, hwv, hsv⟩ := thin ht₇ hv (hv' ▸ hk'.trans hV)
  have tag_mem (i) := mem_powersetCard.mp (b i).property
  have sub (i) := (tag_mem i).1.trans hu
  refine ⟨⟨U ∪ V, fun i => b i, fun i => t i, ?_, ?_, ?_, ?_, ?_,
    fun _ _ h => b.injective (Subtype.ext h), ?_,
    fun _ _ h => t.injective (Subtype.ext h)⟩, ?_⟩
  · intro p hp
    exact (mem_union.mp hp).elim (hpu p) (hpv p)
  · intro y hy
    rw [filter_union]
    have h := Nat.cast_le (α := ℝ) |>.mpr (card_union_le
      (U.filter fun n : ℕ => (n : ℝ) ≤ y) (V.filter fun n : ℕ => (n : ℝ) ≤ y))
    rw [Nat.cast_add] at h
    linarith only [h, hsu y hy, hsv y hy]
  · intro i
    exact ⟨(tag_mem i).1.trans subset_union_left, fun p hp =>
      Nat.cast_le.mp ((mem_window (Nat.cast_nonneg T)).mp (sub i hp)).2.2⟩
  · intro i
    exact card_pos.mp (by rw [(tag_mem i).2]; decide)
  · exact fun i => label_bounds ht (sub i) (tag_mem i).2
  · intro i
    obtain ⟨_, hl, hh⟩ := (mem_window (by positivity)).mp (hv (t i).property)
    refine ⟨mem_union_right _ (t i).property, ?_, by exact_mod_cast hh⟩
    have h : (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 7 := pow_le_pow_right₀ ht₀ (by decide)
    exact_mod_cast (show (T : ℝ) < (t i : ℕ) by nlinarith)
  · change weight (U ∪ V) ≤ η
    have hu : weight (U ∪ V) ≤ weight U + weight V := by
      simpa [weight, DuffinSchaeffer.SecondMoment.recipSum] using
        DuffinSchaeffer.SecondMoment.recipSum_union_le 0 U V
    refine hu.trans ?_
    change 10 / √(T : ℝ) < η / 2 at h₁
    change 10 / √((T : ℝ) ^ 7) < η / 2 at h₂
    linarith only [hwu, hwv, h₁, h₂]

end MathlibExt.NumberTheory.DisjointUnitSums
