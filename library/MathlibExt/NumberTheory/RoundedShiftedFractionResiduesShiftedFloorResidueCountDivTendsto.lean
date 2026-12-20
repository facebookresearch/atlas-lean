/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.NumberTheory.ShiftedFloorThresholdCounts
import MathlibExt.Analysis.ScalarCalculus
import MathlibExt.NumberTheory.AlternatingReciprocalIntegral

/-!
# Limiting densities of shifted floor residue counts

We prove convergence of the normalized shifted floor residue counts for `1 ≤ r ≤ m`,
`0 ≤ α < 1`, and `0 ≤ ν < 1`. Finite truncations reduce the counts to differences of
threshold counts; the omitted denominators have vanishing density. The reciprocal-series
integral formula gives the limits for `r ≥ 2`. Partitioning the residue classes and their
integrals gives the limit for `r = 1`, including `α = 0` with positive `ν`.

## References

- Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted Fractions with a Common
  Numerator*, Journal of Integer Sequences 27 (2024), Article 24.2.5, Section 4.
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Shor/shor3.pdf
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology

private theorem floor_ratio_tendsto (ν c : ℝ) :
    Tendsto (fun n : ℕ => (⌊((n : ℝ) - ν) / c⌋ : ℝ) / n) atTop (𝓝 (1 / c)) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hmain : Tendsto (fun n : ℕ => (((n : ℝ) - ν) / c) / n) atTop (𝓝 (1 / c)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := ν)).mul hinv)).div_const c
    simp only [mul_zero, sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hlower : Tendsto (fun n : ℕ => (((n : ℝ) - ν) / c - 1) / n) atTop (𝓝 (1 / c)) := by
    have h := hmain.sub hinv
    simpa only [sub_zero, sub_div, one_div] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hmain
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (Int.floor_le _) (Nat.cast_nonneg n)

private theorem tail_count (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) (α ν : ℝ)
    (hα₁ : α < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) :
    (((Finset.Icc 1 n).filter
      (fun d : ℕ => (k : ℤ) ≤ ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋)).card : ℤ) =
      ⌊((n : ℝ) - ν) / (k - α)⌋ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : 1 ≤ (k : ℝ) - α := by linarith
  have hdenpos : 0 < (k : ℝ) - α := zero_lt_one.trans_le hden
  have hnum : 0 ≤ (n : ℝ) - ν := by linarith
  let t : ℝ := ((n : ℝ) - ν) / (k - α)
  have ht₀ : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr (div_nonneg hnum hdenpos.le)
  have htn : t ≤ n := by
    apply (div_le_iff₀ hdenpos).mpr
    calc
      (n : ℝ) - ν ≤ n := sub_le_self _ hν₀
      _ = n * 1 := (mul_one _).symm
      _ ≤ n * ((k : ℝ) - α) := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg n)
  have hcast : (⌊t⌋.toNat : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg ht₀
  have hbound : ⌊t⌋.toNat ≤ n := by
    have h : ⌊t⌋ ≤ (n : ℤ) := by exact_mod_cast (Int.floor_le t).trans htn
    exact_mod_cast (hcast.trans_le h)
  have hcut (d : ℕ) (hd : 1 ≤ d) :
      (k : ℤ) ≤ ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ ↔ d ≤ ⌊t⌋.toNat := by
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    rw [Int.le_floor, Int.cast_natCast, ← sub_le_iff_le_add, le_div_iff₀ hdpos, mul_comm,
      ← le_div_iff₀ hdenpos]
    change (d : ℝ) ≤ t ↔ d ≤ ⌊t⌋.toNat
    rw [← Int.cast_natCast, ← Int.le_floor]
    omega
  have hfilter :
      (Finset.Icc 1 n).filter
        (fun d : ℕ => (k : ℤ) ≤ ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋) =
          Finset.Icc 1 ⌊t⌋.toNat := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd, _⟩, h⟩
      exact ⟨hd, (hcut d hd).mp h⟩
    · rintro ⟨hd, h⟩
      exact ⟨⟨hd, h.trans hbound⟩, (hcut d hd).mpr h⟩
  rw [hfilter, Nat.card_Icc, Nat.add_sub_cancel]
  exact hcast

private theorem equality_count (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) (α ν : ℝ)
    (hα₁ : α < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) :
    (((Finset.Icc 1 n).filter
      (fun d : ℕ => ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = (k : ℤ))).card : ℝ) =
      (⌊((n : ℝ) - ν) / (k - α)⌋ : ℝ) -
        (⌊((n : ℝ) - ν) / ((k : ℝ) + 1 - α)⌋ : ℝ) := by
  classical
  let s := (Finset.Icc 1 n).filter
    (fun d : ℕ => (k : ℤ) ≤ ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋)
  have hsplit := s.card_filter_add_card_filter_not
    (fun d : ℕ => (k + 1 : ℤ) ≤ ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋)
  have hf₁ : s.filter
      (fun d : ℕ => (k + 1 : ℤ) ≤ ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋) =
      (Finset.Icc 1 n).filter
        (fun d : ℕ => ((k + 1 : ℕ) : ℤ) ≤ ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋) := by
    ext d
    simp only [s, Finset.mem_filter, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
    omega
  have hf₂ : s.filter
      (fun d : ℕ => ¬(k + 1 : ℤ) ≤ ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋) =
      (Finset.Icc 1 n).filter
        (fun d : ℕ => ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = (k : ℤ)) := by
    ext d
    simp only [s, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hf₁, hf₂] at hsplit
  have hreal := congrArg (fun z : ℕ => (z : ℝ)) hsplit
  have htail₁ := congrArg (fun z : ℤ => (z : ℝ)) (tail_count n k hn hk α ν hα₁ hν₀ hν₁)
  have htail₂ := congrArg (fun z : ℤ => (z : ℝ))
    (tail_count n (k + 1) hn (by omega) α ν hα₁ hν₀ hν₁)
  simp only [Nat.cast_add, Nat.cast_one, Int.cast_natCast] at hreal htail₁ htail₂
  change _ = s.card at hsplit
  change (s.card : ℝ) = _ at htail₁
  linarith

private theorem positive_modEq_rep (q : ℤ) (r m : ℕ) (hq : 0 < q)
    (hrm : r ≤ m) (hm : 0 < m) (h : q ≡ r [ZMOD m]) :
    ∃ i : ℕ, q = (r + i * m : ℕ) := by
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp h
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hrm' : (r : ℤ) ≤ m := by exact_mod_cast hrm
  have hznonpos : z ≤ 0 := by
    by_contra hnot
    have hzpos : 1 ≤ z := by omega
    have hmul : (m : ℤ) ≤ m * z := by nlinarith
    omega
  refine ⟨(-z).toNat, ?_⟩
  have hcast : (((-z).toNat : ℕ) : ℤ) = -z := Int.toNat_of_nonneg (by omega)
  push_cast
  rw [hcast]
  nlinarith [hz]

private theorem positive_floor_of_ne_last (n d : ℕ) (α ν : ℝ) (hα₀ : 0 ≤ α)
    (hν₁ : ν < 1) (hd : d ∈ Finset.Icc 1 n) (hdn : d ≠ n) :
    (0 : ℤ) < ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ := by
  have hd₁ := (Finset.mem_Icc.mp hd).1
  have hdlt : d + 1 ≤ n := by have := (Finset.mem_Icc.mp hd).2; omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdlt' : (d : ℝ) + 1 ≤ n := by exact_mod_cast hdlt
  have hdiv : (1 : ℝ) ≤ ((n : ℝ) - ν) / d := by
    rw [le_div_iff₀ hd']
    linarith
  have hfloor : (1 : ℤ) ≤ ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ :=
    Int.le_floor.mpr (by norm_num; linarith)
  omega

private theorem residue_truncation (n r m K : ℕ) (hm : 0 < m) (hrm : r ≤ m)
    (α ν : ℝ) (hα₀ : 0 ≤ α) (hν₁ : ν < 1) :
    let A := (Finset.Icc 1 n).filter (fun d : ℕ =>
      ∃ i ∈ Finset.range K, ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = (r + i * m : ℕ))
    A.card ≤ shiftedFloorResidueCount n α ν r m ∧
      shiftedFloorResidueCount n α ν r m ≤ A.card +
        ((Finset.Icc 1 n).filter (fun d : ℕ =>
          ((r + K * m : ℕ) : ℤ) ≤ ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋)).card + 1 := by
  classical
  dsimp only
  let C := (Finset.Icc 1 n).filter (fun d : ℕ =>
    ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ ≡ r [ZMOD m])
  let A := (Finset.Icc 1 n).filter (fun d : ℕ =>
    ∃ i ∈ Finset.range K, ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = (r + i * m : ℕ))
  let T := (Finset.Icc 1 n).filter (fun d : ℕ =>
    ((r + K * m : ℕ) : ℤ) ≤ ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋)
  have hAC : A ⊆ C := by
    intro d hd
    obtain ⟨hd, i, hi, hq⟩ := Finset.mem_filter.mp hd
    apply Finset.mem_filter.mpr
    refine ⟨hd, ?_⟩
    rw [hq, Int.modEq_iff_dvd]
    refine ⟨-(i : ℤ), ?_⟩
    push_cast
    ring
  have hcover : C ⊆ (A ∪ T) ∪ {n} := by
    intro d hd
    obtain ⟨hdi, hmod⟩ := Finset.mem_filter.mp hd
    by_cases hdn : d = n
    · simp [hdn]
    obtain ⟨i, hi⟩ := positive_modEq_rep _ r m
      (positive_floor_of_ne_last n d α ν hα₀ hν₁ hdi hdn) hrm hm hmod
    apply Finset.mem_union_left
    by_cases hiK : i < K
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨hdi, i, Finset.mem_range.mpr hiK, hi⟩
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hdi, ?_⟩
      rw [hi]
      exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right m (by omega : K ≤ i)) r
  change A.card ≤ C.card ∧ C.card ≤ A.card + T.card + 1
  constructor
  · exact Finset.card_le_card hAC
  · calc
      C.card ≤ ((A ∪ T) ∪ {n}).card := Finset.card_le_card hcover
      _ ≤ (A ∪ T).card + ({n} : Finset ℕ).card := Finset.card_union_le _ _
      _ ≤ A.card + T.card + 1 := by simpa using Nat.add_le_add_right (Finset.card_union_le A T) 1

private theorem truncation_card (n r m K : ℕ) (hm : 0 < m) (α ν : ℝ) :
    ((Finset.Icc 1 n).filter (fun d : ℕ =>
      ∃ i ∈ Finset.range K, ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = (r + i * m : ℕ))).card =
      ∑ i ∈ Finset.range K, ((Finset.Icc 1 n).filter (fun d : ℕ =>
        ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = (r + i * m : ℕ))).card := by
  classical
  have heq : (Finset.Icc 1 n).filter (fun d : ℕ =>
      ∃ i ∈ Finset.range K, ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = (r + i * m : ℕ)) =
      (Finset.range K).biUnion (fun i => (Finset.Icc 1 n).filter (fun d : ℕ =>
        ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = (r + i * m : ℕ))) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    aesop
  rw [heq]
  apply Finset.card_biUnion
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro d hdi hdj
  have hq := (Finset.mem_filter.mp hdi).2.symm.trans (Finset.mem_filter.mp hdj).2
  have hq' : r + i * m = r + j * m := by exact_mod_cast hq
  exact hij (Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel hq'))

private theorem truncation_tendsto (r m K : ℕ) (hr : 2 ≤ r) (hm : 0 < m)
    (α ν : ℝ) (hα₁ : α < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) :
    Tendsto (fun n : ℕ =>
      (((Finset.Icc 1 n).filter (fun d : ℕ =>
        ∃ i ∈ Finset.range K, ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = (r + i * m : ℕ))).card : ℝ) / n)
      atTop (𝓝 (∑ i ∈ Finset.range K,
        (1 / ((r : ℝ) + i * m - α) - 1 / ((r : ℝ) + i * m + 1 - α)))) := by
  classical
  simp_rw [truncation_card _ r m K hm α ν, Nat.cast_sum, Finset.sum_div]
  apply tendsto_finsetSum
  intro i hi
  have h := (floor_ratio_tendsto ν ((r + i * m : ℕ) - α)).sub
    (floor_ratio_tendsto ν ((r + i * m : ℕ) + 1 - α))
  simp only [Nat.cast_add, Nat.cast_mul, sub_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [equality_count n (r + i * m) hn (by omega) α ν hα₁ hν₀ hν₁]
  push_cast
  simp only [sub_div]

private theorem paired_summable (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (α : ℝ) (hα₁ : α < 1) :
    Summable (fun i : ℕ =>
      1 / ((r : ℝ) + i * m - α) - 1 / ((r : ℝ) + i * m + 1 - α)) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let g : ℕ → ℝ := fun i => 1 / ((r : ℝ) + i * m - α)
  have hpos (i : ℕ) : 0 < (r : ℝ) + i * m - α := by
    have : (0 : ℝ) ≤ i * m := mul_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg m)
    linarith
  have hnonneg (i : ℕ) :
      0 ≤ 1 / ((r : ℝ) + i * m - α) - 1 / ((r : ℝ) + i * m + 1 - α) := by
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (hpos i) (by linarith)
  apply summable_of_sum_range_le hnonneg (c := g 0)
  intro N
  calc
    ∑ i ∈ Finset.range N,
        (1 / ((r : ℝ) + i * m - α) - 1 / ((r : ℝ) + i * m + 1 - α)) ≤
      ∑ i ∈ Finset.range N, (g i - g (i + 1)) := by
        apply Finset.sum_le_sum
        intro i hi
        apply sub_le_sub_left
        apply one_div_le_one_div_of_le
        · linarith [hpos i]
        · push_cast
          nlinarith
    _ = g 0 - g N := Finset.sum_range_sub' g N
    _ ≤ g 0 := sub_le_self _ (div_nonneg zero_le_one (hpos N).le)

private theorem truncation_limit (f : ℕ → ℝ) (a e : ℕ → ℕ → ℝ) (p t : ℕ → ℝ)
    (L : ℝ) (ha : ∀ K, Tendsto (a K) atTop (𝓝 (p K)))
    (he : ∀ K, Tendsto (e K) atTop (𝓝 (t K)))
    (hp : Tendsto p atTop (𝓝 L)) (ht : Tendsto t atTop (𝓝 0))
    (hlo : ∀ K, ∀ᶠ n in atTop, a K n ≤ f n)
    (hhi : ∀ K, ∀ᶠ n in atTop, f n ≤ a K n + e K n) :
    Tendsto f atTop (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨K, hK⟩ := ((tendsto_order.mp hp).1 b hb).exists
    filter_upwards [(tendsto_order.mp (ha K)).1 b hK, hlo K] with n hn hbound
    exact hn.trans_le hbound
  · intro b hb
    have hpt : Tendsto (fun K => p K + t K) atTop (𝓝 L) := by
      simpa using hp.add ht
    obtain ⟨K, hK⟩ := ((tendsto_order.mp hpt).2 b hb).exists
    filter_upwards [(tendsto_order.mp ((ha K).add (he K))).2 b hK, hhi K] with n hn hbound
    exact hbound.trans_lt hn

private theorem residue_series_tendsto (r m : ℕ) (hr : 2 ≤ r) (hrm : r ≤ m)
    (α ν : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) :
    Tendsto (fun n : ℕ => (shiftedFloorResidueCount n α ν r m : ℝ) / n) atTop
      (𝓝 (∑' i : ℕ,
        (1 / ((r : ℝ) + i * m - α) - 1 / ((r : ℝ) + i * m + 1 - α)))) := by
  classical
  have hm : 0 < m := by omega
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  let a : ℕ → ℕ → ℝ := fun K n =>
    (((Finset.Icc 1 n).filter (fun d : ℕ => ∃ i ∈ Finset.range K,
      ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = (r + i * m : ℕ))).card : ℝ) / n
  let e : ℕ → ℕ → ℝ := fun K n =>
    (⌊((n : ℝ) - ν) / ((r : ℝ) + K * m - α)⌋ : ℝ) / n + (n : ℝ)⁻¹
  let p : ℕ → ℝ := fun K => ∑ i ∈ Finset.range K,
    (1 / ((r : ℝ) + i * m - α) - 1 / ((r : ℝ) + i * m + 1 - α))
  let t : ℕ → ℝ := fun K => 1 / ((r : ℝ) + K * m - α)
  have ht : Tendsto t atTop (𝓝 0) := by
    have htop := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (Nat.cast_pos.mpr hm : (0 : ℝ) < m)
    have htop' : Tendsto (fun K : ℕ => (r : ℝ) + K * m - α) atTop atTop := by
      apply (htop.atTop_add (tendsto_const_nhds (x := (r : ℝ) - α))).congr
      intro K
      ring
    convert htop'.inv_tendsto_atTop using 1
    funext K
    exact one_div _
  apply truncation_limit _ a e p t _
  · intro K
    exact truncation_tendsto r m K hr hm α ν hα₁ hν₀ hν₁
  · intro K
    simpa [e, t] using (floor_ratio_tendsto ν ((r : ℝ) + K * m - α)).add hinv
  · exact (paired_summable r m (by omega) (by omega) α hα₁).hasSum.tendsto_sum_nat
  · exact ht
  · intro K
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h := (residue_truncation n r m K hm hrm α ν hα₀ hν₁).1
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg n)
  · intro K
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h := (residue_truncation n r m K hm hrm α ν hα₀ hν₁).2
    have hreal : (shiftedFloorResidueCount n α ν r m : ℝ) ≤
        (((Finset.Icc 1 n).filter (fun d : ℕ => ∃ i ∈ Finset.range K,
          ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = (r + i * m : ℕ))).card : ℝ) +
        (⌊((n : ℝ) - ν) / ((r : ℝ) + K * m - α)⌋ : ℝ) + 1 := by
      have htail := congrArg (fun z : ℤ => (z : ℝ))
        (tail_count n (r + K * m) hn (by omega) α ν hα₁ hν₀ hν₁)
      simp only [Nat.cast_add, Nat.cast_mul, Int.cast_natCast] at htail
      have h' := Nat.cast_le (α := ℝ).mpr h
      push_cast at h'
      rwa [htail] at h'
    have hbound := div_le_div_of_nonneg_right hreal (Nat.cast_nonneg n)
    simpa only [a, e, add_div, one_div, add_assoc] using hbound

private def representative (q : ℤ) (m : ℕ) : ℕ := ((q - 1) % m).toNat + 1

private theorem representative_spec (q : ℤ) (m : ℕ) (hm : 0 < m) :
    representative q m ∈ Finset.Icc 1 m ∧ q ≡ representative q m [ZMOD m] := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hnonneg : 0 ≤ (q - 1) % m := Int.emod_nonneg _ hm'.ne'
  have hlt : (q - 1) % m < m := Int.emod_lt_of_pos _ hm'
  have hcast : (representative q m : ℤ) = (q - 1) % m + 1 := by
    simp only [representative, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hnonneg]
  constructor
  · apply Finset.mem_Icc.mpr
    constructor
    · simp [representative]
    · have : (representative q m : ℤ) ≤ m := by omega
      exact_mod_cast this
  · change q % (m : ℤ) = (representative q m : ℤ) % m
    rw [hcast, Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel]

private theorem representatives_unique (s r m : ℕ) (hs : s ∈ Finset.Icc 1 m)
    (hr : r ∈ Finset.Icc 1 m) (h : (s : ℤ) ≡ r [ZMOD m]) : s = r := by
  obtain ⟨hs₀, hs₁⟩ := Finset.mem_Icc.mp hs
  obtain ⟨hr₀, hr₁⟩ := Finset.mem_Icc.mp hr
  have hs₀' : (1 : ℤ) ≤ s := by exact_mod_cast hs₀
  have hs₁' : (s : ℤ) ≤ m := by exact_mod_cast hs₁
  have hr₀' : (1 : ℤ) ≤ r := by exact_mod_cast hr₀
  have hr₁' : (r : ℤ) ≤ m := by exact_mod_cast hr₁
  have h' := h.sub_right 1
  change ((s : ℤ) - 1) % m = ((r : ℤ) - 1) % m at h'
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h'
  omega

private theorem residue_partition (n m : ℕ) (hm : 0 < m) (α ν : ℝ) :
    ∑ r ∈ Finset.Icc 1 m, shiftedFloorResidueCount n α ν r m = n := by
  classical
  let g : ℕ → ℕ := fun d => representative ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ m
  have h := Finset.card_eq_sum_card_fiberwise
    (f := g) (s := Finset.Icc 1 n) (t := Finset.Icc 1 m)
    (fun d _ => (representative_spec _ m hm).1)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  refine Eq.trans ?_ h.symm
  apply Finset.sum_congr rfl
  intro r hr
  unfold shiftedFloorResidueCount
  congr 1
  ext d
  simp only [Finset.mem_filter]
  have hrep := representative_spec ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ m hm
  constructor
  · rintro ⟨hd, hmod⟩
    exact ⟨hd, representatives_unique _ r m hrep.1 hr (hrep.2.symm.trans hmod)⟩
  · rintro ⟨hd, hgr⟩
    exact ⟨hd, hgr ▸ hrep.2⟩

private theorem residue_integrable (j m : ℕ) (hm : 0 < m) (α : ℝ) (hα₁ : α < 1) :
    IntervalIntegrable (fun x : ℝ => (1 - x) * x ^ ((j : ℝ) - α) / (1 - x ^ m))
      MeasureTheory.volume 0 1 := by
  have hp := (ScalarCalculus.hasDerivAt_and_integral_powerLaw (-α)).2 (by linarith)
  apply hp.1.mono_fun'
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · apply MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    by_cases hxone : x = 1
    · simp [hxone]
    have hxlt : x < 1 := lt_of_le_of_ne hx.2 hxone
    have hxm : x ^ m ≤ x := pow_le_of_le_one hx.1.le hx.2 (by omega)
    have hden : 0 < 1 - x ^ m := by linarith
    have hfactor : (1 - x) / (1 - x ^ m) ≤ 1 := by
      rw [div_le_iff₀ hden]
      linarith
    have hpower : (j : ℝ) - α = -α + j := by ring
    dsimp only
    rw [Real.norm_of_nonneg (div_nonneg
      (mul_nonneg (sub_nonneg.mpr hx.2) (Real.rpow_nonneg hx.1.le _)) hden.le), hpower,
      Real.rpow_add_natCast hx.1.ne' (-α) j]
    calc
      (1 - x) * (x ^ (-α) * x ^ j) / (1 - x ^ m) =
        x ^ (-α) * x ^ j * ((1 - x) / (1 - x ^ m)) := by ring
      _ ≤ x ^ (-α) * 1 * 1 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1.le hx.2) (Real.rpow_nonneg hx.1.le _)
        · exact hfactor
        · exact div_nonneg (sub_nonneg.mpr hx.2) hden.le
        · exact mul_nonneg (Real.rpow_nonneg hx.1.le _) zero_le_one
      _ = x ^ (-α) := by ring

private theorem integral_partition (m : ℕ) (hm : 0 < m) (α : ℝ) (hα₁ : α < 1) :
    (∑ s ∈ Finset.Icc 1 m,
      ∫ x in (0 : ℝ)..1, (1 - x) * x ^ ((s : ℝ) - 1 - α) / (1 - x ^ m)) =
      1 / (1 - α) := by
  have hreindex : (∑ s ∈ Finset.Icc 1 m,
      ∫ x in (0 : ℝ)..1, (1 - x) * x ^ ((s : ℝ) - 1 - α) / (1 - x ^ m)) =
      ∑ j ∈ Finset.range m,
        ∫ x in (0 : ℝ)..1, (1 - x) * x ^ ((j : ℝ) - α) / (1 - x ^ m) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ), add_sub_cancel_right]
  rw [hreindex, ← intervalIntegral.integral_finsetSum (fun j _ => residue_integrable j m hm α hα₁)]
  have hp := (ScalarCalculus.hasDerivAt_and_integral_powerLaw (-α)).2 (by linarith)
  calc
    (∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range m,
        (1 - x) * x ^ ((j : ℝ) - α) / (1 - x ^ m)) = ∫ x in (0 : ℝ)..1, x ^ (-α) := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      have hxm : x ^ m ≤ x := pow_le_of_le_one hx.1.le hx.2.le (by omega)
      have hden : 1 - x ^ m ≠ 0 := by linarith [hx.2]
      have hterms (j : ℕ) : (1 - x) * x ^ ((j : ℝ) - α) =
          x ^ (-α) * (x ^ j * (1 - x)) := by
        have he : (j : ℝ) - α = -α + j := by ring
        rw [he, Real.rpow_add_natCast hx.1.ne' (-α) j]
        ring
      dsimp only
      rw [← Finset.sum_div]
      simp_rw [hterms]
      rw [← Finset.mul_sum, ← Finset.sum_mul, geom_sum_mul_neg]
      exact mul_div_cancel_right₀ _ hden
    _ = 1 / (1 - α) := by simpa only [neg_add_eq_sub] using hp.2

private theorem residue_integral_tendsto (r m : ℕ) (hr : 2 ≤ r) (hrm : r ≤ m)
    (α ν : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) :
    Tendsto (fun n : ℕ => (shiftedFloorResidueCount n α ν r m : ℝ) / n) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, (1 - x) * x ^ ((r : ℝ) - 1 - α) / (1 - x ^ m))) := by
  simpa only [add_right_comm (r : ℝ) _ (1 : ℝ),
    tsum_alternating_inv_eq_integral r m hr hrm α hα₀ hα₁] using
    residue_series_tendsto r m hr hrm α ν hα₀ hα₁ hν₀ hν₁

private theorem residue_one_tendsto (m : ℕ) (hm : 0 < m) (α ν : ℝ)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) :
    Tendsto (fun n : ℕ => (shiftedFloorResidueCount n α ν 1 m : ℝ) / n) atTop
      (𝓝 (-α / (1 - α) + ∫ x in (0 : ℝ)..1, (1 - x) * x ^ (-α) / (1 - x ^ m))) := by
  classical
  let J : ℕ → ℝ := fun s =>
    ∫ x in (0 : ℝ)..1, (1 - x) * x ^ ((s : ℝ) - 1 - α) / (1 - x ^ m)
  have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hone : 1 ∉ Finset.Icc 2 m := by simp
  have hJ := integral_partition m hm α hα₁
  change (∑ s ∈ Finset.Icc 1 m, J s) = 1 / (1 - α) at hJ
  rw [hIcc, Finset.sum_insert hone] at hJ
  have hval : 1 - ∑ s ∈ Finset.Icc 2 m, J s =
      -α / (1 - α) + ∫ x in (0 : ℝ)..1, (1 - x) * x ^ (-α) / (1 - x ^ m) := by
    have hconst : 1 + α / (1 - α) = 1 / (1 - α) := by
      have hne : 1 - α ≠ 0 := by linarith
      field_simp
      ring
    have hJone : J 1 = ∫ x in (0 : ℝ)..1, (1 - x) * x ^ (-α) / (1 - x ^ m) := by
      simp [J]
    rw [hJone] at hJ
    rw [neg_div]
    linarith
  have hsum : Tendsto (fun n : ℕ => ∑ s ∈ Finset.Icc 2 m,
      (shiftedFloorResidueCount n α ν s m : ℝ) / n) atTop
      (𝓝 (∑ s ∈ Finset.Icc 2 m, J s)) := by
    apply tendsto_finsetSum
    intro s hs
    obtain ⟨hs₀, hs₁⟩ := Finset.mem_Icc.mp hs
    exact residue_integral_tendsto s m hs₀ hs₁ α ν hα₀ hα₁ hν₀ hν₁
  rw [← hval]
  apply ((tendsto_const_nhds (x := (1 : ℝ))).sub hsum).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcount := congrArg (fun k : ℕ => (k : ℝ)) (residue_partition n m hm α ν)
  rw [hIcc, Finset.sum_insert hone] at hcount
  push_cast at hcount
  rw [← Finset.sum_div]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  apply (eq_div_iff hn').mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hn']
  linarith

/-- **Limiting densities of the shifted floor residue counts.** Let $r$ and $m$ be natural
numbers with $1 \le r \le m$, and let $\alpha$ and $\nu$ be real numbers with $0 \le \alpha < 1$
and $0 \le \nu < 1$. For a natural number $n$ let $\mathcal N_{n,\alpha,\nu,r,m}$ be the number
of integers $k$ with $1 \le k \le n$ such that
$\lfloor (n - \nu)/k + \alpha \rfloor \equiv r \pmod m$, and for a natural number $s$ put

$$I_s = \int_0^1 \frac{(1 - x)\, x^{s - 1 - \alpha}}{1 - x^m} \, dx.$$

Then, as $n \to \infty$, $\mathcal N_{n,\alpha,\nu,r,m}/n$ tends to $-\alpha/(1 - \alpha) + I_1$
if $r = 1$ and to $I_r$ if $r \ge 2$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Corollary 38 (`jis-2024-24.2.5-cor-38`). -/
public theorem shiftedFloorResidueCount_div_tendsto (r m : ℕ)
    (hr : 1 ≤ r) (hrm : r ≤ m) (α ν : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) :
    Tendsto (fun n : ℕ => (shiftedFloorResidueCount n α ν r m : ℝ) / n) atTop
      (𝓝 (if r = 1 then
          -α / (1 - α) + ∫ x in (0 : ℝ)..1, (1 - x) * x ^ (-α) / (1 - x ^ m)
        else ∫ x in (0 : ℝ)..1, (1 - x) * x ^ ((r : ℝ) - 1 - α) / (1 - x ^ m)))
    := by
  by_cases hrone : r = 1
  · subst r
    simpa using residue_one_tendsto m (by omega) α ν hα₀ hα₁ hν₀ hν₁
  · simpa [hrone] using
      residue_integral_tendsto r m (by omega) hrm α ν hα₀ hα₁ hν₀ hν₁

end

end MetaMathlibExt
