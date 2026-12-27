/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZeckendorfOdometer
public import MathlibExt.NumberTheory.ZeckendorfNewInformationZone
public import MathlibExt.NumberTheory.ZeckendorfRenewal
public import MathlibExt.NumberTheory.ZeckendorfVariationOne
public import MathlibExt.Probability.MixingCoefficients
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.Data.Set.Density
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCondZeros
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationCountLe
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCylinder
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityTail
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerUniquelyErgodic
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerIterateBlockDigits
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerStoppingBlockOne

/-!
# Distribution of the Zeckendorf digit-sum variation for shift one

The theorem `zeckendorf_variation_density_one` gives the natural density of each variation value.
-/

namespace MetaMathlibExt

section Helpers

open Nat (fib zeckendorf)
open Filter
open scoped Topology

local notation "φ" => Real.goldenRatio
local notation "ψ" => Real.goldenConj

private abbrev Gap (a b : ℕ) := b + 2 ≤ a

local instance : IsTrans ℕ Gap := ⟨fun _ _ _ hab hbc => by unfold Gap at *; omega⟩

private lemma rep_iff {l : List ℕ} :
    l.IsZeckendorfRep ↔ l.Pairwise Gap ∧ ∀ i ∈ l, 2 ≤ i := by
  change List.IsChain Gap (l ++ [0]) ↔ _
  simp [List.isChain_iff_pairwise, List.pairwise_append, Gap]

private lemma rep_eq_of_mem_iff {l r : List ℕ} (hl : l.IsZeckendorfRep)
    (hr : r.IsZeckendorfRep) (h : ∀ i, i ∈ l ↔ i ∈ r) : l = r := by
  have hl' := (rep_iff.mp hl).1
  have hr' := (rep_iff.mp hr).1
  have hp := (List.perm_ext_iff_of_nodup (hl'.imp (by unfold Gap; omega))
    (hr'.imp (by unfold Gap; omega))).2 h
  exact hp.eq_of_pairwise (fun _ _ hab hba => by unfold Gap at *; omega) hl' hr'

private abbrev value (l : List ℕ) : ℕ := (l.map fib).sum

private def extendPrefix (t : ℕ) (l : List ℕ) (m : ℕ) : List ℕ :=
  ((zeckendorf m).map (· + t)) ++ l

private lemma extendPrefix_rep {t : ℕ} {l : List ℕ} (hl : l.IsZeckendorfRep)
    (hlt : ∀ i ∈ l, i ≤ t) (m : ℕ) : (extendPrefix t l m).IsZeckendorfRep := by
  have hm := rep_iff.mp (Nat.isZeckendorfRep_zeckendorf m)
  obtain ⟨hp, hb⟩ := rep_iff.mp hl
  rw [extendPrefix, rep_iff, List.pairwise_append, List.pairwise_map]
  refine ⟨⟨hm.1.imp (by unfold Gap; omega), hp, ?_⟩, ?_⟩
  · intro a ha b hb'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have := hm.2 i hi
    have := hlt b hb'
    unfold Gap
    omega
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      have := hm.2 i hi
      omega
    · exact hb a ha

private lemma range_extendPrefix {t : ℕ} {l : List ℕ} (hl : l.IsZeckendorfRep)
    (hlt : ∀ i ∈ l, i ≤ t) :
    Set.range (fun m => value (extendPrefix t l m)) =
      {n | ∀ i, i ≤ t + 1 → (i ∈ zeckendorf n ↔ i ∈ l)} := by
  ext n
  constructor
  · rintro ⟨m, rfl⟩ i hi
    rw [Nat.zeckendorf_sum_fib (extendPrefix_rep hl hlt m), extendPrefix, List.mem_append]
    have hm := (rep_iff.mp (Nat.isZeckendorfRep_zeckendorf m)).2
    refine or_iff_right ?_
    intro h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    have := hm j hj
    omega
  · intro hn
    let hi := (zeckendorf n).filter (fun i => decide (t + 1 < i))
    let tail := hi.map (· - t)
    have hhi {i : ℕ} : i ∈ hi ↔ i ∈ zeckendorf n ∧ t + 1 < i := by
      simp [hi]
    have hpair : hi.Pairwise Gap := (rep_iff.mp (Nat.isZeckendorfRep_zeckendorf n)).1.filter _
    have htail : tail.IsZeckendorfRep := by
      rw [rep_iff]
      refine ⟨?_, ?_⟩
      · dsimp only [tail]
        rw [List.pairwise_map]
        apply hpair.imp_of_mem
        intro a b _ hb hab
        have := (hhi.mp hb).2
        unfold Gap at *
        omega
      · intro i h
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
        have := (hhi.mp ha).2
        omega
    have hshift : tail.map (· + t) = hi := by
      dsimp only [tail]
      rw [List.map_map]
      calc
        _ = hi.map id := List.map_congr_left fun a ha => by
          have ht : t ≤ a := by have := (hhi.mp ha).2; omega
          exact Nat.sub_add_cancel ht
        _ = hi := List.map_id _
    refine ⟨value tail, ?_⟩
    have he : extendPrefix t l (value tail) = zeckendorf n := by
      apply rep_eq_of_mem_iff (extendPrefix_rep hl hlt _) (Nat.isZeckendorfRep_zeckendorf _)
      intro i
      rw [extendPrefix, Nat.zeckendorf_sum_fib htail, hshift, List.mem_append, hhi]
      by_cases h : i ≤ t + 1
      · have hm : i ∈ zeckendorf n ↔ i ∈ l := hn i h
        simp only [Nat.not_lt.mpr h, and_false, false_or, hm]
      · have hnmem : i ∉ l := fun hm => h (by have := hlt i hm; omega)
        simp [Nat.lt_of_not_ge h, hnmem]
    change value (extendPrefix t l (value tail)) = n
    rw [he]
    exact Nat.sum_zeckendorf_fib n

private lemma extendPrefix_injective {t : ℕ} {l : List ℕ} (hl : l.IsZeckendorfRep)
    (hlt : ∀ i ∈ l, i ≤ t) : Function.Injective (fun m => value (extendPrefix t l m)) := by
  intro a b h
  have he := congrArg zeckendorf h
  change zeckendorf (value (extendPrefix t l a)) =
    zeckendorf (value (extendPrefix t l b)) at he
  rw [Nat.zeckendorf_sum_fib (extendPrefix_rep hl hlt a),
    Nat.zeckendorf_sum_fib (extendPrefix_rep hl hlt b), extendPrefix, extendPrefix] at he
  have hm := List.append_cancel_right he
  have hs := congrArg (fun L : List ℕ => value (L.map (· - t))) hm
  simpa only [List.map_map, Function.comp_def, Nat.add_sub_cancel, List.map_id',
    Nat.sum_zeckendorf_fib] using hs

private lemma fib_shift_error (i t : ℕ) :
    (fib (i + t) : ℝ) - φ ^ t * fib i = (fib t : ℝ) * ψ ^ i := by
  induction t using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using Real.fib_succ_sub_goldenRatio_mul_fib i
  | more t ht ht' =>
    rw [show i + (t + 2) = (i + t) + 2 by omega, Nat.fib_add_two (n := i + t),
      Nat.fib_add_two (n := t), Nat.cast_add, Nat.cast_add, pow_add, Real.goldenRatio_sq]
    rw [pow_succ, ← Nat.add_assoc i t 1] at ht'
    linear_combination ht + ht'

-- The conjugate powers give a uniform error bound for the shifted Fibonacci sum.
private lemma extendPrefix_error {t : ℕ} {l : List ℕ} :
    ∃ C : ℝ, ∀ m : ℕ, |(value (extendPrefix t l m) : ℝ) - φ ^ t * m| ≤ C := by
  have hψ : |ψ| < 1 := by
    rw [abs_lt]
    exact ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans (by norm_num)⟩
  refine ⟨value l + (fib t : ℝ) * (1 - |ψ|)⁻¹, fun m => ?_⟩
  let z := zeckendorf m
  have hsum (r : List ℕ) :
      (value (r.map (· + t)) : ℝ) - φ ^ t * value r =
        (fib t : ℝ) * (r.map (ψ ^ ·)).sum := by
    induction r with
    | nil => simp
    | cons i r ih =>
      simp only [value, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
      linear_combination fib_shift_error i t + ih
  have hvalue : value z = m := Nat.sum_zeckendorf_fib m
  have hnd : z.Nodup := (rep_iff.mp (Nat.isZeckendorfRep_zeckendorf m)).1.imp
    (by unfold Gap; omega)
  have hbound : |(z.map (ψ ^ ·)).sum| ≤ (1 - |ψ|)⁻¹ := by
    rw [← List.sum_toFinset _ hnd]
    calc
      _ ≤ ∑ i ∈ z.toFinset, |ψ ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ z.toFinset, |ψ| ^ i := by simp only [abs_pow]
      _ ≤ (1 - |ψ|)⁻¹ := by
        rw [← tsum_geometric_of_lt_one (abs_nonneg ψ) hψ]
        exact (summable_geometric_of_lt_one (abs_nonneg ψ) hψ).sum_le_tsum _
          fun _ _ => by positivity
  have he : (value (extendPrefix t l m) : ℝ) - φ ^ t * m =
      (value l : ℝ) + (fib t : ℝ) * (z.map (ψ ^ ·)).sum := by
    change (value (z.map (· + t) ++ l) : ℝ) - φ ^ t * m = _
    simp only [value, List.map_append, List.sum_append, Nat.cast_add]
    have hz := hsum z
    rw [hvalue] at hz
    linarith only [hz]
  rw [he]
  calc
    _ ≤ |(value l : ℝ)| + |(fib t : ℝ) * (z.map (ψ ^ ·)).sum| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (value l)),
        abs_of_nonneg (Nat.cast_nonneg (fib t))]
      gcongr

-- Compare the range below each cutoff with images of two initial segments.
private lemma density_range {f : ℕ → ℕ} (hf : Function.Injective f) {a : ℝ} (ha : 0 < a)
    {C : ℝ} (hC : ∀ m : ℕ, |(f m : ℝ) - a * m| ≤ C) :
    (Set.range f).HasDensity (1 / a) := by
  rw [Set.hasDensity_nat_iff]
  have hlim (b : ℝ) :
      Tendsto (fun N : ℕ => ((N : ℝ) / a + b) / N) atTop (𝓝 (1 / a)) := by
    have hz : Tendsto (fun N : ℕ => b / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul b)
    apply Tendsto.congr' _ (by simpa only [add_zero] using tendsto_const_nhds.add hz)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-C / a)) (hlim (C / a + 1)) ?_ ?_
  · apply Eventually.of_forall
    intro N
    let k := ⌈((N : ℝ) - C) / a⌉₊
    have hsub : f '' Set.Iio k ⊆ Set.range f ∩ Set.Iio N := by
      rintro _ ⟨m, hm, rfl⟩
      refine ⟨⟨m, rfl⟩, ?_⟩
      have ht : (m : ℝ) < ((N : ℝ) - C) / a := Nat.lt_ceil.mp hm
      have h := (lt_div_iff₀ ha).mp ht
      have hb := (abs_le.mp (hC m)).2
      change f m < N
      exact_mod_cast (show (f m : ℝ) < N by linarith)
    have hc := Set.ncard_le_ncard hsub ((Set.finite_Iio N).subset Set.inter_subset_right)
    rw [Set.ncard_image_of_injective _ hf, Set.ncard_Iio_nat] at hc
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    have hceil : ((N : ℝ) - C) / a ≤ k := Nat.le_ceil _
    rw [sub_div, sub_eq_add_neg] at hceil
    rw [neg_div]
    exact hceil.trans (by exact_mod_cast hc)
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (-C)] with N hN
    let k := ⌈((N : ℝ) + C) / a⌉₊
    have hsub : Set.range f ∩ Set.Iio N ⊆ f '' Set.Iio k := by
      rintro _ ⟨⟨m, rfl⟩, hm⟩
      refine ⟨m, Nat.lt_ceil.mpr ((lt_div_iff₀ ha).mpr ?_), rfl⟩
      have ht : (f m : ℝ) < N := by exact_mod_cast hm
      have hb := (abs_le.mp (hC m)).1
      linarith
    have hc := Set.ncard_le_ncard hsub ((Set.finite_Iio k).image f)
    rw [Set.ncard_image_of_injective _ hf, Set.ncard_Iio_nat] at hc
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    have hceil : (k : ℝ) < ((N : ℝ) + C) / a + 1 := Nat.ceil_lt_add_one
      (div_nonneg (by linarith) ha.le)
    rw [add_div, add_assoc] at hceil
    exact (show (_ : ℝ) ≤ k by exact_mod_cast hc).trans hceil.le

-- The carry stops at the two zeros at indices `j` and `j + 1`.
private def carryCylinder (j : ℕ) : Set ℕ :=
  {n | ∀ i, 2 ≤ i → i ≤ j + 1 →
    (i ∈ zeckendorf n ↔ i < j ∧ i % 2 ≠ j % 2)}

private lemma carryCylinder_density (j : ℕ) :
    (carryCylinder j).HasDensity (1 / φ ^ j) := by
  let l := (List.range j).reverse.filter (fun i => decide (2 ≤ i ∧ i % 2 ≠ j % 2))
  have hl {i : ℕ} : i ∈ l ↔ i < j ∧ 2 ≤ i ∧ i % 2 ≠ j % 2 := by simp [l]
  have hlt : ∀ i ∈ l, i ≤ j := fun _ hi => (hl.mp hi).1.le
  have hrep : l.IsZeckendorfRep := by
    apply rep_iff.mpr
    refine ⟨?_, fun _ hi => (hl.mp hi).2.1⟩
    have hp : (List.range j).reverse.Pairwise (fun a b => b < a) :=
      List.pairwise_reverse.mpr List.pairwise_lt_range
    have hpl := hp.filter (fun i => decide (2 ≤ i ∧ i % 2 ≠ j % 2))
    apply hpl.imp_of_mem
    intro a b ha hb hba
    have := (hl.mp ha).2.2
    have := (hl.mp hb).2.2
    unfold Gap
    omega
  have he : Set.range (fun m => value (extendPrefix j l m)) = carryCylinder j := by
    rw [range_extendPrefix hrep hlt]
    ext n
    constructor
    · intro h i hi htop
      simpa only [hl, hi, true_and] using h i htop
    · intro h i htop
      by_cases hi : 2 ≤ i
      · simpa only [hl, hi, true_and] using h i hi htop
      · have hn := (rep_iff.mp (Nat.isZeckendorfRep_zeckendorf n)).2 i
        simp [hl, hi, show i ∉ zeckendorf n from fun hm => hi (hn hm)]
  obtain ⟨C, hC⟩ := extendPrefix_error (t := j) (l := l)
  rw [← he]
  exact density_range (extendPrefix_injective hrep hlt) (pow_pos Real.goldenRatio_pos _) hC

private lemma carry_even (k n : ℕ) : n ∈ carryCylinder (2 * k + 2) ↔
    zeckAdicOfNat n (2 * k + 3) = false ∧ zeckAdicOfNat n (2 * k + 2) = false ∧
      ∀ i, 1 ≤ i → i ≤ k →
        zeckAdicOfNat n (2 * i + 1) = true ∧ zeckAdicOfNat n (2 * i) = false := by
  simp only [zeckAdicOfNat, decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨?_, ?_, fun i hi hik => ⟨?_, ?_⟩⟩
    · rw [h _ (by omega) (by omega)]
      omega
    · rw [h _ (by omega) (by omega)]
      omega
    · rw [h _ (by omega) (by omega)]
      omega
    · rw [h _ (by omega) (by omega)]
      omega
  · rintro ⟨ha, hb, hc⟩ i hi htop
    by_cases he : i = 2 * k + 2
    · subst i
      simp [hb]
    by_cases he : i = 2 * k + 3
    · subst i
      simp [ha]
    obtain ⟨hodd, heven⟩ := hc (i / 2) (by omega) (by omega)
    by_cases hpar : i % 2 = 0
    · rw [show i = 2 * (i / 2) by omega]
      exact iff_of_false heven (by omega)
    · rw [show i = 2 * (i / 2) + 1 by omega]
      exact iff_of_true hodd (by omega)

private lemma carry_odd (k n : ℕ) : n ∈ carryCylinder (2 * k + 3) ↔
    zeckAdicOfNat n (2 * k + 4) = false ∧ zeckAdicOfNat n (2 * k + 3) = false ∧
      zeckAdicOfNat n (2 * k + 2) = true ∧ ∀ i, 1 ≤ i → i ≤ k →
        zeckAdicOfNat n (2 * i + 1) = false ∧ zeckAdicOfNat n (2 * i) = true := by
  simp only [zeckAdicOfNat, decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, fun i hi hik => ⟨?_, ?_⟩⟩ <;>
      (rw [h _ (by omega) (by omega)]; omega)
  · rintro ⟨ha, hb, hc, hd⟩ i hi htop
    by_cases he : i = 2 * k + 2
    · subst i
      exact iff_of_true hc (by omega)
    by_cases he : i = 2 * k + 3
    · subst i
      simp [hb]
    by_cases he : i = 2 * k + 4
    · subst i
      simp [ha]
    obtain ⟨hodd, heven⟩ := hd (i / 2) (by omega) (by omega)
    by_cases hpar : i % 2 = 0
    · rw [show i = 2 * (i / 2) by omega]
      exact iff_of_true heven (by omega)
    · rw [show i = 2 * (i / 2) + 1 by omega]
      exact iff_of_false hodd (by omega)

private abbrev variation (n : ℕ) : ℤ := ((zeckendorf (n + 1)).length : ℤ) - (zeckendorf n).length

private lemma variation_even {k n : ℕ} (h : n ∈ carryCylinder (2 * k + 2)) :
    variation n = 1 - k := by
  obtain ⟨h₁, h₂, h₃⟩ := (carry_even k n).mp h
  simpa only [zeckAdicVariation_zeckAdicOfNat] using
    (zeckAdicVariation_one_of_mem_cylinder_even (zeckAdicOfNat_mem_zeckAdic n) h₁ h₂ h₃).1

private lemma variation_odd {k n : ℕ} (h : n ∈ carryCylinder (2 * k + 3)) :
    variation n = -k := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (carry_odd k n).mp h
  simpa only [zeckAdicVariation_zeckAdicOfNat] using
    (zeckAdicVariation_one_of_mem_cylinder_odd (zeckAdicOfNat_mem_zeckAdic n) h₁ h₂ h₃ h₄).1

private lemma carry_exists (n : ℕ) :
    ∃ k, n ∈ carryCylinder (2 * k + 2) ∨ n ∈ carryCylinder (2 * k + 3) := by
  have he : ∃ d, ∀ᶠ k in atTop, zeckAdicTruncVariation 1 k (zeckAdicOfNat n) = d := by
    have hb (i : ℕ) (hi : n + 2 ≤ i) : zeckAdicOfNat n i = false := by
      apply decide_eq_false_iff_not.mpr
      intro hm
      have hf := List.le_sum_of_mem (List.mem_map_of_mem (f := fib) hm)
      rw [Nat.sum_zeckendorf_fib] at hf
      have := Nat.le_fib_add_one i
      omega
    let j := n + 2
    have hstop : 2 ≤ j ∧ zeckAdicOfNat n j = false ∧ zeckAdicOfNat n (j + 1) = false :=
      ⟨by omega, hb _ le_rfl, hb _ (by omega)⟩
    refine ⟨zeckAdicTruncVariation 1 j (zeckAdicOfNat n), eventually_atTop.mpr ⟨j, ?_⟩⟩
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have ht : zeckOdometer (zeckAdicOfNat n) (k + 1) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        rcases zeckOdometer_apply_eq_true_iff.mp h with ⟨_, hmin⟩ | ⟨h', _⟩
        · exact hmin j (by omega) hstop
        · rw [hb _ (by omega)] at h'
          contradiction
      simpa only [Function.iterate_one, ht, hb (k + 1) (by omega), add_sub_cancel_right, ih] using
        zeckAdicTruncVariation_succ 1 (zeckAdicOfNat n) (k := k) (by have := hstop.1; omega)
  obtain ⟨k, h | h⟩ := (zeckAdicVariation_one_exists_iff (zeckAdicOfNat_mem_zeckAdic n)).mp he
  · exact ⟨k, Or.inl ((carry_even k n).mpr h)⟩
  · exact ⟨k, Or.inr ((carry_odd k n).mpr h)⟩

private lemma density_union {s t : Set ℕ} {a b : ℝ} (hst : Disjoint s t)
    (hs : s.HasDensity a) (ht : t.HasDensity b) : (s ∪ t).HasDensity (a + b) := by
  rw [Set.hasDensity_nat_iff] at hs ht ⊢
  apply Tendsto.congr' _ (hs.add ht)
  apply Eventually.of_forall
  intro N
  dsimp only
  rw [Set.union_inter_distrib_right, Set.ncard_union_eq
    (hst.mono Set.inter_subset_left Set.inter_subset_left)
    ((Set.finite_Iio N).subset Set.inter_subset_right)
    ((Set.finite_Iio N).subset Set.inter_subset_right), Nat.cast_add, add_div]

private lemma density_variation_nonpos (m : ℕ) :
    {n | variation n = -(m : ℤ)}.HasDensity (1 / φ ^ (2 * m + 2)) := by
  have he : {n | variation n = -(m : ℤ)} =
      carryCylinder (2 * (m + 1) + 2) ∪ carryCylinder (2 * m + 3) := by
    ext n
    change (variation n = -(m : ℤ)) ↔
      n ∈ carryCylinder (2 * (m + 1) + 2) ∨ n ∈ carryCylinder (2 * m + 3)
    constructor
    · intro hd
      obtain ⟨k, hk | hk⟩ := carry_exists n
      · have := variation_even hk
        have : k = m + 1 := by omega
        exact Or.inl (this ▸ hk)
      · have := variation_odd hk
        have : k = m := by omega
        exact Or.inr (this ▸ hk)
    · rintro (h | h)
      · have := variation_even h
        omega
      · exact variation_odd h
  have hdis : Disjoint (carryCylinder (2 * (m + 1) + 2)) (carryCylinder (2 * m + 3)) := by
    apply Set.disjoint_left.mpr
    intro n hn hn'
    have h := hn 2 (by omega) (by omega)
    have h' := hn' 2 (by omega) (by omega)
    exact (fun hm => (h.mp hm).2 (by omega)) (h'.mpr ⟨by omega, by omega⟩)
  rw [he]
  have h := density_union hdis (carryCylinder_density _)
    (carryCylinder_density _)
  convert h using 1
  rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega,
    show 2 * m + 3 = (2 * m + 2) + 1 by omega, pow_add φ (2 * m + 2) 2,
    pow_add φ (2 * m + 2) 1, pow_one]
  have hφ : 1 / φ ^ (2 : ℕ) + 1 / φ = 1 := by
    have hsq := Real.goldenRatio_sq
    have hp := Real.goldenRatio_ne_zero
    generalize φ = x at hsq hp ⊢
    field_simp
    nlinarith only [hsq]
  calc
    _ = (1 / φ ^ (2 * m + 2)) * (1 / φ ^ (2 : ℕ) + 1 / φ) := by rw [hφ, mul_one]
    _ = _ := by rw [mul_add, one_div_mul_one_div, one_div_mul_one_div]

end Helpers

@[expose] public section

/-- **Distribution of the Zeckendorf digit-sum variation for shift one.** For $n \in \mathbb{N}$
let $s(n)$ be the number of terms in the Zeckendorf representation of $n$, and let $\varphi$ be the
golden ratio. For every $d \in \mathbb{Z}$ the set $\{n \in \mathbb{N} : s(n + 1) - s(n) = d\}$
has natural density $0$ if $d \ge 2$, $1/\varphi^2$ if $d = 1$, and $1/\varphi^{2 - 2d}$ if
$d \le 0$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 39 (`jis-2024-24.3.2-prop-39`). -/
public theorem zeckendorf_variation_density_one (d : ℤ) :
    Set.HasDensity
        {n : ℕ | ((Nat.zeckendorf (n + 1)).length : ℤ) - (Nat.zeckendorf n).length = d}
        (if 2 ≤ d then 0 else if d = 1 then 1 / Real.goldenRatio ^ 2
          else 1 / Real.goldenRatio ^ (2 - 2 * d))
    := by
  change Set.HasDensity {n | variation n = d} _
  split_ifs with hd hd'
  · have he : {n | variation n = d} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro n hn
      change variation n = d at hn
      obtain ⟨k, hk | hk⟩ := carry_exists n
      · have := variation_even hk
        omega
      · have := variation_odd hk
        omega
    rw [he]
    exact Set.HasDensity.empty
  · subst d
    have he : {n | variation n = 1} = carryCylinder 2 := by
      ext n
      change variation n = 1 ↔ n ∈ carryCylinder 2
      constructor
      · intro hn
        obtain ⟨k, hk | hk⟩ := carry_exists n
        · have := variation_even hk
          obtain rfl : k = 0 := by omega
          exact hk
        · have := variation_odd hk
          omega
      · exact fun h => by simpa using (variation_even (k := 0) h)
    rw [he]
    exact carryCylinder_density 2
  · let m := (-d).toNat
    have hm : d = -(m : ℤ) := by dsimp [m]; omega
    have hp : 2 - 2 * d = ((2 * m + 2 : ℕ) : ℤ) := by push_cast; omega
    rw [hp, zpow_natCast, hm]
    exact density_variation_nonpos m

end

end MetaMathlibExt
