/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MathlibExt.NumberTheory.SplitThueRecurrenceSplitThueRecurrenceRootsGrowth

import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Determinants of logarithms in a split Thue family

This module proves `MetaMathlibExt.splitThue_recurrence_logUnitDet_asymptotic`.
-/

namespace MetaMathlibExt

open MetaMathlibExt.SplitThueRecurrence (pos_gamma_of_mem order_of_pair_eq gamma_ne_of_pair_ne
  tendsto_G_div_pow tendsto_pair_div_pow tendsto_delta_div_pow exp_lower_of_tendsto)

@[expose] public section

section Helpers

private theorem exp_upper_of_tendsto {q : ℕ → ℤ} {u L : ℂ} (hu : u ≠ 0)
    (h : Filter.Tendsto (fun n => (q n : ℂ) / u ^ n) Filter.atTop (nhds L)) :
    ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, |(q n : ℝ)| ≤ C * ‖u‖ ^ n := by
  have hnorm := h.norm
  have hbound := hnorm.eventually_lt_const (show ‖L‖ < ‖L‖ + 1 by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbound
  refine ⟨‖L‖ + 1, by positivity, N, fun n hn => ?_⟩
  have hupos : 0 < ‖u‖ ^ n := pow_pos (norm_pos_iff.mpr hu) n
  have hb := hN n hn
  rw [norm_div, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real,
    Real.norm_eq_abs] at hb
  exact ((div_lt_iff₀ hupos).mp hb).le

private theorem log_div_tendsto_of_exp_bounds {f : ℕ → ℝ} {b c C : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hC : 0 < C)
    (hlo : ∀ᶠ n in Filter.atTop, c * b ^ n ≤ |f n|)
    (hhi : ∀ᶠ n in Filter.atTop, |f n| ≤ C * b ^ n) :
    Filter.Tendsto (fun n => Real.log (f n) / (n : ℝ)) Filter.atTop
      (nhds (Real.log b)) := by
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hcl : Filter.Tendsto (fun n : ℕ => Real.log c / (n : ℝ) + Real.log b)
      Filter.atTop (nhds (Real.log b)) := by
    simpa using (tendsto_const_nhds.div_atTop ht).add_const (Real.log b)
  have hCu : Filter.Tendsto (fun n : ℕ => Real.log C / (n : ℝ) + Real.log b)
      Filter.atTop (nhds (Real.log b)) := by
    simpa using (tendsto_const_nhds.div_atTop ht).add_const (Real.log b)
  have he : ∀ᶠ n : ℕ in Filter.atTop, 0 < (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    exact_mod_cast hn
  apply hcl.squeeze' hCu
  · filter_upwards [hlo, he] with n hn hnpos
    have hlog := Real.log_le_log (mul_pos hc (pow_pos hb n)) hn
    rw [Real.log_mul hc.ne' (pow_ne_zero n hb.ne'), Real.log_pow,
      Real.log_abs] at hlog
    have hd := (div_le_div_iff_of_pos_right hnpos).mpr hlog
    have heq : (Real.log c + (n : ℝ) * Real.log b) / (n : ℝ)
        = Real.log c / (n : ℝ) + Real.log b := by
      field_simp
    rwa [heq] at hd
  · filter_upwards [hlo, hhi, he] with n hnlo hnhi hnpos
    have hfn : 0 < |f n| := lt_of_lt_of_le (mul_pos hc (pow_pos hb n)) hnlo
    have hlog := Real.log_le_log hfn hnhi
    rw [Real.log_mul hC.ne' (pow_ne_zero n hb.ne'), Real.log_pow,
      Real.log_abs] at hlog
    have hd := (div_le_div_iff_of_pos_right hnpos).mpr hlog
    have heq : (Real.log C + (n : ℝ) * Real.log b) / (n : ℝ)
        = Real.log C / (n : ℝ) + Real.log b := by
      field_simp
    rwa [heq] at hd

private theorem log_diagonal_eq {d n i : ℕ} {G : ℕ → ℕ → ℤ} {α : ℕ → ℕ → ℝ}
    (hi : i ∈ Finset.Icc 1 d)
    (hprod : ∏ j ∈ Finset.Icc 1 d, (α n i - G j n) = 1) :
    Real.log (α n i - G i n) =
      -∑ j ∈ (Finset.Icc 1 d).erase i, Real.log (α n i - G j n) := by
  have hne : ∀ j ∈ Finset.Icc 1 d, α n i - (G j n : ℝ) ≠ 0 := by
    have hp : (∏ j ∈ Finset.Icc 1 d, (α n i - (G j n : ℝ))) ≠ 0 := by
      rw [hprod]
      norm_num
    exact Finset.prod_ne_zero_iff.mp hp
  have hl := Real.log_prod hne
  rw [hprod, Real.log_one, ← Finset.add_sum_erase _ _ hi] at hl
  linarith

private theorem det_bounds_of_normalized_limit {k : ℕ} {B : ℕ → Matrix (Fin k) (Fin k) ℝ}
    {A : Matrix (Fin k) (Fin k) ℝ}
    (hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • B n) Filter.atTop (nhds A))
    (hdet : A.det ≠ 0) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N : ℕ, ∀ n ≥ N,
      c₁ * (n : ℝ) ^ k ≤ |(B n).det| ∧ |(B n).det| ≤ c₂ * (n : ℝ) ^ k := by
  have ht := (((continuous_id.matrix_det).tendsto A).comp hlim).abs
  have hp : 0 < |A.det| := abs_pos.mpr hdet
  have hlo := ht.eventually_const_lt (half_lt_self hp)
  have hhi := ht.eventually_lt_const (show |A.det| < |A.det| + 1 by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlo.and hhi)
  refine ⟨|A.det| / 2, by positivity, |A.det| + 1, by positivity, max N 1, ?_⟩
  intro n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hl, hu⟩ := hN n (by omega)
  change |A.det| / 2 < |((n : ℝ)⁻¹ • B n).det| at hl
  change |((n : ℝ)⁻¹ • B n).det| < |A.det| + 1 at hu
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_inv,
    abs_of_pos hnpos, inv_pow] at hl hu
  have heq : ((n : ℝ) ^ k)⁻¹ * |(B n).det| = |(B n).det| / (n : ℝ) ^ k := by
    rw [div_eq_mul_inv, mul_comm]
  rw [heq] at hl hu
  exact ⟨((lt_div_iff₀ (pow_pos hnpos k)).mp hl).le,
    ((div_lt_iff₀ (pow_pos hnpos k)).mp hu).le⟩

private theorem log_offset_div_tendsto {G : ℕ → ℕ → ℤ} {α : ℕ → ℕ → ℝ}
    {i j : ℕ} {u L : ℂ} {c₀ : ℝ}
    (hu : u ≠ 0) (hL : L ≠ 0) (hc₀ : 0 < c₀)
    (h : Filter.Tendsto (fun n => ((G i n - G j n : ℤ) : ℂ) / u ^ n)
      Filter.atTop (nhds L))
    (hoff : ∀ᶠ n in Filter.atTop, |α n i - G i n| < 1 / 2)
    (hlo : ∀ᶠ n in Filter.atTop, c₀ * ‖u‖ ^ n ≤ |α n i - G j n|) :
    Filter.Tendsto (fun n => Real.log (α n i - G j n) / (n : ℝ))
      Filter.atTop (nhds (Real.log ‖u‖)) := by
  obtain ⟨-, hbase⟩ := exp_lower_of_tendsto hu hL h
  obtain ⟨C, hC, N, hN⟩ := exp_upper_of_tendsto hu h
  apply log_div_tendsto_of_exp_bounds (norm_pos_iff.mpr hu) hc₀
    (show 0 < C + 1 / 2 by linarith) hlo
  filter_upwards [hoff, Filter.eventually_ge_atTop N] with n hn hnN
  have htri : |α n i - (G j n : ℝ)| ≤
      |α n i - (G i n : ℝ)| + |((G i n - G j n : ℤ) : ℝ)| := by
    have heq : α n i - (G j n : ℝ) =
        (α n i - (G i n : ℝ)) + ((G i n - G j n : ℤ) : ℝ) := by
      push_cast
      ring
    rw [heq]
    exact abs_add_le _ _
  have hpow : (1 : ℝ) ≤ ‖u‖ ^ n := one_le_pow₀ hbase
  have hb := hN n hnN
  nlinarith

/-- The exponential rate of a distance between two different labelled centres. -/
private noncomputable def pair_base (d : ℕ) (γ : ℕ → ℝ) (δ : ℕ → ℂ) (i j : ℕ) : ℝ :=
  if ({i, j} : Finset ℕ) = {d - 1, d} then ‖δ d‖ else max (γ i) (γ j)

private theorem pair_base_comm (d : ℕ) (γ : ℕ → ℝ) (δ : ℕ → ℂ) (i j : ℕ) :
    pair_base d γ δ i j = pair_base d γ δ j i := by
  simp only [pair_base, Finset.pair_comm, max_comm]

private theorem pair_base_top {d : ℕ} {γ : ℕ → ℝ} {δ : ℕ → ℂ}
    (hd : 3 ≤ d) (hmono : StrictMonoOn γ (Set.Icc 1 (d - 1)))
    (hγeq : γ (d - 1) = γ d) {i j : ℕ}
    (hi : i ∈ Finset.Icc 1 (d - 2)) (hj : j = d - 1 ∨ j = d) :
    pair_base d γ δ i j = γ d := by
  have hi' := Finset.mem_Icc.mp hi
  have hp : ({i, j} : Finset ℕ) ≠ {d - 1, d} := by
    intro heq
    rcases order_of_pair_eq heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hle : γ i ≤ γ (d - 1) := hmono.monotoneOn
    ⟨hi'.1, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)
  have hjγ : γ j = γ d := by
    rcases hj with rfl | rfl
    · exact hγeq
    · rfl
  rw [pair_base, ite_eq_right hp, hjγ, max_eq_right]
  rwa [hγeq] at hle

private theorem family_bases_ge_one {d : ℕ} {G : ℕ → ℕ → ℤ}
    {γ : ℕ → ℝ} {δ : ℕ → ℂ} (hF : IsSplitThueRecurrenceFamily d G γ δ)
    (hγ₁ : 0 < γ 1) : (∀ i ∈ Finset.Icc 1 d, 1 ≤ γ i) ∧ 1 ≤ ‖δ d‖ := by
  obtain ⟨hd, R, c, hG, hdom, -, hmono, hγeq, hceq, hδ, hδlt, -, -⟩ := hF
  have hpos := fun i hi => pos_gamma_of_mem hγ₁ hmono hγeq hd (i := i) hi
  constructor
  · intro i hi
    have ht := tendsto_G_div_pow hG hdom hi (hpos i hi)
    have hL : c i (γ i) ≠ 0 := (hG i hi).1 _ (hdom i hi).1
    have hu : (γ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos i hi).ne'
    have hb := (exp_lower_of_tendsto hu hL ht).2
    rwa [Complex.norm_of_nonneg (hpos i hi).le] at hb
  · obtain ⟨L, hL, ht⟩ := tendsto_delta_div_pow hG hdom hd hγeq hceq hδ hδlt
    have hu : δ d ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hδlt)
    exact (exp_lower_of_tendsto hu hL ht).2

private theorem log_offdiag_limits {d : ℕ} {G : ℕ → ℕ → ℤ}
    {γ : ℕ → ℝ} {δ : ℕ → ℂ} (hF : IsSplitThueRecurrenceFamily d G γ δ)
    (hγ₁ : 0 < γ 1) (α : ℕ → ℕ → ℝ)
    (hα : ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 d,
      ∏ k ∈ Finset.Icc 1 d, (α n i - G k n) = 1 ∧ |α n i - G i n| < 1 / 2) :
    ∀ i ∈ Finset.Icc 1 d, ∀ j ∈ Finset.Icc 1 d, i ≠ j →
      Filter.Tendsto (fun n => Real.log (α n i - G j n) / (n : ℝ))
        Filter.atTop (nhds (Real.log (pair_base d γ δ i j))) := by
  obtain ⟨c₀, hc₀, N₀, hN₀⟩ := splitThue_recurrence_roots_growth hF hγ₁ α hα
  obtain ⟨Nα, hNα⟩ := hα
  obtain ⟨hd, R, c, hG, hdom, -, hmono, hγeq, hceq, hδ, hδlt, -, -⟩ := hF
  intro i hi j hj hij
  have hoff : ∀ᶠ n in Filter.atTop, |α n i - G i n| < 1 / 2 := by
    filter_upwards [Filter.eventually_ge_atTop Nα] with n hn
    exact (hNα n hn i hi).2
  by_cases hp : ({i, j} : Finset ℕ) = {d - 1, d}
  · have hlo : ∀ᶠ n in Filter.atTop, c₀ * ‖δ d‖ ^ n ≤ |α n i - G j n| := by
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      exact ((hN₀ n hn i hi).2 j hj hij.symm).1 hp |>.2
    obtain ⟨L, hL, ht⟩ := tendsto_delta_div_pow hG hdom hd hγeq hceq hδ hδlt
    have hu : δ d ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hδlt)
    rw [pair_base, ite_eq_left hp]
    rcases order_of_pair_eq hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hoff
      rw [h1, h2] at hlo ⊢
      exact log_offset_div_tendsto hu hL hc₀ ht hoff hlo
    · rw [h1] at hoff
      rw [h1, h2] at hlo ⊢
      have ht' : Filter.Tendsto
          (fun n => ((G d n - G (d - 1) n : ℤ) : ℂ) / δ d ^ n)
          Filter.atTop (nhds (-L)) := by
        convert ht.neg using 1
        ext n
        push_cast
        rw [← neg_div, neg_sub]
      exact log_offset_div_tendsto hu (neg_ne_zero.mpr hL) hc₀ ht' hoff hlo
  · have hpi := pos_gamma_of_mem hγ₁ hmono hγeq hd hi
    have hpj := pos_gamma_of_mem hγ₁ hmono hγeq hd hj
    have hne := gamma_ne_of_pair_ne hmono hγeq hd hi hj hij hp
    obtain ⟨L, hL, ht⟩ := tendsto_pair_div_pow hG hdom hi hj hpi hpj hne
    have hM : 0 < max (γ i) (γ j) := lt_max_iff.mpr (Or.inl hpi)
    have hu : ((max (γ i) (γ j) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
    have hlo : ∀ᶠ n in Filter.atTop,
        c₀ * ‖((max (γ i) (γ j) : ℝ) : ℂ)‖ ^ n ≤ |α n i - G j n| := by
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      rw [Complex.norm_of_nonneg hM.le]
      exact ((hN₀ n hn i hi).2 j hj hij.symm).2 hp |>.2
    have hh := log_offset_div_tendsto hu hL hc₀ ht hoff hlo
    simpa only [pair_base, ite_eq_right hp, Complex.norm_of_nonneg hM.le] using hh

private theorem sum_minor_add_le {d k : ℕ} (hkd : k ≤ d - 1)
    (a : Fin k) (w : ℕ → ℝ)
    (hw : ∀ j ∈ (Finset.Icc 1 d).erase ((a : ℕ) + 1), 0 ≤ w j) :
    (∑ b ∈ Finset.univ.erase a, w ((b : ℕ) + 1)) + w d ≤
      ∑ j ∈ (Finset.Icc 1 d).erase ((a : ℕ) + 1), w j := by
  classical
  have ha := a.isLt
  let e : Fin k → ℕ := fun b => (b : ℕ) + 1
  have he : Function.Injective e := by
    intro b c hbc
    apply Fin.ext
    dsimp [e] at hbc
    omega
  have hsub : (Finset.univ.erase a).image e ⊆
      ((Finset.Icc 1 d).erase ((a : ℕ) + 1)).erase d := by
    intro j hj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    have hba : b ≠ a := Finset.ne_of_mem_erase hb
    have hval : (b : ℕ) + 1 ≠ (a : ℕ) + 1 := by
      intro h
      apply hba
      apply Fin.ext
      omega
    simp only [Finset.mem_erase, Finset.mem_Icc, e]
    exact ⟨by omega, hval, by omega, by omega⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j hj _ => hw j (Finset.mem_of_mem_erase hj))
  rw [Finset.sum_image (fun b _ c _ h => he h)] at hs
  have hdmem : d ∈ (Finset.Icc 1 d).erase ((a : ℕ) + 1) := by
    simp only [Finset.mem_erase, Finset.mem_Icc]
    exact ⟨by omega, by omega, le_rfl⟩
  have heq := Finset.sum_erase_add ((Finset.Icc 1 d).erase ((a : ℕ) + 1)) w hdmem
  dsimp only [e] at hs
  linarith

private theorem laplacian_minor_det_ne_zero {d k : ℕ} (hd : 3 ≤ d)
    (hk : 1 ≤ k) (hkd : k ≤ d - 1) (w : ℕ → ℕ → ℝ)
    (hw : ∀ i ∈ Finset.Icc 1 d, ∀ j ∈ Finset.Icc 1 d, i ≠ j → 0 ≤ w i j)
    (hwd : ∀ i ∈ Finset.Icc 1 (d - 2), 0 < w i d)
    (hweq : ∀ i ∈ Finset.Icc 1 (d - 2), w i (d - 1) = w i d)
    (hwlast : 0 < w (d - 1) 1) :
    (Matrix.of fun a b : Fin k => if a = b then
      -∑ j ∈ (Finset.Icc 1 d).erase ((a : ℕ) + 1), w ((a : ℕ) + 1) j
      else w ((a : ℕ) + 1) ((b : ℕ) + 1)).det ≠ 0 := by
  classical
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b => if a = b then
    -∑ j ∈ (Finset.Icc 1 d).erase ((a : ℕ) + 1), w ((a : ℕ) + 1) j
    else w ((a : ℕ) + 1) ((b : ℕ) + 1)
  let v : Fin k → ℝ := fun b => if (b : ℕ) + 1 = d - 1 then 3 / 2 else 1
  have hv : ∀ b : Fin k, 0 < v b := by
    intro b
    dsimp [v]
    split <;> norm_num
  have hdom : ∀ a : Fin k, ∑ b ∈ Finset.univ.erase a,
      ‖(A * Matrix.diagonal v) a b‖ < ‖(A * Matrix.diagonal v) a a‖ := by
    intro a
    let i : ℕ := (a : ℕ) + 1
    have hi : i ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum0 : 0 ≤ ∑ j ∈ (Finset.Icc 1 d).erase i, w i j :=
      Finset.sum_nonneg (fun j hj => hw i hi j (Finset.mem_of_mem_erase hj)
        (Finset.ne_of_mem_erase hj).symm)
    have hminor := sum_minor_add_le hkd a (w i)
      (fun j hj => hw i hi j (Finset.mem_of_mem_erase hj)
        (Finset.ne_of_mem_erase hj).symm)
    have hoff : ∀ b ∈ Finset.univ.erase a,
        ‖(A * Matrix.diagonal v) a b‖ = w i ((b : ℕ) + 1) * v b := by
      intro b hb
      have hba : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      have hbmem : (b : ℕ) + 1 ∈ Finset.Icc 1 d :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hab : i ≠ (b : ℕ) + 1 := by
        intro h
        apply hba
        apply Fin.ext
        dsimp [i] at h
        omega
      rw [Matrix.mul_diagonal]
      dsimp [A]
      rw [ite_eq_right hba, abs_of_nonneg
        (mul_nonneg (hw i hi _ hbmem hab) (hv b).le)]
    have hdiag : ‖(A * Matrix.diagonal v) a a‖ =
        (∑ j ∈ (Finset.Icc 1 d).erase i, w i j) * v a := by
      rw [Matrix.mul_diagonal]
      dsimp [A]
      rw [ite_eq_left rfl, abs_mul, abs_neg,
        abs_of_nonneg hsum0, abs_of_pos (hv a)]
    rw [hdiag, Finset.sum_congr rfl hoff]
    by_cases hilast : i = d - 1
    · have hva : v a = 3 / 2 := ite_eq_left hilast
      have hother : ∀ b ∈ Finset.univ.erase a, v b = 1 := by
        intro b hb
        apply ite_eq_right
        intro hbval
        have hba := Finset.ne_of_mem_erase hb
        apply hba
        apply Fin.ext
        dsimp [i] at hilast
        omega
      have hsumpos : 0 < ∑ j ∈ (Finset.Icc 1 d).erase i, w i j := by
        have h1mem : 1 ∈ (Finset.Icc 1 d).erase i := by
          simp only [Finset.mem_erase, Finset.mem_Icc]
          exact ⟨by omega, le_rfl, by omega⟩
        have hle := Finset.single_le_sum
          (fun j hj => hw i hi j (Finset.mem_of_mem_erase hj)
            (Finset.ne_of_mem_erase hj).symm) h1mem
        have hpos : 0 < w i 1 := by simpa [hilast] using hwlast
        exact lt_of_lt_of_le hpos hle
      have hwd0 : 0 ≤ w i d := hw i hi d (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        (by omega)
      simp only [hva]
      have hsum : (∑ b ∈ Finset.univ.erase a, w i ((b : ℕ) + 1) * v b) =
          ∑ b ∈ Finset.univ.erase a, w i ((b : ℕ) + 1) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [hother b hb, mul_one]
      rw [hsum]
      linarith
    · have hi2 : i ∈ Finset.Icc 1 (d - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hva : v a = 1 := ite_eq_right hilast
      rw [hva, mul_one]
      have hcorrection : (∑ b ∈ Finset.univ.erase a,
          w i ((b : ℕ) + 1) * v b) ≤
          (∑ b ∈ Finset.univ.erase a, w i ((b : ℕ) + 1)) + w i (d - 1) / 2 := by
        by_cases hklast : k = d - 1
        · let t : Fin k := ⟨d - 2, by omega⟩
          have htval : (t : ℕ) + 1 = d - 1 := by dsimp [t]; omega
          have hta : t ≠ a := by
            intro h
            have htval' := htval
            rw [h] at htval'
            exact hilast htval'
          have htm : t ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hta, Finset.mem_univ _⟩
          have heq : ∀ b : Fin k, w i ((b : ℕ) + 1) * v b =
              w i ((b : ℕ) + 1) + if b = t then w i (d - 1) / 2 else 0 := by
            intro b
            by_cases hbt : b = t
            · subst b
              simp [v, htval]
              ring
            · have hbval : (b : ℕ) + 1 ≠ d - 1 := by
                intro h
                apply hbt
                apply Fin.ext
                have ht := htval
                omega
              simp [v, hbval, hbt]
          simp only [Finset.sum_congr rfl (fun b _ => heq b), Finset.sum_add_distrib,
            Finset.sum_ite_eq', htm, ite_true]
          exact le_rfl
        · have hvone : ∀ b : Fin k, v b = 1 := by
            intro b
            apply ite_eq_right
            have hb := b.isLt
            omega
          have hwlast0 : 0 ≤ w i (d - 1) :=
            hw i hi (d - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hilast
          simp only [hvone, mul_one]
          linarith
      rw [hweq i hi2] at hcorrection
      have hpos := hwd i hi2
      linarith
  have hdet := det_ne_zero_of_sum_row_lt_diag hdom
  intro hzero
  apply hdet
  rw [Matrix.det_mul, hzero, zero_mul]

end Helpers

/-- **Determinants of logarithms in a split Thue family.** Let $(d, G, \gamma, \delta)$ be a
split Thue recurrence family with $\gamma_1 > 0$. Let $\alpha_i(n)$ ($i, n \in \mathbb{N}$) be
reals for which there is $N$ such that for all $n \ge N$ and $1 \le i \le d$,
$\prod_{l=1}^{d} (\alpha_i(n) - G_l(n)) = 1$ and $|\alpha_i(n) - G_i(n)| < 1/2$, and let
$1 \le k \le d - 1$. Let $B_k(n)$ be the $k \times k$ matrix with entries
$\log |\alpha_i(n) - G_j(n)|$ for $1 \le i, j \le k$, where $\log 0 = 0$. Then there are
$c_1 > 0$, $c_2 > 0$ and $N'$ such that $c_1 n^k \le |\det B_k(n)| \le c_2 n^k$ for all
$n \ge N'$.

Source: Tobias Hilgart, *On Split Families of Thue Equations with Linear Recurrence Sequences as
Factors*, INTEGERS 25 (2025), Article A35, Lemma 3 (`integers-2025-A35-lem-3`). `Real.log` is the
logarithm of the
absolute value; `Θ` is the paper's two-sided bound `c₁ n ^ k ≤ |det B_k| ≤ c₂ n ^ k` for
large `n`. -/
public theorem splitThue_recurrence_logUnitDet_asymptotic {d : ℕ} {G : ℕ → ℕ → ℤ}
    {γ : ℕ → ℝ} {δ : ℕ → ℂ} (hF : IsSplitThueRecurrenceFamily d G γ δ)
    (hγ₁ : 0 < γ 1)
    (α : ℕ → ℕ → ℝ) (hα : ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 d,
      ∏ k ∈ Finset.Icc 1 d, (α n i - G k n) = 1 ∧ |α n i - G i n| < 1 / 2)
    (k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d - 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N : ℕ, ∀ n ≥ N,
      c₁ * (n : ℝ) ^ k ≤
          |(Matrix.of fun a b : Fin k => Real.log (α n ((a : ℕ) + 1) - G ((b : ℕ) + 1) n)).det| ∧
        |(Matrix.of fun a b : Fin k => Real.log (α n ((a : ℕ) + 1) - G ((b : ℕ) + 1) n)).det| ≤
          c₂ * (n : ℝ) ^ k
    := by
  classical
  have hlog := log_offdiag_limits hF hγ₁ α hα
  obtain ⟨hγge, hδge⟩ := family_bases_ge_one hF hγ₁
  obtain ⟨hd, _, _, _, _, _, hmono, hγeq, _, _, _, _, _⟩ := hF
  let w : ℕ → ℕ → ℝ := fun i j => Real.log (pair_base d γ δ i j)
  let B : ℕ → Matrix (Fin k) (Fin k) ℝ := fun n =>
    Matrix.of fun a b => Real.log (α n ((a : ℕ) + 1) - G ((b : ℕ) + 1) n)
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b => if a = b then
    -∑ j ∈ (Finset.Icc 1 d).erase ((a : ℕ) + 1), w ((a : ℕ) + 1) j
    else w ((a : ℕ) + 1) ((b : ℕ) + 1)
  have hw : ∀ i ∈ Finset.Icc 1 d, ∀ j ∈ Finset.Icc 1 d, i ≠ j → 0 ≤ w i j := by
    intro i hi j _ _
    apply Real.log_nonneg
    dsimp [pair_base]
    split
    · exact hδge
    · exact le_trans (hγge i hi) (le_max_left _ _)
  have hγd : 1 < γ d := by
    have h1 : (1 : ℕ) ∈ Set.Icc 1 (d - 1) := ⟨le_rfl, by omega⟩
    have hlast : d - 1 ∈ Set.Icc 1 (d - 1) := ⟨by omega, le_rfl⟩
    have hlt := hmono h1 hlast (by omega)
    rw [hγeq] at hlt
    exact lt_of_le_of_lt (hγge 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) hlt
  have hwd : ∀ i ∈ Finset.Icc 1 (d - 2), 0 < w i d := by
    intro i hi
    dsimp [w]
    rw [pair_base_top hd hmono hγeq hi (Or.inr rfl)]
    exact Real.log_pos hγd
  have hweq : ∀ i ∈ Finset.Icc 1 (d - 2), w i (d - 1) = w i d := by
    intro i hi
    dsimp [w]
    rw [pair_base_top hd hmono hγeq hi (Or.inl rfl),
      pair_base_top hd hmono hγeq hi (Or.inr rfl)]
  have hwlast : 0 < w (d - 1) 1 := by
    dsimp [w]
    rw [pair_base_comm, pair_base_top hd hmono hγeq
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Or.inl rfl)]
    exact Real.log_pos hγd
  have hdet : A.det ≠ 0 := laplacian_minor_det_ne_zero hd hk hkd w hw hwd hweq hwlast
  obtain ⟨Nα, hNα⟩ := hα
  have hdiag : ∀ i ∈ Finset.Icc 1 d,
      Filter.Tendsto (fun n => Real.log (α n i - G i n) / (n : ℝ)) Filter.atTop
        (nhds (-∑ j ∈ (Finset.Icc 1 d).erase i, w i j)) := by
    intro i hi
    have ht := (tendsto_finsetSum ((Finset.Icc 1 d).erase i)
      (fun j hj => hlog i hi j (Finset.mem_of_mem_erase hj)
        (Finset.ne_of_mem_erase hj).symm)).neg
    apply Filter.Tendsto.congr' _ ht
    filter_upwards [Filter.eventually_ge_atTop Nα] with n hn
    rw [log_diagonal_eq hi (hNα n hn i hi).1, neg_div, div_eq_mul_inv, Finset.sum_mul]
    simp only [div_eq_mul_inv]
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • B n) Filter.atTop (nhds A) := by
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_pi_nhds.mpr
    intro b
    have hi : (a : ℕ) + 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj : (b : ℕ) + 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    by_cases hab : a = b
    · subst b
      simpa only [A, B, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        ite_true, div_eq_mul_inv, mul_comm] using hdiag ((a : ℕ) + 1) hi
    · have hij : (a : ℕ) + 1 ≠ (b : ℕ) + 1 := by
        intro h
        apply hab
        apply Fin.ext
        omega
      simpa only [A, B, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        ite_eq_right hab, div_eq_mul_inv, mul_comm] using hlog ((a : ℕ) + 1) hi
          ((b : ℕ) + 1) hj hij
  exact det_bounds_of_normalized_limit hlim hdet

end

end MetaMathlibExt
