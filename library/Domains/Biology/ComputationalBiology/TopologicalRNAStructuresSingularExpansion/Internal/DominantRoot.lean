/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion.Internal.Specialization
public import Mathlib.Algebra.Polynomial.Derivative
import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion.Internal.ComplexSeries
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The dominant root of the discriminant

At `y = 1` the identity `𝐃_0 s = 1 - K`, with `s` the square root of the discriminant and
`K = x² + x^{2r}(𝐃_0² - 1)`, has a series `K` with nonnegative coefficients. So the discriminant has
one root of least modulus; it is positive and simple (`exists_dominant_root`). By the implicit
function theorem this root depends analytically on `y` near `1` (`exists_root_family`).
-/

public section

open Finset Filter Topology MetaMathlibExt
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
open scoped ContDiff Polynomial PowerSeries

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.SingularExpansion.Internal

/-! ### Genus-zero counts at `y = 1` -/

/-- The number of genus-zero structures on `n` vertices. -/
private noncomputable def zeroCount (lam r n : ℕ) : ℝ :=
  ∑ l ∈ range (n + 1), (structureCount 0 lam r n l : ℝ)

private theorem coeffAt_zero_one (lam r n : ℕ) : coeffAt 0 lam r n 1 = (zeroCount lam r n : ℂ) := by
  simp [coeffAt, zeroCount]

private theorem one_le_structureCount (lam r n : ℕ) : 1 ≤ structureCount 0 lam r n 0 := by
  classical
  let σ : PartialChordDiagram n := ⟨1, by simp⟩
  have hσ : ∀ i, σ.1 i = i := fun i => rfl
  have ha : σ.arcCount = 0 := by
    unfold PartialChordDiagram.arcCount
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i _ hi
    rw [hσ] at hi
    exact lt_irrefl _ hi
  refine card_pos.mpr ⟨σ, mem_filter.mpr ⟨mem_univ _, ?_, ⟨fun i hi => ?_, fun i hi => ?_⟩, ha⟩⟩
  · unfold PartialChordDiagram.genus
    rw [ha]; omega
  · rw [hσ] at hi; exact absurd hi (lt_irrefl _)
  · rw [hσ] at hi; exact absurd hi (lt_irrefl _)

private theorem one_le_zeroCount (lam r n : ℕ) : 1 ≤ zeroCount lam r n := by
  have h : ((structureCount 0 lam r n 0 : ℕ) : ℝ) ≤ zeroCount lam r n :=
    single_le_sum (f := fun l => (structureCount 0 lam r n l : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (mem_range.mpr (Nat.succ_pos n))
  refine le_trans ?_ h
  exact_mod_cast one_le_structureCount lam r n

private theorem zeroCount_zero (lam r : ℕ) : zeroCount lam r 0 = 1 := by
  simp [zeroCount, structureCount_zero_zero]

/-- The genus-zero series at `y = 1`, over `ℝ`. -/
private noncomputable def zeroSeries (lam r : ℕ) : ℝ⟦X⟧ := PowerSeries.mk (zeroCount lam r)

/-- The series `x² + x^{2r} (𝐃_0² - 1)` over `ℝ`. -/
private noncomputable def kernelSeries (lam r : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.X ^ 2 + PowerSeries.X ^ (2 * r) * (zeroSeries lam r ^ 2 - 1)

private theorem le_coeff_zeroSeries_sq (lam r n : ℕ) :
    (if n = 0 then 0 else zeroCount lam r n) ≤ PowerSeries.coeff n (zeroSeries lam r ^ 2 - 1) := by
  rw [map_sub, sq, PowerSeries.coeff_mul, PowerSeries.coeff_one]
  have h0 : ∀ n, 0 ≤ zeroCount lam r n := fun n => zero_le_one.trans (one_le_zeroCount lam r n)
  split_ifs with h
  · subst h
    simp [zeroSeries, zeroCount_zero]
  · have h1 := single_le_sum (f := fun p : ℕ × ℕ =>
      PowerSeries.coeff p.1 (zeroSeries lam r) * PowerSeries.coeff p.2 (zeroSeries lam r))
      (s := HasAntidiagonal.antidiagonal n) (a := (0, n)) (fun p _ => by
        simp only [zeroSeries, PowerSeries.coeff_mk]
        exact mul_nonneg (h0 _) (h0 _)) (HasAntidiagonal.mem_antidiagonal.mpr (zero_add n))
    simp only [zeroSeries, PowerSeries.coeff_mk, zeroCount_zero, one_mul] at h1
    rw [sub_zero]
    simpa [zeroSeries] using h1

private theorem coeff_zeroSeries_nonneg (lam r n : ℕ) :
    0 ≤ PowerSeries.coeff n (zeroSeries lam r) := by
  rw [zeroSeries, PowerSeries.coeff_mk]
  exact zero_le_one.trans (one_le_zeroCount lam r n)

private theorem coeff_zeroSeries_sq_sub_one_nonneg (lam r n : ℕ) :
    0 ≤ PowerSeries.coeff n (zeroSeries lam r ^ 2 - 1) := by
  refine le_trans ?_ (le_coeff_zeroSeries_sq lam r n)
  split_ifs
  · exact le_rfl
  · exact zero_le_one.trans (one_le_zeroCount lam r n)

private theorem ite_le_coeff_kernelSeries (lam r n : ℕ) :
    (if n = 2 then (1 : ℝ) else 0) ≤ PowerSeries.coeff n (kernelSeries lam r) := by
  rw [kernelSeries, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul']
  refine le_add_of_nonneg_right ?_
  split_ifs
  · exact coeff_zeroSeries_sq_sub_one_nonneg lam r _
  · exact le_rfl

private theorem coeff_kernelSeries_nonneg (lam r n : ℕ) :
    0 ≤ PowerSeries.coeff n (kernelSeries lam r) :=
  le_trans (by split_ifs <;> norm_num) (ite_le_coeff_kernelSeries lam r n)

private theorem one_le_coeff_two_kernelSeries (lam r : ℕ) :
    1 ≤ PowerSeries.coeff 2 (kernelSeries lam r) := by
  simpa using ite_le_coeff_kernelSeries lam r 2

private theorem zeroCount_le_coeff_kernelSeries (lam r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    zeroCount lam r n ≤ PowerSeries.coeff (n + 2 * r) (kernelSeries lam r) := by
  rw [kernelSeries, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]
  have := le_coeff_zeroSeries_sq lam r n
  rw [ite_eq_right (by omega)] at this
  refine this.trans (le_add_of_nonneg_left ?_)
  split_ifs <;> norm_num

/-! ### The dominant root at `y = 1` -/

/-- A real series read over `ℂ`. -/
private noncomputable def toComplex (f : ℝ⟦X⟧) : ℂ⟦X⟧ :=
  PowerSeries.map Complex.ofRealHom f

private theorem coeff_toComplex (f : ℝ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (toComplex f) = ((PowerSeries.coeff n f : ℝ) : ℂ) := by
  rw [toComplex, PowerSeries.coeff_map]; rfl

private theorem valueAt_toComplex (f : ℝ⟦X⟧) (x : ℝ) :
    valueAt (toComplex f) x = ((∑' n, PowerSeries.coeff n f * x ^ n : ℝ) : ℂ) := by
  rw [valueAt, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [coeff_toComplex]; push_cast; ring

private theorem genFunAt_zero_one (lam r : ℕ) :
    genFunAt 0 lam r 1 = toComplex (zeroSeries lam r) := by
  ext n
  rw [genFunAt, PowerSeries.coeff_mk, coeff_toComplex, zeroSeries, PowerSeries.coeff_mk,
    coeffAt_zero_one]

private theorem atY_one_arcMonomial : ((atY 1 arcMonomial : ℂ[X]) : ℂ⟦X⟧) = PowerSeries.X ^ 2 := by
  simp [atY_arcMonomial]

private theorem toComplex_kernelSeries (lam r : ℕ) :
    toComplex (kernelSeries lam r) =
      PowerSeries.X ^ 2 + (PowerSeries.X ^ 2) ^ r * (genFunAt 0 lam r 1 ^ 2 - 1) := by
  rw [genFunAt_zero_one, toComplex, toComplex, kernelSeries, map_add, map_mul, map_pow, map_pow,
    map_sub, map_pow, map_one, PowerSeries.map_X, pow_mul]

/-- `𝐃_0 s = 1 - K` at `y = 1`. -/
private theorem genFunAt_zero_mul_rootAt {lam r : ℕ} (hlam : 1 ≤ lam) (hr : 1 ≤ r) :
    genFunAt 0 lam r 1 * rootAt lam r 1 = 1 - toComplex (kernelSeries lam r) := by
  have h := genFunAt_zero_quadratic hlam hr 1
  have hA : ((atY 1 (polyA r) : ℂ[X]) : ℂ⟦X⟧) =
      1 - PowerSeries.X ^ 2 + (PowerSeries.X ^ 2) ^ r := by
    rw [atY_polyA, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      atY_one_arcMonomial]
  rw [hA, atY_one_arcMonomial] at h
  rw [toComplex_kernelSeries, rootAt, atY_one_arcMonomial]
  linear_combination -h

/-- Any zero-free disc of the discriminant is inside the disc of convergence. -/
private theorem absConv_rootAt {lam r : ℕ} (hlam : 1 ≤ lam) (hr : 1 ≤ r) {y : ℂ} {R : ℝ}
    (hR : 0 < R) (hroot : ∀ z, (atY y (discriminant lam r)).eval z = 0 → R ≤ ‖z‖) {x : ℂ}
    (hx : ‖x‖ < R) : AbsConv (rootAt lam r y) x := by
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_inv_sqrt hR (eval_zero_atY_discriminant lam hr y) hroot
  have h1 := rootAt_sq hlam hr y
  have h2 : rootAt lam r y * p = 1 := by
    refine eq_one_of_sq_eq_one ?_ (by rw [map_mul, constantCoeff_rootAt lam hr, hp2, one_mul])
    rw [mul_pow, h1, mul_comm, hp1]
  have h3 : rootAt lam r y = p * ((atY y (discriminant lam r) : ℂ[X]) : ℂ⟦X⟧) := by
    linear_combination (-rootAt lam r y) * hp1 +
      (p * ((atY y (discriminant lam r) : ℂ[X]) : ℂ⟦X⟧)) * h2
  rw [h3]
  refine (hp3.absConv (by positivity) ?_).mul (absConv_polynomial _ _)
  rw [inv_mul_lt_iff₀ hR, mul_one]; exact hx

private theorem absConv_of_X_pow_mul {f : ℂ⟦X⟧} {m : ℕ} {x : ℂ} (hx : x ≠ 0)
    (h : AbsConv (PowerSeries.X ^ m * f) x) : AbsConv f x := by
  have h1 := (summable_nat_add_iff m).mpr h
  have h2 := h1.mul_left (‖x‖ ^ m)⁻¹
  refine h2.congr fun n => ?_
  rw [PowerSeries.coeff_X_pow_mul, norm_mul, norm_mul, norm_pow, norm_pow, pow_add]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp

private theorem absConv_zero (f : ℂ⟦X⟧) : AbsConv f 0 := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  rw [zero_pow (by simpa using hn), mul_zero, norm_zero]

private theorem absConv_genFunAt_zero {lam r : ℕ} {x : ℂ} (h : AbsConv (rootAt lam r 1) x) :
    AbsConv (genFunAt 0 lam r 1) x := by
  by_cases hx : x = 0
  · rw [hx]; exact absConv_zero _
  · refine absConv_of_X_pow_mul (m := 2 * r) hx ?_
    have h1 := (absConv_polynomial (Polynomial.C (1 / 2 : ℂ)) x).mul
      ((absConv_polynomial (atY 1 (polyB lam r)) x).sub h)
    convert h1 using 1
    rw [rootAt, atY_one_arcMonomial, pow_mul, Polynomial.coe_C]
    have h2 : (PowerSeries.C (1 / 2 : ℂ) : ℂ⟦X⟧) * 2 = 1 := by
      have : (2 : ℂ⟦X⟧) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C (R := ℂ)) 2).symm
      rw [this, ← map_mul]; norm_num
    linear_combination (-(PowerSeries.X ^ 2) ^ r * genFunAt 0 lam r 1) * h2

private theorem absConv_kernelSeries {lam r : ℕ} {x : ℂ} (h : AbsConv (genFunAt 0 lam r 1) x) :
    AbsConv (toComplex (kernelSeries lam r)) x := by
  rw [toComplex_kernelSeries]
  have hX : AbsConv (PowerSeries.X ^ 2) x := by
    have := absConv_polynomial (Polynomial.X ^ 2) x
    rwa [Polynomial.coe_pow, Polynomial.coe_X] at this
  exact hX.add ((hX.pow r).mul ((h.pow 2).sub (absConv_one x)))

private theorem absConv_toComplex_iff {f : ℝ⟦X⟧} (hf : ∀ n, 0 ≤ PowerSeries.coeff n f) {x : ℝ}
    (hx : 0 ≤ x) :
    AbsConv (toComplex f) x ↔ Summable fun n => PowerSeries.coeff n f * x ^ n := by
  unfold AbsConv
  refine summable_congr fun n => ?_
  rw [coeff_toComplex, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg]
  exact mul_nonneg (hf n) (pow_nonneg hx n)

/-- On a zero-free disc, `K < 1` on the positive radius. -/
private theorem kernelSeries_lt_one {lam r : ℕ} (hlam : 1 ≤ lam) (hr : 1 ≤ r) {R : ℝ} (hR : 0 < R)
    (hroot : ∀ z, (atY 1 (discriminant lam r)).eval z = 0 → R ≤ ‖z‖) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x < R) :
    (Summable fun n => PowerSeries.coeff n (kernelSeries lam r) * x ^ n) ∧
      ∑' n, PowerSeries.coeff n (kernelSeries lam r) * x ^ n < 1 := by
  have hac : ∀ t : ℝ, 0 ≤ t → t < R → AbsConv (rootAt lam r 1) t := fun t ht htR =>
    absConv_rootAt hlam hr hR hroot (by rwa [Complex.norm_real, Real.norm_of_nonneg ht])
  have hsum : ∀ t : ℝ, 0 ≤ t → t < R →
      Summable fun n => PowerSeries.coeff n (kernelSeries lam r) * t ^ n := fun t ht htR =>
    (absConv_toComplex_iff (coeff_kernelSeries_nonneg lam r) ht).mp
      (absConv_kernelSeries (absConv_genFunAt_zero (hac t ht htR)))
  refine ⟨hsum x hx0 hx, ?_⟩
  -- the value `1` is not attained
  have hne : ∀ t : ℝ, 0 ≤ t → t < R →
      ∑' n, PowerSeries.coeff n (kernelSeries lam r) * t ^ n ≠ 1 := by
    intro t ht htR h
    have h1 : valueAt (genFunAt 0 lam r 1 * rootAt lam r 1) t =
        valueAt (1 - toComplex (kernelSeries lam r)) t := by
      rw [genFunAt_zero_mul_rootAt hlam hr]
    have hs := hac t ht htR
    have hd := absConv_genFunAt_zero hs
    rw [valueAt_mul hd hs, valueAt_sub (absConv_one _) (absConv_kernelSeries hd), valueAt_one,
      valueAt_toComplex, h, Complex.ofReal_one, sub_self] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · rw [genFunAt_zero_one, valueAt_toComplex, Complex.ofReal_eq_zero] at h2
      rw [genFunAt_zero_one, absConv_toComplex_iff (coeff_zeroSeries_nonneg lam r) ht] at hd
      have h3 := hd.le_tsum 0 fun n _ =>
        mul_nonneg (coeff_zeroSeries_nonneg lam r n) (pow_nonneg ht n)
      rw [h2, zeroSeries, PowerSeries.coeff_mk, zeroCount_zero] at h3
      norm_num at h3
    · have h3 : valueAt (rootAt lam r 1 ^ 2) t =
          valueAt ((atY 1 (discriminant lam r) : ℂ[X]) : ℂ⟦X⟧) t := by rw [rootAt_sq hlam hr 1]
      rw [valueAt_pow hs, h2, valueAt_polynomial] at h3
      have h4 := hroot t (by rw [← h3]; ring)
      rw [Complex.norm_real, Real.norm_of_nonneg ht] at h4
      linarith
  by_contra hge
  rw [not_lt] at hge
  have hcont : ContinuousOn (fun t : ℝ => ∑' n, PowerSeries.coeff n (kernelSeries lam r) * t ^ n)
      (Set.Icc 0 x) := by
    refine continuousOn_tsum (fun n => (continuous_const.mul (continuous_pow n)).continuousOn)
      (hsum x hx0 hx) fun n t ht => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (coeff_kernelSeries_nonneg _ _ _) (pow_nonneg ht.1 n))]
    have := ht.2
    have h0 := ht.1
    have h5 := coeff_kernelSeries_nonneg lam r n
    gcongr
  have hzero : ∑' n, PowerSeries.coeff n (kernelSeries lam r) * (0 : ℝ) ^ n = 0 := by
    rw [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero])]
    rw [pow_zero, mul_one, kernelSeries, map_add, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (by norm_num), ite_eq_right (by omega), add_zero]
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc hx0 hcont ⟨by simp only [hzero]; norm_num, hge⟩
  exact hne t ht.1 (lt_of_le_of_lt ht.2 hx) h

/-! ### The least root is dominant -/

/-- A series with nonnegative coefficients and value at most `1` at `R` takes the value `1` on
`|z| = R` only at a point whose powers in the support are positive. -/
private theorem pow_eq_of_tsum_eq_one {k : ℕ → ℝ} (hk : ∀ n, 0 ≤ k n) {R : ℝ}
    (hs : Summable fun n => k n * R ^ n) (h1 : ∑' n, k n * R ^ n ≤ 1) {z : ℂ} (hz : ‖z‖ = R)
    (hz1 : ∑' n, (k n : ℂ) * z ^ n = 1) {j : ℕ} (hj : 0 < k j) : z ^ j = (R : ℂ) ^ j := by
  have hsz : Summable fun n => (k n : ℂ) * z ^ n := by
    refine Summable.of_norm (hs.congr fun n => ?_)
    rw [norm_mul, norm_pow, hz, Complex.norm_real, Real.norm_of_nonneg (hk n)]
  have hre : ∑' n, k n * (z ^ n).re = 1 := by
    have h2 := congrArg Complex.re hz1
    rw [Complex.re_tsum hsz, Complex.one_re] at h2
    rw [← h2]
    exact tsum_congr fun n => by rw [Complex.re_ofReal_mul]
  have hsre : Summable fun n => k n * (z ^ n).re := by
    have := Complex.reCLM.summable hsz
    refine this.congr fun n => ?_
    rw [Complex.reCLM_apply, Complex.re_ofReal_mul]
  have hle : ∀ n, (z ^ n).re ≤ R ^ n := fun n => by
    rw [← hz, ← norm_pow]; exact Complex.re_le_norm _
  have h3 := (hs.sub hsre).le_tsum j fun n _ => by
    rw [← mul_sub]; exact mul_nonneg (hk n) (sub_nonneg.mpr (hle n))
  rw [hs.tsum_sub hsre, hre, ← mul_sub] at h3
  have h4 : (z ^ j).re = R ^ j := by
    refine le_antisymm (hle j) ?_
    by_contra hlt
    have := mul_pos hj (sub_pos.mpr (not_le.mp hlt))
    linarith
  have h5 : ‖z ^ j‖ = R ^ j := by rw [norm_pow, hz]
  have h6 : (z ^ j).im = 0 := by
    have h7 := Complex.sq_norm (z ^ j)
    rw [Complex.normSq_apply, h5, h4] at h7
    nlinarith
  apply Complex.ext
  · rw [h4, ← Complex.ofReal_pow, Complex.ofReal_re]
  · rw [h6, ← Complex.ofReal_pow, Complex.ofReal_im]

private theorem absConv_rootAt_of_genFunAt_zero {lam r : ℕ} {x : ℂ}
    (h : AbsConv (genFunAt 0 lam r 1) x) : AbsConv (rootAt lam r 1) x := by
  have h1 := (absConv_polynomial (atY 1 (polyB lam r)) x).sub
    ((absConv_polynomial (2 * atY 1 arcMonomial ^ r) x).mul h)
  have h2 : ((2 * atY 1 arcMonomial ^ r : ℂ[X]) : ℂ⟦X⟧) =
      2 * ((atY 1 arcMonomial : ℂ[X]) : ℂ⟦X⟧) ^ r := by
    have h3 : ((2 : ℂ[X]) : ℂ⟦X⟧) = 2 := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]; exact map_ofNat _ 2
    rw [Polynomial.coe_mul, Polynomial.coe_pow, h3]
  rw [h2] at h1
  exact h1

private theorem atY_discriminant_ne_zero (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) (y : ℂ) :
    atY y (discriminant lam r) ≠ 0 := fun h => by
  have := eval_zero_atY_discriminant lam hr y
  rw [h, Polynomial.eval_zero] at this
  exact zero_ne_one this

/-- At `y = 1` the root of the discriminant of least modulus is positive and unique. The genus-zero
series converges there and `rootAt` vanishes there. -/
private theorem exists_least_root {lam r : ℕ} (hlam : 1 ≤ lam) (hr : 1 ≤ r) :
    ∃ R : ℝ, 0 < R ∧ (atY 1 (discriminant lam r)).eval (R : ℂ) = 0 ∧
      (∀ z, (atY 1 (discriminant lam r)).eval z = 0 → z = R ∨ R < ‖z‖) ∧
      (Summable fun n => zeroCount lam r n * R ^ n) ∧ valueAt (rootAt lam r 1) R = 0 := by
  classical
  have hne := atY_discriminant_ne_zero lam hr 1
  have hex : ∃ z, (atY 1 (discriminant lam r)).eval z = 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨h1, h2⟩ := kernelSeries_lt_one hlam hr (R := 2) (by norm_num)
      (fun z hz => absurd hz (hno z)) (x := 1) (by norm_num) (by norm_num)
    have h3 := h1.le_tsum 2 fun n _ =>
      mul_nonneg (coeff_kernelSeries_nonneg lam r n) (by positivity)
    have h4 := one_le_coeff_two_kernelSeries lam r
    rw [one_pow, mul_one] at h3
    linarith
  obtain ⟨w, hw⟩ := hex
  have hmem : ∀ z, z ∈ (atY 1 (discriminant lam r)).roots.toFinset ↔
      (atY 1 (discriminant lam r)).eval z = 0 := fun z => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
  obtain ⟨z₀, hz₀, hmin⟩ := exists_min_image (atY 1 (discriminant lam r)).roots.toFinset
    (fun z => ‖z‖) ⟨w, (hmem w).mpr hw⟩
  rw [hmem] at hz₀
  have hmin' : ∀ z, (atY 1 (discriminant lam r)).eval z = 0 → ‖z₀‖ ≤ ‖z‖ :=
    fun z hz => hmin z ((hmem z).mpr hz)
  have hz₀0 : z₀ ≠ 0 := by
    rintro rfl
    rw [eval_zero_atY_discriminant lam hr] at hz₀
    exact one_ne_zero hz₀
  set R := ‖z₀‖ with hRdef
  have hR : 0 < R := norm_pos_iff.mpr hz₀0
  have hk := coeff_kernelSeries_nonneg lam r
  -- the partial sums at `R`
  have hpart : ∀ N, ∑ n ∈ range N, PowerSeries.coeff n (kernelSeries lam r) * R ^ n ≤ 1 := by
    intro N
    have hc : Continuous fun t : ℝ =>
        ∑ n ∈ range N, PowerSeries.coeff n (kernelSeries lam r) * t ^ n := by fun_prop
    refine le_of_tendsto ((hc.tendsto R).mono_left (nhdsWithin_le_nhds (s := Set.Iio R))) ?_
    filter_upwards [Ioo_mem_nhdsLT hR] with t ht
    obtain ⟨h1, h2⟩ := kernelSeries_lt_one hlam hr hR hmin' ht.1.le ht.2
    exact (h1.sum_le_tsum _ fun n _ => mul_nonneg (hk n) (pow_nonneg ht.1.le n)).trans h2.le
  have hkR0 : ∀ n, 0 ≤ PowerSeries.coeff n (kernelSeries lam r) * R ^ n := fun n =>
    mul_nonneg (hk n) (pow_nonneg hR.le n)
  have hsR := summable_of_sum_range_le hkR0 hpart
  have hsR1 := Real.tsum_le_of_sum_range_le hkR0 hpart
  have hdR : Summable fun n => zeroCount lam r n * R ^ n := by
    rw [← summable_nat_add_iff 1]
    have h1 := ((summable_nat_add_iff (1 + 2 * r)).mpr hsR).mul_left (R ^ (2 * r))⁻¹
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg
      (zero_le_one.trans (one_le_zeroCount lam r _)) (pow_nonneg hR.le _)) (fun n => ?_) h1
    have h2 := zeroCount_le_coeff_kernelSeries lam r (n := n + 1) (by omega)
    calc zeroCount lam r (n + 1) * R ^ (n + 1) ≤
        PowerSeries.coeff (n + 1 + 2 * r) (kernelSeries lam r) * R ^ (n + 1) := by gcongr
      _ = _ := by
        rw [show n + (1 + 2 * r) = n + 1 + 2 * r by ring, pow_add R (n + 1)]
        field_simp
  have hacR : AbsConv (genFunAt 0 lam r 1) (R : ℂ) := by
    rw [genFunAt_zero_one, absConv_toComplex_iff (coeff_zeroSeries_nonneg lam r) hR.le]
    simpa [zeroSeries] using hdR
  -- a root of modulus `R` is `R`
  have hroot : ∀ z, (atY 1 (discriminant lam r)).eval z = 0 → ‖z‖ = R →
      z = R ∧ valueAt (rootAt lam r 1) z = 0 := by
    intro z hz hzR
    have hd : AbsConv (genFunAt 0 lam r 1) z := AbsConv.of_norm_le hacR (by
      rw [hzR, Complex.norm_real, Real.norm_of_nonneg hR.le])
    have hs := absConv_rootAt_of_genFunAt_zero hd
    have h1 : valueAt (rootAt lam r 1 ^ 2) z =
        valueAt ((atY 1 (discriminant lam r) : ℂ[X]) : ℂ⟦X⟧) z := by rw [rootAt_sq hlam hr]
    rw [valueAt_pow hs, valueAt_polynomial, hz] at h1
    have h2 : valueAt (rootAt lam r 1) z = 0 := by simpa using h1
    have h3 : valueAt (genFunAt 0 lam r 1 * rootAt lam r 1) z =
        valueAt (1 - toComplex (kernelSeries lam r)) z := by
      rw [genFunAt_zero_mul_rootAt hlam hr]
    rw [valueAt_mul hd hs, valueAt_sub (absConv_one _) (absConv_kernelSeries hd), valueAt_one, h2,
      mul_zero] at h3
    have h4 : ∑' n, ((PowerSeries.coeff n (kernelSeries lam r) : ℝ) : ℂ) * z ^ n = 1 := by
      have : valueAt (toComplex (kernelSeries lam r)) z = 1 := by linear_combination h3
      rw [valueAt] at this
      simpa only [coeff_toComplex] using this
    have h5 := pow_eq_of_tsum_eq_one hk hsR hsR1 hzR h4 (j := 2)
      (lt_of_lt_of_le one_pos (one_le_coeff_two_kernelSeries lam r))
    have h6 := pow_eq_of_tsum_eq_one hk hsR hsR1 hzR h4 (j := 1 + 2 * r)
      (lt_of_lt_of_le one_pos ((one_le_zeroCount lam r 1).trans
        (zeroCount_le_coeff_kernelSeries lam r le_rfl)))
    refine ⟨?_, h2⟩
    rw [pow_add, pow_add, pow_one, pow_one, pow_mul, pow_mul, h5] at h6
    exact mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast hR.ne'))) h6
  obtain ⟨h7, h8⟩ := hroot z₀ hz₀ rfl
  refine ⟨R, hR, by rw [← h7]; exact hz₀, fun z hz => ?_, hdR, by rw [← h7]; exact h8⟩
  rcases eq_or_lt_of_le (hmin' z hz) with h | h
  · exact Or.inl (hroot z hz h.symm).1
  · exact Or.inr h

/-! ### The dominant root is simple -/

/-- The discriminant at `y = 1` over `ℝ`, in terms of `T = x^{2r}` and `S = 1 + ⋯ + x^{λ-2}`. -/
private noncomputable def discrReal (lam r : ℕ) : ℝ[X] :=
  ((1 - Polynomial.X) * (1 - Polynomial.X ^ 2 + (Polynomial.X ^ 2) ^ r) +
    (Polynomial.X ^ 2) ^ r * ∑ i ∈ range (lam - 1), Polynomial.X ^ i) ^ 2 -
      4 * (Polynomial.X ^ 2) ^ r * (1 - Polynomial.X ^ 2 + (Polynomial.X ^ 2) ^ r)

private theorem atY_one_discriminant (lam r : ℕ) :
    atY 1 (discriminant lam r) = (discrReal lam r).map Complex.ofRealHom := by
  simp [atY_discriminant, atY_polyB, atY_polyA, atY_arcMonomial, discrReal, Polynomial.map_sum]

private theorem eval_map_ofReal (p : ℝ[X]) (x : ℝ) :
    (p.map Complex.ofRealHom).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  exact Polynomial.eval_map_apply Complex.ofRealHom x

private theorem derivative_discrReal_neg {T S : ℝ[X]} {R D : ℝ} (hR : 0 < R) (hR1 : R < 1)
    (hD : 1 ≤ (1 - R) * D) (hT : 0 < T.eval R) (hT' : 0 ≤ T.derivative.eval R)
    (hS : (1 - R) * S.eval R ≤ 1) (hS' : (1 - R) ^ 2 * S.derivative.eval R < 1)
    (hB : ((1 - Polynomial.X) * (1 - Polynomial.X ^ 2 + T) + T * S).eval R = 2 * T.eval R * D)
    (hA : (1 - Polynomial.X ^ 2 + T).eval R = T.eval R * D ^ 2) :
    (((1 - Polynomial.X) * (1 - Polynomial.X ^ 2 + T) + T * S) ^ 2 -
      4 * T * (1 - Polynomial.X ^ 2 + T)).derivative.eval R < 0 := by
  have h4 : (Polynomial.derivative (4 : ℝ[X])) = 0 := by
    have : (4 : ℝ[X]) = Polynomial.C 4 := (map_ofNat Polynomial.C 4).symm
    rw [this, Polynomial.derivative_C]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one, h4,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_C,
    Polynomial.eval_ofNat] at hB hA ⊢
  set t := T.eval R
  set τ := T.derivative.eval R
  set s := S.eval R
  set s' := S.derivative.eval R
  have hw : 0 < 1 - R := by linarith
  have hD1 : 1 ≤ D := by nlinarith
  have e1 : 0 ≤ D ^ 2 - ((1 - R) * D - 1) - s * D := by
    have h5 : 0 ≤ ((1 - R) * D - 1) * (D - (1 - R)) :=
      mul_nonneg (by linarith) (by linarith)
    have h6 : 0 ≤ (1 - R) * (D ^ 2 - ((1 - R) * D - 1) - s * D) := by
      have h7 : 0 ≤ D * (1 - (1 - R) * s) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    exact nonneg_of_mul_nonneg_right h6 hw
  have e2 : 0 < D ^ 2 - s' := by
    have h8 : 1 ≤ ((1 - R) * D) ^ 2 := one_le_pow₀ hD
    have h9 : 0 < (1 - R) ^ 2 * (D ^ 2 - s') := by nlinarith
    exact pos_of_mul_pos_right h9 (by positivity)
  have e3 : 0 < τ * (D ^ 2 - ((1 - R) * D - 1) - s * D) + 2 * R * ((1 - R) * D - 1) +
      t * D * (D ^ 2 - s') := by
    have p1 := mul_nonneg hT' e1
    have p2 : 0 ≤ 2 * R * ((1 - R) * D - 1) := mul_nonneg (by linarith) (by linarith)
    have p3 : 0 < t * D * (D ^ 2 - s') := mul_pos (mul_pos hT (by linarith)) e2
    linarith
  have e4 := mul_pos hT e3
  rw [hB, hA]
  norm_num
  nlinarith

private theorem exists_dominant_root {lam r : ℕ} (hlam : 1 ≤ lam) (hr : 1 ≤ r) :
    ∃ R : ℝ, 0 < R ∧ (atY 1 (discriminant lam r)).eval (R : ℂ) = 0 ∧
      (atY 1 (discriminant lam r)).derivative.eval (R : ℂ) ≠ 0 ∧
      (atY 1 (polyB lam r)).eval (R : ℂ) ≠ 0 ∧
      (∀ z, (atY 1 (discriminant lam r)).eval z = 0 → z = R ∨ R < ‖z‖) := by
  obtain ⟨R, hR, h0, hdom, hsum, hs⟩ := exists_least_root hlam hr
  have hgeo : Summable fun n : ℕ => R ^ n :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg hR.le n)
      (fun n => le_mul_of_one_le_left (pow_nonneg hR.le n) (one_le_zeroCount lam r n)) hsum
  have hR1 : R < 1 := by
    have := summable_geometric_iff_norm_lt_one.mp hgeo
    rwa [Real.norm_of_nonneg hR.le] at this
  set D : ℝ := ∑' n, zeroCount lam r n * R ^ n with hDdef
  have hD : 1 ≤ (1 - R) * D := by
    have h1 : (1 - R)⁻¹ ≤ D := by
      rw [← tsum_geometric_of_lt_one hR.le hR1]
      exact hgeo.tsum_le_tsum
        (fun n => le_mul_of_one_le_left (pow_nonneg hR.le n) (one_le_zeroCount lam r n)) hsum
    have h2 : 0 < 1 - R := by linarith
    calc 1 = (1 - R) * (1 - R)⁻¹ := (mul_inv_cancel₀ h2.ne').symm
      _ ≤ _ := by gcongr
  -- the values of the series at `R`
  have hacR : AbsConv (genFunAt 0 lam r 1) (R : ℂ) := by
    rw [genFunAt_zero_one, absConv_toComplex_iff (coeff_zeroSeries_nonneg lam r) hR.le]
    simpa [zeroSeries] using hsum
  have hevD : valueAt (genFunAt 0 lam r 1) (R : ℂ) = (D : ℂ) := by
    rw [genFunAt_zero_one, valueAt_toComplex, hDdef]
    simp [zeroSeries]
  have hT2 : ((atY 1 arcMonomial ^ r : ℂ[X]) : ℂ⟦X⟧) =
      ((atY 1 arcMonomial : ℂ[X]) : ℂ⟦X⟧) ^ r := by rw [Polynomial.coe_pow]
  let T : ℝ[X] := (Polynomial.X ^ 2) ^ r
  let S : ℝ[X] := ∑ i ∈ range (lam - 1), Polynomial.X ^ i
  have hTC : atY 1 arcMonomial ^ r = T.map Complex.ofRealHom := by simp [atY_arcMonomial, T]
  have hAC : atY 1 (polyA r) = (1 - Polynomial.X ^ 2 + T).map Complex.ofRealHom := by
    simp [atY_polyA, atY_arcMonomial, T]
  have hBC : atY 1 (polyB lam r) =
      ((1 - Polynomial.X) * (1 - Polynomial.X ^ 2 + T) + T * S).map Complex.ofRealHom := by
    simp [atY_polyB, atY_polyA, atY_arcMonomial, T, S, Polynomial.map_sum]
  have hB : ((1 - Polynomial.X) * (1 - Polynomial.X ^ 2 + T) + T * S).eval R =
      2 * T.eval R * D := by
    have h1 := hs
    rw [rootAt, mul_assoc, ← hT2, two_mul] at h1
    have h2 := (absConv_polynomial (atY 1 arcMonomial ^ r) (R : ℂ)).mul hacR
    rw [valueAt_sub (absConv_polynomial _ _) (h2.add h2), valueAt_add h2 h2,
      valueAt_mul (absConv_polynomial _ _) hacR, valueAt_polynomial, valueAt_polynomial, hevD, hTC,
      hBC, eval_map_ofReal, eval_map_ofReal] at h1
    have h3 := sub_eq_zero.mp h1
    have h4 : (((1 - Polynomial.X) * (1 - Polynomial.X ^ 2 + T) + T * S).eval R : ℝ) =
        T.eval R * D + T.eval R * D := by exact_mod_cast h3
    rw [h4]; ring
  have hA : (1 - Polynomial.X ^ 2 + T).eval R = T.eval R * D ^ 2 := by
    have h1 : valueAt (((atY 1 arcMonomial : ℂ[X]) : ℂ⟦X⟧) ^ r * genFunAt 0 lam r 1 ^ 2 -
      ((atY 1 (polyB lam r) : ℂ[X]) : ℂ⟦X⟧) * genFunAt 0 lam r 1 +
        ((atY 1 (polyA r) : ℂ[X]) : ℂ⟦X⟧)) (R : ℂ) = 0 := by
      rw [genFunAt_zero_quadratic hlam hr]; simp [valueAt]
    rw [← hT2] at h1
    have h2 := (absConv_polynomial (atY 1 arcMonomial ^ r) (R : ℂ)).mul (hacR.pow 2)
    have h3 := (absConv_polynomial (atY 1 (polyB lam r)) (R : ℂ)).mul hacR
    rw [valueAt_add (h2.sub h3) (absConv_polynomial _ _), valueAt_sub h2 h3,
      valueAt_mul (absConv_polynomial _ _) (hacR.pow 2), valueAt_mul (absConv_polynomial _ _) hacR,
      valueAt_pow hacR, valueAt_polynomial, valueAt_polynomial, valueAt_polynomial, hevD, hTC, hBC,
      hAC, eval_map_ofReal, eval_map_ofReal, eval_map_ofReal] at h1
    have h4 : T.eval R * D ^ 2 -
        ((1 - Polynomial.X) * (1 - Polynomial.X ^ 2 + T) + T * S).eval R * D +
          (1 - Polynomial.X ^ 2 + T).eval R = 0 := by exact_mod_cast h1
    rw [hB] at h4
    linear_combination h4
  have hT : 0 < T.eval R := by simp only [T, Polynomial.eval_pow, Polynomial.eval_X]; positivity
  have hT' : 0 ≤ T.derivative.eval R := by
    simp only [T, Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    positivity
  have hSp : (1 - Polynomial.X) * S = 1 - Polynomial.X ^ (lam - 1) := mul_neg_geom_sum _ _
  have hS1 : (1 - R) * S.eval R = 1 - R ^ (lam - 1) := by
    have := congrArg (Polynomial.eval R) hSp
    simpa using this
  have hRp : 0 < R ^ (lam - 1) := pow_pos hR _
  have hS' : (1 - R) ^ 2 * S.derivative.eval R < 1 := by
    have h1 := congrArg (fun p => (Polynomial.derivative p).eval R) hSp
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, Polynomial.derivative_X_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_neg, zero_sub] at h1
    have h2 : 0 ≤ ((lam - 1 : ℕ) : ℝ) * R ^ (lam - 1 - 1) := by positivity
    have h3 : 0 ≤ (1 - R) * (((lam - 1 : ℕ) : ℝ) * R ^ (lam - 1 - 1)) :=
      mul_nonneg (by linarith) h2
    have h4 : (1 - R) ^ 2 * S.derivative.eval R =
        (1 - R) * S.eval R - (1 - R) * (((lam - 1 : ℕ) : ℝ) * R ^ (lam - 1 - 1)) := by
      linear_combination (1 - R) * h1
    rw [h4, hS1]
    linarith
  have hneg := derivative_discrReal_neg hR hR1 hD hT hT' (by rw [hS1]; linarith) hS' hB hA
  refine ⟨R, hR, h0, ?_, ?_, hdom⟩
  · rw [atY_one_discriminant, Polynomial.derivative_map, eval_map_ofReal]
    exact_mod_cast hneg.ne
  · rw [hBC, eval_map_ofReal, hB]
    have hD0 : 0 < D := by nlinarith
    have : 0 < 2 * T.eval R * D := by positivity
    exact_mod_cast this.ne'

/-! ### The dominant root for `y` near `1` -/

/-- The discriminant as a function of `(y, x)`. -/
private noncomputable def discrFun (lam r : ℕ) (p : ℂ × ℂ) : ℂ :=
  (atY p.1 (discriminant lam r)).eval p.2

private theorem discrFun_eq (lam r : ℕ) : discrFun lam r = fun p : ℂ × ℂ =>
    ((1 - p.2) * (1 - p.1 * p.2 ^ 2 + (p.1 * p.2 ^ 2) ^ r) +
      (p.1 * p.2 ^ 2) ^ r * ∑ i ∈ range (lam - 1), p.2 ^ i) ^ 2 -
        4 * (p.1 * p.2 ^ 2) ^ r * (1 - p.1 * p.2 ^ 2 + (p.1 * p.2 ^ 2) ^ r) := by
  funext p
  simp [discrFun, atY_discriminant, atY_polyB, atY_polyA, atY_arcMonomial,
    Polynomial.eval_finsetSum]

private theorem contDiff_discrFun (lam r : ℕ) : ContDiff ℂ ω (discrFun lam r) := by
  rw [discrFun_eq]
  fun_prop

private theorem derivative_eval_eq (lam r : ℕ) (y x : ℂ) :
    (atY y (discriminant lam r)).derivative.eval x = fderiv ℂ (discrFun lam r) (y, x) (0, 1) := by
  have h1 : HasDerivAt (fun x : ℂ => (y, x)) ((0 : ℂ), (1 : ℂ)) x :=
    (hasDerivAt_const x y).prodMk (hasDerivAt_id x)
  have h2 := ((contDiff_discrFun lam r).differentiable (by simp) (y, x)).hasFDerivAt.comp_hasDerivAt
      x h1
  exact ((atY y (discriminant lam r)).hasDerivAt x).unique h2

/-- For `λ, r ≥ 1` there are an open set `U ∋ 1` in `|y| ≤ 2` and `R₁ > 0` such that, for `y ∈ U`,
the discriminant has exactly one root `ρ(y)` in the disc `|x| < R₁`. The root is simple, analytic
in `y`, of positive real part and of modulus at most `R₀ < R₁`, and `𝐁(ρ(1), 1) ≠ 0`. -/
theorem exists_root_family {lam r : ℕ} (hlam : 1 ≤ lam) (hr : 1 ≤ r) :
    ∃ (U : Set ℂ) (ρ : ℂ → ℂ) (R₀ R₁ : ℝ), IsOpen U ∧ (1 : ℂ) ∈ U ∧ 0 < R₀ ∧ R₀ < R₁ ∧
      DifferentiableOn ℂ ρ U ∧ (∀ y ∈ U, ‖ρ y‖ ≤ R₀) ∧ (∀ y ∈ U, 0 < (ρ y).re) ∧
      (∀ y ∈ U, ‖y‖ ≤ 2) ∧ (∀ y ∈ U, (atY y (discriminant lam r)).eval (ρ y) = 0) ∧
      (∀ y ∈ U, (atY y (discriminant lam r)).derivative.eval (ρ y) ≠ 0) ∧
      (∀ y ∈ U, ∀ z, (atY y (discriminant lam r)).eval z = 0 → z = ρ y ∨ R₁ ≤ ‖z‖) ∧
      (atY 1 (polyB lam r)).eval (ρ 1) ≠ 0 := by
  obtain ⟨R, hR, h0, hsimple, hB, hdom⟩ := exists_dominant_root hlam hr
  have hne := atY_discriminant_ne_zero lam hr 1
  -- a disc containing no other root at `y = 1`
  obtain ⟨R₁, hRR₁, hR₁⟩ : ∃ R₁, R < R₁ ∧
      ∀ z, (atY 1 (discriminant lam r)).eval z = 0 → z ≠ R → R₁ < ‖z‖ := by
    classical
    have hfin : ∀ᶠ t in 𝓝[>] R,
        ∀ z ∈ (atY 1 (discriminant lam r)).roots.toFinset, z ≠ R → t < ‖z‖ := by
      rw [eventually_all_finset]
      intro z hz
      by_cases hzR : z = R
      · exact Eventually.of_forall fun t h => absurd hzR h
      · have h1 : R < ‖z‖ := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne] at hz
          exact (hdom z hz).resolve_left hzR
        filter_upwards [Ioo_mem_nhdsGT h1] with t ht _ using ht.2
    obtain ⟨t, h1, h2⟩ := (hfin.and self_mem_nhdsWithin).exists
    exact ⟨t, h2, fun z hz hzR => h1 z (by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]; exact hz) hzR⟩
  -- the implicit function
  have hcd : ContDiffAt ℂ ω (discrFun lam r) (1, (R : ℂ)) := (contDiff_discrFun lam r).contDiffAt
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hinv : (fderiv ℂ (discrFun lam r) (1, (R : ℂ)) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hsimple), ?_⟩
    ext
    simp [derivative_eval_eq]
  set ρ := hcd.implicitFunction hω hinv with hρ
  have hρ1 : ρ 1 = R := hcd.implicitFunction_apply_self hω hinv
  have hu : discrFun lam r (1, (R : ℂ)) = 0 := h0
  have hiff : ∀ᶠ v in 𝓝 ((1 : ℂ), (R : ℂ)), discrFun lam r v = 0 ↔ ρ v.1 = v.2 := by
    have := hcd.eventually_apply_eq_iff_implicitFunction hω hinv
    rwa [hu] at this
  have hρa : AnalyticAt ℂ ρ 1 := (hcd.contDiffAt_implicitFunction hω hinv).analyticAt
  have hρc : ContinuousAt ρ 1 := hρa.continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hiff
  -- the compact set where the discriminant stays nonzero
  let C : Set ℂ := Metric.closedBall 0 R₁ \ Metric.ball (R : ℂ) (ε / 2)
  have hC : IsCompact C := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hCne : ∀ᶠ y in 𝓝 (1 : ℂ), ∀ x ∈ C, discrFun lam r (y, x) ≠ 0 := by
    refine hC.eventually_forall_of_forall_eventually fun x hx => ?_
    refine (contDiff_discrFun lam r).continuous.continuousAt.eventually_ne fun h => ?_
    have h1 : x ≠ R := fun h2 => hx.2 (by rw [h2]; exact Metric.mem_ball_self (by positivity))
    have h2 := hR₁ x h h1
    have h3 := hx.1
    rw [mem_closedBall_zero_iff] at h3
    linarith
  have hdne : ∀ᶠ y in 𝓝 (1 : ℂ), (atY y (discriminant lam r)).derivative.eval (ρ y) ≠ 0 := by
    have hc : ContinuousAt (fun y => fderiv ℂ (discrFun lam r) (y, ρ y) (0, 1)) 1 := by
      have h1 : Continuous fun p => fderiv ℂ (discrFun lam r) p ((0 : ℂ), (1 : ℂ)) :=
        ((contDiff_discrFun lam r).continuous_fderiv (by simp)).clm_apply continuous_const
      exact h1.continuousAt.comp (continuousAt_id.prodMk hρc)
    have h2 := hc.eventually_ne (y := 0) (by
      rw [← derivative_eval_eq, hρ1]; exact hsimple)
    filter_upwards [h2] with y hy
    rw [derivative_eval_eq]; exact hy
  have hnorm : ∀ᶠ y in 𝓝 (1 : ℂ), ‖ρ y‖ < (R + R₁) / 2 := by
    refine hρc.norm.eventually (gt_mem_nhds ?_)
    beta_reduce
    rw [hρ1, Complex.norm_real, Real.norm_of_nonneg hR.le]; linarith
  have hre : ∀ᶠ y in 𝓝 (1 : ℂ), 0 < (ρ y).re := by
    refine (Complex.continuous_re.continuousAt.comp hρc).eventually (lt_mem_nhds ?_)
    simp only [Function.comp, hρ1, Complex.ofReal_re]; exact hR
  have h2 : ∀ᶠ y in 𝓝 (1 : ℂ), ‖y‖ < 2 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by norm_num))
  have hroot : ∀ᶠ y in 𝓝 (1 : ℂ), discrFun lam r (y, ρ y) = 0 := by
    have := hcd.eventually_apply_implicitFunction hω hinv
    rwa [hu] at this
  obtain ⟨U, hUsub, hUo, hU1⟩ := eventually_nhds_iff.mp
    (hρa.eventually_analyticAt.and (hCne.and (hdne.and (hnorm.and (hre.and (h2.and (hroot.and
      (Metric.ball_mem_nhds (1 : ℂ) hε))))))))
  refine ⟨U, ρ, (R + R₁) / 2, R₁, hUo, hU1, by linarith, by linarith, fun y hy =>
    (hUsub y hy).1.differentiableAt.differentiableWithinAt, fun y hy => (hUsub y hy).2.2.2.1.le,
    fun y hy => (hUsub y hy).2.2.2.2.1, fun y hy => (hUsub y hy).2.2.2.2.2.1.le,
    fun y hy => (hUsub y hy).2.2.2.2.2.2.1, fun y hy => (hUsub y hy).2.2.1, fun y hy z hz => ?_,
    by rw [hρ1]; exact hB⟩
  obtain ⟨-, hy1, -, -, -, -, -, hy2⟩ := hUsub y hy
  by_cases hzR : R₁ ≤ ‖z‖
  · exact Or.inr hzR
  · left
    have hzb : z ∈ Metric.ball (R : ℂ) (ε / 2) := by
      by_contra hzb
      exact hy1 z ⟨by rw [mem_closedBall_zero_iff]; linarith, hzb⟩ hz
    have h3 : dist (y, z) ((1 : ℂ), (R : ℂ)) < ε := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hy2, lt_trans hzb (half_lt_self hε)⟩
    exact ((hball h3).mp hz).symm

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.SingularExpansion.Internal
