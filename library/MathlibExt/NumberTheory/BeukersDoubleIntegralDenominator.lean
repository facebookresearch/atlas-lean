/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Denominator lemma for Beukers's double integral

The geometric expansion gives an integrable series of monomials on the open unit square.
Dominated convergence gives the limit as the two upper endpoints independently approach one.
The resulting series is evaluated as a zeta tail or a telescoping harmonic difference.

## Main results

* `MetaMathlibExt.beukers_double_integral_denominator` proves integrability, convergence,
  the value formula, and the rational denominator bound for distinct exponents.

Source: F. Beukers, *A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*,
Bulletin of the London Mathematical Society 11 (1979), no. 3, pp. 268–272, Lemma 1,
https://doi.org/10.1112/blms/11.3.268.
-/

@[expose] public section

open scoped Topology
open MeasureTheory Set
namespace MetaMathlibExt
private theorem harmonic_den (a n : ℕ) (ha : 0 < a) :
    (∑ m ∈ Finset.Icc a n, (1 : ℚ) / m).den ∣ Nat.lcmUpto n := by
  refine (Finset.Rat.den_sum_dvd_lcm_den _ _).trans (Finset.lcm_dvd ?_)
  intro m hm
  obtain ⟨ham, hmn⟩ := Finset.mem_Icc.mp hm
  rw [one_div, Rat.inv_natCast_den_of_pos (ha.trans_le ham)]
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨ha.trans_le ham, hmn⟩)
private theorem rational_value (a n : ℕ) (h : a < n) :
    let q : ℚ := 1 / (n - a : ℕ) * ∑ m ∈ Finset.Icc (a + 1) n, 1 / (m : ℚ)
    0 < q ∧ q.den ∣ Nat.lcmUpto n ^ 2 := by
  dsimp
  have hd : 0 < n - a := Nat.sub_pos_of_lt h
  constructor
  · apply mul_pos
    · positivity
    · apply Finset.sum_pos
      · intro m hm
        have hm' := (Finset.mem_Icc.mp hm).1
        have : 0 < m := by omega
        positivity
      · exact ⟨n, Finset.mem_Icc.mpr ⟨h, le_rfl⟩⟩
  · refine (Rat.mul_den_dvd _ _).trans ?_
    rw [one_div, Rat.inv_natCast_den_of_pos hd, pow_two]
    apply Nat.mul_dvd_mul
    · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd, Nat.sub_le _ _⟩)
    · exact harmonic_den (a + 1) n (Nat.succ_pos _)
private theorem monomial_integral (n : ℕ) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ n) = 1 / (n + 1 : ℝ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp
private theorem series_summable (r s : ℕ) :
    Summable (fun k : ℕ => 1 / ((r + k + 1 : ℝ) * (s + k + 1 : ℝ))) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
  apply h.of_nonneg_of_le
  · intro k
    positivity
  · intro k
    rw [Nat.cast_add, Nat.cast_one]
    apply one_div_le_one_div_of_le
    · positivity
    · have hr : (k + 1 : ℝ) ≤ r + k + 1 := by linarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r]
      have hs : (k + 1 : ℝ) ≤ s + k + 1 := by linarith [show (0 : ℝ) ≤ s from Nat.cast_nonneg s]
      nlinarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r,
        show (0 : ℝ) ≤ s from Nat.cast_nonneg s, show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
private theorem integrand_series (r s : ℕ) (p : ℝ × ℝ)
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ => p.1 ^ (r + k) * p.2 ^ (s + k))
      (p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)) := by
  have hxy : 0 ≤ p.1 * p.2 := mul_nonneg hp.1.1.le hp.2.1.le
  have hxy' : p.1 * p.2 < 1 := by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have h := (hasSum_geometric_of_norm_lt_one
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hxy])).mul_left (p.1 ^ r * p.2 ^ s)
  simpa only [pow_add, mul_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
private theorem monomial_integrable (r s : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 ^ r * p.2 ^ s)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  have hx : IntegrableOn (fun x : ℝ => x ^ r) (Ioo (0 : ℝ) 1) :=
    (continuous_id.pow r).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hy : IntegrableOn (fun y : ℝ => y ^ s) (Ioo (0 : ℝ) 1) :=
    (continuous_id.pow s).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  change Integrable _ ((volume : Measure ℝ).prod volume |>.restrict _)
  rw [← Measure.prod_restrict]
  exact hx.mul_prod hy
private theorem monomial_prod_integral (r s : ℕ) :
    (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, p.1 ^ r * p.2 ^ s) =
      1 / ((r + 1 : ℝ) * (s + 1 : ℝ)) := by
  change (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, p.1 ^ r * p.2 ^ s
    ∂(volume : Measure ℝ).prod volume) = _
  rw [setIntegral_prod_mul (fun x : ℝ => x ^ r) (fun y : ℝ => y ^ s),
    monomial_integral, monomial_integral]
  simp [one_div, mul_comm]
private theorem monomial_nonneg (r s : ℕ) :
    0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)]
      (fun p : ℝ × ℝ => p.1 ^ r * p.2 ^ s) := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  exact mul_nonneg (pow_nonneg hp.1.1.le _) (pow_nonneg hp.2.1.le _)
private theorem integrand_nonneg (r s : ℕ) :
    0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)]
      (fun p : ℝ × ℝ => p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)) := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  have hxy : p.1 * p.2 < 1 := by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  exact div_nonneg (mul_nonneg (pow_nonneg hp.1.1.le _) (pow_nonneg hp.2.1.le _))
    (sub_nonneg.mpr hxy.le)
private theorem integrand_integrable (r s : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  refine ⟨?_, (hasFiniteIntegral_iff_ofReal (integrand_nonneg r s)).mpr ?_⟩
  · have hm : Measurable (fun p : ℝ × ℝ => p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)) := by
      fun_prop
    exact hm.aestronglyMeasurable
  calc
    (∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2))) =
        ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
          ∑' k : ℕ, ENNReal.ofReal (p.1 ^ (r + k) * p.2 ^ (s + k)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      rw [← (integrand_series r s p hp).tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg
        (fun k => mul_nonneg (pow_nonneg hp.1.1.le _) (pow_nonneg hp.2.1.le _))
        (integrand_series r s p hp).summable
    _ = ∑' k : ℕ, ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (p.1 ^ (r + k) * p.2 ^ (s + k)) :=
      lintegral_tsum (fun _ => by fun_prop)
    _ = ∑' k : ℕ, ENNReal.ofReal (1 / ((r + k + 1 : ℝ) * (s + k + 1 : ℝ))) := by
      apply tsum_congr
      intro k
      rw [← ofReal_integral_eq_lintegral_ofReal (monomial_integrable (r + k) (s + k))
        (monomial_nonneg (r + k) (s + k)), monomial_prod_integral]
      simp only [Nat.cast_add]
    _ < ⊤ := (series_summable r s).tsum_ofReal_lt_top
private theorem integral_series (r s : ℕ) :
    (∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
      x ^ r * y ^ s / (1 - x * y)) =
        ∑' k : ℕ, 1 / ((r + k + 1 : ℝ) * (s + k + 1 : ℝ)) := by
  have hi := integrand_integrable r s
  have hsum : Summable (fun k : ℕ => ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      ‖p.1 ^ (r + k) * p.2 ^ (s + k)‖) := by
    convert series_summable r s using 1
    ext k
    rw [integral_congr_ae ((monomial_nonneg (r + k) (s + k)).mono
      (fun _ hp => Real.norm_of_nonneg hp)), monomial_prod_integral]
    simp only [Nat.cast_add]
  have heq : (fun p : ℝ × ℝ => ∑' k : ℕ, p.1 ^ (r + k) * p.2 ^ (s + k)) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)]
      (fun p => p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact (integrand_series r s p hp).tsum_eq
  have h := integral_tsum_of_summable_integral_norm
    (fun k => monomial_integrable (r + k) (s + k)) hsum
  rw [integral_congr_ae heq] at h
  simp only [monomial_prod_integral, Nat.cast_add] at h
  rw [h]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  apply (integral_prod_symm
    (fun p : ℝ × ℝ => p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)) ?_).symm
  simpa only [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using hi
private theorem rectangle_limit (f : ℝ × ℝ → ℝ)
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :
    Filter.Tendsto (fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..p.2, ∫ x in (0 : ℝ)..p.1, f (x, y))
      ((𝓝[<] (1 : ℝ)) ×ˢ (𝓝[<] (1 : ℝ)))
      (𝓝 (∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f (x, y))) := by
  let R := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let A := fun p : ℝ × ℝ => Ioo (0 : ℝ) p.1 ×ˢ Ioo (0 : ℝ) p.2
  let L := (𝓝[<] (1 : ℝ)) ×ˢ (𝓝[<] (1 : ℝ))
  have hlim : Filter.Tendsto (fun p => ∫ z in R, (A p).indicator f z) L (𝓝 (∫ z in R, f z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖)
    · exact Filter.Eventually.of_forall
        (fun p => hf.1.indicator (measurableSet_Ioo.prod measurableSet_Ioo))
    · apply Filter.Eventually.of_forall
      intro p
      exact Filter.Eventually.of_forall (fun z => by
        by_cases hz : z ∈ A p <;> simp [Set.indicator, hz])
    · exact hf.norm
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
      have hx : ∀ᶠ p : ℝ × ℝ in L, z.1 < p.1 :=
        (Filter.tendsto_fst.mono_right nhdsWithin_le_nhds).eventually (eventually_gt_nhds hz.1.2)
      have hy : ∀ᶠ p : ℝ × ℝ in L, z.2 < p.2 :=
        (Filter.tendsto_snd.mono_right nhdsWithin_le_nhds).eventually (eventually_gt_nhds hz.2.2)
      apply tendsto_const_nhds.congr'
      filter_upwards [hx, hy] with p hp1 hp2
      have hmem : z ∈ A p := ⟨⟨hz.1.1, hp1⟩, ⟨hz.2.1, hp2⟩⟩
      exact (Set.indicator_of_mem hmem f).symm
  have hend : ∀ᶠ p : ℝ × ℝ in L, p ∈ R := by
    have h : ∀ᶠ a : ℝ in 𝓝[<] (1 : ℝ), a ∈ Ioo (0 : ℝ) 1 :=
      (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin
    exact h.prod_mk h
  have heq : ∀ᶠ p : ℝ × ℝ in L,
      (∫ z in R, (A p).indicator f z) = ∫ y in (0 : ℝ)..p.2, ∫ x in (0 : ℝ)..p.1, f (x, y) := by
    filter_upwards [hend] with p hp
    have hsub : A p ⊆ R := fun z hz =>
      ⟨⟨hz.1.1, hz.1.2.trans hp.1.2⟩, ⟨hz.2.1, hz.2.2.trans hp.2.2⟩⟩
    rw [integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      Measure.restrict_restrict_of_subset hsub]
    rw [intervalIntegral.integral_of_le hp.2.1.le]
    simp_rw [intervalIntegral.integral_of_le hp.1.1.le, integral_Ioc_eq_integral_Ioo]
    change (∫ z in A p, f z) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod_symm f (by
      simpa only [IntegrableOn, A, Measure.prod_restrict, Measure.volume_eq_prod]
        using hf.mono_set hsub)
  have hI : (∫ z in R, f z) = ∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f (x, y) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod_symm f (by
      simpa only [IntegrableOn, R, Measure.prod_restrict, Measure.volume_eq_prod] using hf)
  rw [hI] at hlim
  exact hlim.congr' heq
private theorem diagonal_series (r : ℕ) :
    (∑' k : ℕ, 1 / ((r + k + 1 : ℝ) * (r + k + 1 : ℝ))) =
      (riemannZeta 2).re - ∑ m ∈ Finset.Icc 1 r, (1 : ℝ) / (m : ℝ) ^ 2 := by
  let f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2
  have hs : Summable f := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hz : (riemannZeta 2).re = ∑' n : ℕ, f n := by
    have hc : riemannZeta 2 = Complex.ofReal (∑' n : ℕ, f n) := by
      have hz2 : riemannZeta 2 = ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 2 := by
        simpa only [Nat.cast_ofNat] using zeta_nat_eq_tsum_of_gt_one (by norm_num : 1 < (2 : ℕ))
      rw [hz2, Complex.ofReal_tsum]
      apply tsum_congr
      intro n
      simp [f]
    simpa only [Complex.ofReal_re] using congrArg Complex.re hc
  have hfin : (∑ n ∈ Finset.range (r + 1), f n) = ∑ n ∈ Finset.Icc 1 r, f n := by
    symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_Icc, Finset.mem_range] at *
      omega
    · intro n hn hnot
      have hn0 : n = 0 := by
        simp only [Finset.mem_range, Finset.mem_Icc, not_and_or] at *
        omega
      simp [hn0, f]
  have h := hs.sum_add_tsum_nat_add (r + 1)
  rw [hfin, ← hz] at h
  have ht : (∑' k : ℕ, 1 / ((r + k + 1 : ℝ) * (r + k + 1 : ℝ))) =
      ∑' k : ℕ, f (k + (r + 1)) := by
    apply tsum_congr
    intro k
    dsimp [f]
    push_cast
    congr 1
    ring
  rw [ht]
  linarith
private theorem off_diagonal_series (a b : ℕ) (hab : a < b) :
    (∑' k : ℕ, 1 / ((a + k + 1 : ℝ) * (b + k + 1 : ℝ))) =
      1 / (b - a : ℝ) * ∑ m ∈ Finset.Icc (a + 1) b, 1 / (m : ℝ) := by
  let g := fun k : ℕ => 1 / (b - a : ℝ) *
    ∑ m ∈ Finset.Icc (a + 1) b, 1 / (m + k : ℝ)
  have hd : (b - a : ℝ) ≠ 0 := by
    have h : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  have hg : ∀ k : ℕ, g k - g (k + 1) = 1 / ((a + k + 1 : ℝ) * (b + k + 1 : ℝ)) := by
    intro k
    dsimp [g]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have ht : (∑ m ∈ Finset.Icc (a + 1) b,
        (1 / (m + k : ℝ) - 1 / (m + (k + 1 : ℕ) : ℝ))) =
        1 / (a + k + 1 : ℝ) - 1 / (b + k + 1 : ℝ) := by
      have h := congrArg Neg.neg (Finset.sum_Icc_sub (by omega : a + 1 ≤ b)
        (fun m : ℕ => 1 / (m + k : ℝ)))
      rw [← Finset.sum_neg_distrib] at h
      simpa only [neg_sub, Nat.cast_add, Nat.cast_one,
        add_assoc, add_comm, add_left_comm] using h
    rw [ht]
    have ha : (a + k + 1 : ℝ) ≠ 0 := by positivity
    have hb : (b + k + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hd, ha, hb]
    ring
  have hsum : ∀ n : ℕ, (∑ k ∈ Finset.range n,
      1 / ((a + k + 1 : ℝ) * (b + k + 1 : ℝ))) = g 0 - g n := by
    intro n
    simp_rw [← hg]
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hzero : Filter.Tendsto g Filter.atTop (𝓝 0) := by
    have ht : Filter.Tendsto
        (fun k : ℕ => ∑ m ∈ Finset.Icc (a + 1) b, 1 / (m + k : ℝ))
        Filter.atTop (𝓝 (∑ m ∈ Finset.Icc (a + 1) b, (0 : ℝ))) := by
      apply tendsto_finsetSum
      intro m hm
      have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat m)
      simpa only [Function.comp_def, Nat.cast_add, add_comm, one_div] using h
    simpa only [Finset.sum_const_zero, mul_zero] using ht.const_mul (1 / (b - a : ℝ))
  have hlim := (tendsto_const_nhds (x := g 0) (f := Filter.atTop)).sub hzero
  simp only [sub_zero] at hlim
  have heq := tendsto_nhds_unique (series_summable a b).tendsto_sum_tsum_nat
    (Filter.Tendsto.congr (fun n => (hsum n).symm) hlim)
  simpa only [g, Nat.cast_zero, add_zero] using heq
private theorem integral_value (r s : ℕ) :
    (∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
      x ^ r * y ^ s / (1 - x * y)) =
      (if r = s then (riemannZeta 2).re - ∑ m ∈ Finset.Icc 1 r, (1 : ℝ) / (m : ℝ) ^ 2
      else (1 : ℝ) / |(r : ℝ) - (s : ℝ)| *
        ∑ m ∈ Finset.Icc (min r s + 1) (max r s), (1 : ℝ) / (m : ℝ)) := by
  rw [integral_series]
  split_ifs with h
  · subst s
    exact diagonal_series r
  · rcases lt_or_gt_of_ne h with hrs | hsr
    · have hc : (r : ℝ) < s := by exact_mod_cast hrs
      simpa only [min_eq_left hrs.le, max_eq_right hrs.le, abs_of_neg (sub_neg.mpr hc), neg_sub]
        using off_diagonal_series r s hrs
    · have hc : (s : ℝ) < r := by exact_mod_cast hsr
      have hsym : (∑' k : ℕ, 1 / ((r + k + 1 : ℝ) * (s + k + 1 : ℝ))) =
          ∑' k : ℕ, 1 / ((s + k + 1 : ℝ) * (r + k + 1 : ℝ)) := by
        apply tsum_congr
        intro k
        rw [mul_comm]
      rw [hsym]
      simpa only [min_eq_right hsr.le, max_eq_left hsr.le, abs_of_pos (sub_pos.mpr hc)]
        using off_diagonal_series s r hsr
private theorem rational_conclusion (r s : ℕ) (hrs : r ≠ s) :
    ∃ q : ℚ, 0 < q ∧
      ((1 : ℝ) / |(r : ℝ) - (s : ℝ)| *
        ∑ m ∈ Finset.Icc (min r s + 1) (max r s), (1 : ℝ) / (m : ℝ)) = (q : ℝ) ∧
      q.den ∣ Nat.lcmUpto (max r s) ^ 2 := by
  let a := min r s
  let b := max r s
  have hab : a < b := by omega
  let q : ℚ := 1 / (b - a : ℕ) * ∑ m ∈ Finset.Icc (a + 1) b, 1 / (m : ℚ)
  have hq := rational_value a b hab
  have hcast : ((b - a : ℕ) : ℝ) = |(r : ℝ) - (s : ℝ)| := by
    rcases lt_or_gt_of_ne hrs with h | h
    · have hc : (r : ℝ) < s := by exact_mod_cast h
      simp only [a, b, min_eq_left h.le, max_eq_right h.le, Nat.cast_sub h.le,
        abs_of_neg (sub_neg.mpr hc), neg_sub]
    · have hc : (s : ℝ) < r := by exact_mod_cast h
      simp only [a, b, min_eq_right h.le, max_eq_left h.le, Nat.cast_sub h.le,
        abs_of_pos (sub_pos.mpr hc)]
  refine ⟨q, hq.1, ?_, hq.2⟩
  dsimp [q]
  push_cast
  rw [hcast]

/-- **Denominator lemma for Beukers's double integral.** For natural numbers $r,s$, put
$I_{r,s} = \int_0^1\int_0^1 x^r y^s/(1-xy)\,dx\,dy$, using iterated Lebesgue integrals over
$(0,1)$. The integrand is integrable on $(0,1)^2$, and the integrals over $[0,a]\times[0,b]$
converge to $I_{r,s}$ as $a$ and $b$ independently tend to $1$ from below. With
$\zeta(2) = \operatorname{Re}(\mathrm{riemannZeta}(2))$, its value is
$\zeta(2)-\sum_{m=1}^r 1/m^2$ if $r=s$, and
$|r-s|^{-1}\sum_{m=\min(r,s)+1}^{\max(r,s)}1/m$ otherwise.
For $r\ne s$ there is a rational $q>0$ with $I_{r,s}=q$ whose reduced denominator divides
$d_{\max(r,s)}^2$, where $d_N=\operatorname{lcm}\{1,\ldots,N\}$ is `Nat.lcmUpto N` and $d_0=1$.
At $r=s=0$ the sum is empty and $I_{0,0}=\zeta(2)$.

Source: F. Beukers, *A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*,
Bulletin of the London Mathematical Society 11 (1979), no. 3, pp. 268–272, Lemma 1,
https://doi.org/10.1112/blms/11.3.268. -/
public theorem beukers_double_integral_denominator (r s : ℕ) :
    let f : ℝ × ℝ → ℝ := fun p => p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)
    let I : ℝ := ∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f (x, y)
    IntegrableOn f (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
      Filter.Tendsto (fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..p.2, ∫ x in (0 : ℝ)..p.1, f (x, y))
        ((𝓝[<] (1 : ℝ)) ×ˢ (𝓝[<] (1 : ℝ))) (𝓝 I) ∧
      I = (if r = s then
        (riemannZeta 2).re - ∑ m ∈ Finset.Icc 1 r, (1 : ℝ) / (m : ℝ) ^ 2
      else
        (1 : ℝ) / |(r : ℝ) - (s : ℝ)| *
          ∑ m ∈ Finset.Icc (min r s + 1) (max r s), (1 : ℝ) / (m : ℝ)) ∧
      (r ≠ s → ∃ q : ℚ, 0 < q ∧ I = (q : ℝ) ∧ q.den ∣ (Nat.lcmUpto (max r s)) ^ 2)
    := by
  dsimp only
  have hi := integrand_integrable r s
  refine ⟨hi, rectangle_limit _ hi, integral_value r s, ?_⟩
  intro hrs
  obtain ⟨q, hq, hval, hden⟩ := rational_conclusion r s hrs
  refine ⟨q, hq, ?_, hden⟩
  rw [integral_value, ite_eq_right hrs]
  exact hval

end MetaMathlibExt
