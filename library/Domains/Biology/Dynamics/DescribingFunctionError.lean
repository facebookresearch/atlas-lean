/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Total-variation error bound for describing function approximations

`partialFourierSum` truncates the Fourier series, and `meanSquareError` integrates
its squared residual over one period. For a real signal with frequency `ω₀ > 0`,
period `2π / ω₀`, and total variation at most the finite bound `V : ℝ≥0` on
`[-π / ω₀, π / ω₀]`, `fourierTail_error_bound` bounds the error by
`V² / (π ω₀ m)` for every `m ≥ 1`, including the first-harmonic case `m = 1`.

The proof bounds Fourier coefficients using a monotone decomposition and the
second mean-value theorem, then applies Parseval. Mathlib’s `sum_Ioc_inv_sq_le_sub` bounds
the one-sided finite sum of `1 / i²` over `Ioc m n` by `1/m - 1/n`, which bounds each half of
the reciprocal-square tail by `1/m`; adding the positive and negative halves gives `2/m`.

Sources: C. R. Giardina and P. M. Chirlian, "Bounds on the truncation error of periodic
signals", IEEE Transactions on Circuit Theory 19(2) (1972), 206–207; A. Dey
and S. Sen, "Describing function-based approximations of biomolecular systems", IET Systems
Biology 12(3) (2018), https://doi.org/10.1049/iet-syb.2017.0026, PMCID PMC8687285, Section 3,
Definition 1 and Theorem 1.
-/

@[expose] public section

namespace WantedExt.Biology.DescribingFunctionErrorWanted

open scoped BigOperators ENNReal NNReal

/-- Truncation of the Fourier series of `f : ℝ → ℂ` at frequency `ω₀ > 0` to the
first `m` harmonics: `fₘ(t) = ∑_{|n| ≤ m} Cₙ e^{inω₀t}`, where
`Cₙ = (1/T) ∫_{-T/2}^{T/2} f(t) e^{-inω₀t} dt` is the `n`-th Fourier coefficient of `f` on
`[-T/2, T/2]`, with period `T = 2π / ω₀`. For `m = 1` this is the first-harmonic
(describing-function) approximation. -/
noncomputable def partialFourierSum (f : ℝ → ℂ) (ω₀ : ℝ) (hω : 0 < ω₀) (m : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
    AddCircle.fourierCoeffOn (a := -(Real.pi / ω₀)) (b := Real.pi / ω₀)
        (by have := div_pos Real.pi_pos hω; linarith) f n *
      Complex.exp (Complex.I * (n : ℂ) * (ω₀ : ℂ) * (t : ℂ))

/-- Mean-square error `εₘ² = ‖f - fₘ‖₂²` of the `m`-harmonic truncation over one
period `T = 2π / ω₀`, for `ω₀ > 0`: the integral of the squared pointwise error
`|f(t) - fₘ(t)|²` over `[-T/2, T/2]`. -/
noncomputable def meanSquareError (f : ℝ → ℝ) (ω₀ : ℝ) (hω : 0 < ω₀) (m : ℕ) : ℝ :=
  let T : ℝ := 2 * Real.pi / ω₀
  ∫ t in (-T / 2)..(T / 2),
    ‖(f t : ℂ) - partialFourierSum (fun s => (f s : ℂ)) ω₀ hω m t‖ ^ 2

open MeasureTheory Set

private lemma bv_integral_le (f g H : ℝ → ℝ) (a b K : ℝ)
    (hab : a ≤ b) (hf : BoundedVariationOn f (Icc a b)) (hend : f b = f a)
    (hg : Continuous g)
    (hprim : ∀ x ∈ Icc a b, ∫ t in x..b, g t = H b - H x)
    (hzero : ∫ t in a..b, g t = 0) (hK : ∀ x ∈ Icc a b, |H x| ≤ K) :
    |∫ t in a..b, f t * g t| ≤ (eVariationOn f (Icc a b)).toReal * K := by
  obtain ⟨p, q, hp, hq, heq, hvar⟩ :=
    hf.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn'
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hdelta : p b - p a = q b - q a := by
    have h := hend
    rw [heq] at h
    simp only [Pi.sub_apply] at h
    linarith
  have hv := hvar a ha b hb
  rw [variationOnFromTo.eq_of_le _ _ hab, inter_self] at hv
  have hp' : MonotoneOn (fun t => p t - p a) (Icc a b) :=
    fun x hx y hy hxy => sub_le_sub_right (hp hx hy hxy) _
  have hq' : MonotoneOn (fun t => q t - q a) (Icc a b) :=
    fun x hx y hy hxy => sub_le_sub_right (hq hx hy hxy) _
  obtain ⟨x, hx, hpx⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
      hab (by simp) hp' (hg.intervalIntegrable a b)
  obtain ⟨y, hy, hqy⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
      hab (by simp) hq' (hg.intervalIntegrable a b)
  have hpi : IntervalIntegrable (fun t => (p t - p a) * g t) volume a b := by
    have hvp : BoundedVariationOn (fun t => p t - p a) (Icc a b) := by
      have h := hp'.eVariationOn_eq ha hb
      rw [inter_self] at h
      exact h.trans_ne ENNReal.ofReal_ne_top
    exact (hvp.intervalIntegrable (by rw [uIcc_of_le hab])).mul_continuousOn hg.continuousOn
  have hqi : IntervalIntegrable (fun t => (q t - q a) * g t) volume a b := by
    have hvq : BoundedVariationOn (fun t => q t - q a) (Icc a b) := by
      have h := hq'.eVariationOn_eq ha hb
      rw [inter_self] at h
      exact h.trans_ne ENNReal.ofReal_ne_top
    exact (hvq.intervalIntegrable (by rw [uIcc_of_le hab])).mul_continuousOn hg.continuousOn
  have hi : (∫ t in a..b, f t * g t) =
      (p b - p a) * (H y - H x) := by
    calc
      _ = ∫ t in a..b,
          ((p t - p a) * g t - (q t - q a) * g t) + (p a - q a) * g t := by
        apply intervalIntegral.integral_congr
        intro t _
        rw [heq]
        simp only [Pi.sub_apply]
        ring
      _ = ((∫ t in a..b, (p t - p a) * g t) -
          (∫ t in a..b, (q t - q a) * g t)) + (p a - q a) * ∫ t in a..b, g t := by
        rw [intervalIntegral.integral_add (hpi.sub hqi) ((hg.intervalIntegrable a b).const_mul _),
          intervalIntegral.integral_sub hpi hqi, intervalIntegral.integral_const_mul]
      _ = _ := by rw [hpx, hqy, hprim x hx, hprim y hy, hzero, ← hdelta]; ring
  have hd : 0 ≤ p b - p a := sub_nonneg.mpr (hp ha hb hab)
  rw [hi, abs_mul, abs_of_nonneg hd]
  calc
    _ ≤ (p b - p a) * (|H y| + |H x|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) hd
    _ ≤ (p b - p a) * (K + K) :=
      mul_le_mul_of_nonneg_left (add_le_add (hK y hy) (hK x hx)) hd
    _ = _ := by rw [← hv, ← hdelta]; ring

private lemma norm_fourierCoeffOn_le_variation (f : ℝ → ℝ) (a b : ℝ)
    (hab : a < b) (hf : BoundedVariationOn f (Icc a b)) (hend : f b = f a)
    (n : ℤ) (hn : n ≠ 0) :
    ‖AddCircle.fourierCoeffOn hab (fun t => (f t : ℂ)) n‖ ≤
      (eVariationOn f (Icc a b)).toReal / (2 * Real.pi * |(n : ℝ)|) := by
  let : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  let w : ℝ → ℂ := fun t => AddCircle.fourier (-n) (t : AddCircle (b - a))
  let P : ℝ → ℂ := fun t => ((b - a : ℝ) : ℂ) / (-2 * Real.pi * Complex.I * n) * w t
  have hw : Continuous w := (AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
  have hP (t : ℝ) : HasDerivAt P (w t) t :=
    has_antideriv_at_fourier_neg ⟨sub_pos.mpr hab⟩ hn t
  have hi : IntervalIntegrable (fun t => f t • w t) volume a b :=
    (hf.intervalIntegrable (by rw [uIcc_of_le hab.le])).smul_continuousOn hw.continuousOn
  obtain ⟨L, hL, hvalue⟩ := exists_dual_vector' ℝ (∫ t in a..b, f t • w t)
  have hnorm (t : ℝ) : ‖P t‖ = (b - a) / (2 * Real.pi * |(n : ℝ)|) := by
    simp only [P, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hab)]
    have hwn : ‖w t‖ = 1 := Circle.norm_coe _
    rw [hwn, mul_one]
    congr 1
    simp [abs_of_pos Real.pi_pos]
  have hendP : P b = P a := by
    have he : (b : AddCircle (b - a)) = (a : AddCircle (b - a)) := by
      simpa using AddCircle.coe_add_period (b - a) a
    simp only [P, w, he]
  have hLi (x : ℝ) : IntervalIntegrable (fun t => L (w t)) volume x b :=
    (L.continuous.comp hw).intervalIntegrable x b
  have hpint (x : ℝ) : ∫ t in x..b, L (w t) = L (P b) - L (P x) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => L.hasFDerivAt.comp_hasDerivAt t (hP t)) (hLi x)
  have hv := bv_integral_le f (fun t => L (w t)) (fun t => L (P t)) a b
    ((b - a) / (2 * Real.pi * |(n : ℝ)|)) hab.le hf hend (L.continuous.comp hw)
    (fun x _ => hpint x) (by rw [hpint a, hendP, sub_self]) (fun x _ => by
      calc |L (P x)| = ‖L (P x)‖ := (Real.norm_eq_abs _).symm
           _ ≤ ‖L‖ * ‖P x‖ := L.le_opNorm _
           _ = _ := by rw [hL, one_mul, hnorm])
  have he : L (∫ t in a..b, f t • w t) = ∫ t in a..b, f t * L (w t) := by
    rw [← L.intervalIntegral_comp_comm hi]
    simp only [map_smul, smul_eq_mul]
  have hvalue' : L (∫ t in a..b, f t • w t) = ‖∫ t in a..b, f t • w t‖ := by
    simpa using hvalue
  rw [← he, hvalue', abs_of_nonneg (norm_nonneg _)] at hv
  rw [fourierCoeffOn_eq_integral]
  have he' : (fun t : ℝ => AddCircle.fourier (-n) (t : AddCircle (b - a)) • (f t : ℂ)) =
      (fun t => f t • w t) := by
    funext t
    simp only [w, smul_eq_mul, Complex.real_smul]
    ring
  rw [he', norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (sub_pos.mpr hab))]
  calc
    _ ≤ (1 / (b - a)) * ((eVariationOn f (Icc a b)).toReal *
        ((b - a) / (2 * Real.pi * |(n : ℝ)|))) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by field_simp

private lemma memLp_bv (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : BoundedVariationOn f (Icc a b)) :
    MemLp (fun t => (f t : ℂ)) 2 (volume.restrict (Ioc a b)) := by
  let c : ℝ → ℝ := fun t => max a (min b t)
  have hc : Monotone c := fun x y hxy => max_le_max le_rfl (min_le_min le_rfl hxy)
  have hm : MapsTo c univ (Icc a b) := fun t _ =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcomp : BoundedVariationOn (f ∘ c) univ :=
    ne_top_of_le_ne_top hf (eVariationOn.comp_le_of_monotoneOn f c (hc.monotoneOn _) hm)
  have hmem : MemLp (f ∘ c) 2 (volume.restrict (Ioc a b)) := hcomp.memLp
  have hreal : MemLp (fun t => (f (c t) : ℂ)) 2 (volume.restrict (Ioc a b)) := hmem.ofReal
  apply hreal.ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [c, min_eq_right ht.2, max_eq_right ht.1.le]

private lemma residual_coeff (f : ℝ → ℂ) (a b : ℝ) (hab : a < b)
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) (s : Finset ℤ) (n : ℤ) :
    AddCircle.fourierCoeffOn hab (fun t => f t -
      ∑ j ∈ s, AddCircle.fourierCoeffOn hab f j * AddCircle.fourier j (t : AddCircle (b - a))) n =
      if n ∈ s then 0 else AddCircle.fourierCoeffOn hab f n := by
  classical
  let : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  let F := AddCircle.liftIoc (b - a) a f
  let G : AddCircle (b - a) → ℂ := fun x => ∑ j ∈ s, AddCircle.fourierCoeffOn hab f j * AddCircle.fourier j x
  have hF : MemLp F 2 AddCircle.haarAddCircle := by
    have h := hf
    rw [← add_sub_cancel a b] at h
    exact h.memLp_liftIoc.haarAddCircle
  have hiF : Integrable F AddCircle.haarAddCircle := hF.integrable (by norm_num)
  have hG : Continuous G := by fun_prop
  have hiG : Integrable G AddCircle.haarAddCircle :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : AddCircle.liftIoc (b - a) a
      (fun t => f t - ∑ j ∈ s, AddCircle.fourierCoeffOn hab f j * AddCircle.fourier j (t : AddCircle (b - a))) =
      F - G := by
    funext x
    change f ((AddCircle.equivIoc (b - a) a x : Ioc a (a + (b - a))) : ℝ) - _ = _
    simp only [AddCircle.liftIoc, Function.comp_apply, F, G, Pi.sub_apply]
    simp only [AddCircle.coe_equivIoc, Set.domRestrict_apply]
  have hGc : AddCircle.fourierCoeff G n = if n ∈ s then AddCircle.fourierCoeffOn hab f n else 0 := by
    have heG : G = ∑ j ∈ s, fun x => AddCircle.fourierCoeffOn hab f j * AddCircle.fourier j x := by
      ext x
      simp [G]
    rw [heG]
    rw [fourierCoeff.sum s _ (fun j _ =>
      ((AddCircle.fourier j).continuous.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))]
    simp only [Finset.sum_apply, fourierCoeff.const_mul]
    simp only [fourierCoeff_fourier, Pi.single_apply]
    simp [Finset.sum_ite_eq]
  change AddCircle.fourierCoeff _ n = _
  rw [he]
  have hsub : AddCircle.fourierCoeff (F - G) n = AddCircle.fourierCoeff F n - AddCircle.fourierCoeff G n := by
    simpa only [AddCircle.fourierCoeff, Pi.sub_apply, smul_sub] using
      integral_sub (hiF.fourier_smul (-n)) (hiG.fourier_smul (-n))
  rw [hsub, hGc]
  change AddCircle.fourierCoeffOn hab f n - (if n ∈ s then AddCircle.fourierCoeffOn hab f n else 0) = _
  split <;> simp_all

private lemma integral_fourier_residual (f : ℝ → ℂ) (a b : ℝ) (hab : a < b)
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) (s : Finset ℤ) :
    (∫ t in a..b, ‖f t - ∑ j ∈ s,
      AddCircle.fourierCoeffOn hab f j * AddCircle.fourier j (t : AddCircle (b - a))‖ ^ 2) =
      (b - a) * ∑' n : ℤ, (if n ∈ s then 0 else ‖AddCircle.fourierCoeffOn hab f n‖ ^ 2) := by
  classical
  let g : ℝ → ℂ := fun t => ∑ j ∈ s,
    AddCircle.fourierCoeffOn hab f j * AddCircle.fourier j (t : AddCircle (b - a))
  have hgcont : Continuous g := by fun_prop
  have hg : MemLp g 2 (volume.restrict (Ioc a b)) := by
    apply MemLp.of_bound hgcont.aestronglyMeasurable.restrict (∑ j ∈ s, ‖AddCircle.fourierCoeffOn hab f j‖)
    apply Filter.Eventually.of_forall
    intro t
    calc
      ‖g t‖ ≤ ∑ j ∈ s, ‖AddCircle.fourierCoeffOn hab f j * AddCircle.fourier j (t : AddCircle (b - a))‖ :=
        norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_mul, show ‖AddCircle.fourier j (t : AddCircle (b - a))‖ = 1 from Circle.norm_coe _, mul_one]
  have h := tsum_sq_fourierCoeffOn hab (hf.sub hg)
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  calc
    _ = (b - a) * ((b - a)⁻¹ • ∫ t in a..b, ‖(f - g) t‖ ^ 2) := by
      simp only [Pi.sub_apply, g, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    _ = (b - a) * ∑' n : ℤ, ‖AddCircle.fourierCoeffOn hab (f - g) n‖ ^ 2 := by rw [h]
    _ = _ := by
      congr 1
      apply tsum_congr
      intro n
      rw [show AddCircle.fourierCoeffOn hab (f - g) n =
        if n ∈ s then 0 else AddCircle.fourierCoeffOn hab f n from residual_coeff f a b hab hf s n]
      split <;> simp_all

private lemma reciprocal_sq_tail (m : ℕ) (hm : 1 ≤ m) :
    Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + m + 1) ^ 2) ∧
      ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + m + 1) ^ 2 ≤ 1 / (m : ℝ) := by
  have hb (N : ℕ) : ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + m + 1) ^ 2 ≤
      1 / (m : ℝ) := by
    calc
      _ = ∑ i ∈ Finset.Ioc m (m + N), ((i : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_bij (fun n _ => n + m + 1)
        · intro n hn
          simp only [Finset.mem_range] at hn
          simp only [Finset.mem_Ioc]
          omega
        · intro n₁ _ n₂ _ h
          omega
        · intro i hi
          simp only [Finset.mem_Ioc] at hi
          refine ⟨i - (m + 1), ?_, ?_⟩
          · simp only [Finset.mem_range]
            omega
          · omega
        · intro n _
          simp only [Nat.cast_add, Nat.cast_one, one_div]
      _ ≤ (m : ℝ)⁻¹ - ((m + N : ℕ) : ℝ)⁻¹ :=
        sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega) (by omega)
      _ ≤ (m : ℝ)⁻¹ := sub_le_self _ (by positivity)
      _ = _ := by rw [one_div]
  exact ⟨summable_of_sum_range_le (fun n => by positivity) hb,
    Real.tsum_le_of_sum_range_le (fun n => by positivity) hb⟩

private lemma two_sided_reciprocal_sq_tail (m : ℕ) (hm : 1 ≤ m) :
    Summable (fun n : ℤ => if n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) then (0 : ℝ)
      else 1 / (n : ℝ) ^ 2) ∧
    ∑' n : ℤ, (if n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) then (0 : ℝ)
      else 1 / (n : ℝ) ^ 2) ≤ 2 / (m : ℝ) := by
  classical
  let R : ℤ → ℝ := fun n => if n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) then 0 else 1 / (n : ℝ) ^ 2
  let q : ℕ → ℝ := fun n => 1 / ((n : ℝ) + m + 1) ^ 2
  obtain ⟨hq, hqb⟩ := reciprocal_sq_tail m hm
  have hepos (n : ℕ) : R (n + (m + 1) : ℕ) = q n := by
    have hn : ¬ ((n + (m + 1) : ℕ) : ℤ) ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
    dsimp only [R]
    rw [ite_eq_right hn]
    simp only [q, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one]
    congr 2; ring
  have heneg (n : ℕ) : R (-((n + m : ℕ) + 1 : ℤ)) = q n := by
    have hn : ¬ (-((n + m : ℕ) + 1 : ℤ)) ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add]
      omega
    dsimp only [R]
    rw [ite_eq_right hn]
    simp only [q, Int.cast_neg, Int.cast_add, Int.cast_natCast, Nat.cast_add,
      Int.cast_one, neg_sq]
  have hp : Summable (fun n : ℕ => R n) := (summable_nat_add_iff (m + 1)).mp
    (by simpa only [hepos] using hq)
  have hn : Summable (fun n : ℕ => R (-(n + 1))) := (summable_nat_add_iff m).mp
    (by simpa only [heneg] using hq)
  have hpsum : ∑' n : ℕ, R n = ∑' n : ℕ, q n := by
    have h := hp.sum_add_tsum_nat_add (m + 1)
    have hz : ∑ n ∈ Finset.range (m + 1), R n = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hmem : (n : ℤ) ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
        simp only [Finset.mem_Icc, Finset.mem_range] at *
        omega
      simp only [R, hmem, ↓reduceIte]
    simpa only [hz, hepos, zero_add] using h.symm
  have hnsum : ∑' n : ℕ, R (-(n + 1)) = ∑' n : ℕ, q n := by
    have h := hn.sum_add_tsum_nat_add m
    have hz : ∑ n ∈ Finset.range m, R (-(n + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hmem : (-(n + 1 : ℤ)) ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
        simp only [Finset.mem_Icc, Finset.mem_range] at *
        omega
      simp only [R, hmem, ↓reduceIte]
    simpa only [hz, heneg, zero_add] using h.symm
  refine ⟨hp.of_nat_of_neg_add_one hn, ?_⟩
  change ∑' n : ℤ, R n ≤ _
  rw [tsum_of_nat_of_neg_add_one hp hn, hpsum, hnsum]
  dsimp only [q]
  calc
    _ ≤ 1 / (m : ℝ) + 1 / (m : ℝ) := add_le_add hqb hqb
    _ = _ := by ring

/-- **Theorem 1 (Fourier tail bound for describing function approximations).**
Let `f : ℝ → ℝ` be periodic with frequency `ω₀ > 0` (period `T = 2π / ω₀`)
whose total variation over one period `[-T/2, T/2]` is at most `V`. Then the
mean-square error of the truncation to the first `m ≥ 1` harmonics satisfies
`εₘ² = ‖f - fₘ‖₂² ≤ V² / (π ω₀ m)`. In particular the describing-function
(first-harmonic) error obeys `ε₁² ≤ V² / (π ω₀)`.
The bound `V : ℝ≥0` is finite, so the hypothesis is the source's
bounded-variation setting, in which the Fourier integrals are genuine.

The total variation is Mathlib's `eVariationOn` over `[-T/2, T/2]`, the supremum over finite
partitions of the sums of `|f(x_{k+1}) - f(x_k)|`.

Sources: C. R. Giardina and P. M. Chirlian, "Bounds on the truncation error of periodic
signals", IEEE Transactions on Circuit Theory 19(2) (1972), 206–207, the bound itself; A. Dey
and S. Sen, "Describing function-based approximations of biomolecular systems", IET Systems
Biology 12(3) (2018), https://doi.org/10.1049/iet-syb.2017.0026, PMCID PMC8687285, Section 3,
Definition 1 and Theorem 1, which quotes it. -/
public theorem fourierTail_error_bound
    (f : ℝ → ℝ) (ω₀ : ℝ) (V : ℝ≥0) (hω : 0 < ω₀)
    (hper : Function.Periodic f (2 * Real.pi / ω₀))
    (hV : eVariationOn f (Set.Icc (-(Real.pi / ω₀)) (Real.pi / ω₀)) ≤ (V : ℝ≥0∞)) :
    (∀ m : ℕ, 1 ≤ m →
      meanSquareError f ω₀ hω m ≤ (V : ℝ) ^ 2 / (Real.pi * ω₀ * (m : ℝ))) ∧
      meanSquareError f ω₀ hω 1 ≤ (V : ℝ) ^ 2 / (Real.pi * ω₀)
    := by
  let a := -(Real.pi / ω₀)
  let b := Real.pi / ω₀
  have hab : a < b := by dsimp [a, b]; have := div_pos Real.pi_pos hω; linarith
  let : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  have hfinite : (V : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hf : BoundedVariationOn f (Icc a b) := ne_top_of_le_ne_top hfinite hV
  have hend : f b = f a := by
    have h := hper a
    have he : a + 2 * Real.pi / ω₀ = b := by dsimp [a, b]; ring
    simpa only [he] using h
  have hperiod : b - a = 2 * Real.pi / ω₀ := by dsimp [a, b]; ring
  have hvreal : (eVariationOn f (Icc a b)).toReal ≤ (V : ℝ) := by
    exact_mod_cast ENNReal.toReal_mono hfinite hV
  have hmem := memLp_bv f a b hab.le hf
  have hwave (n : ℤ) (t : ℝ) :
      Complex.exp (Complex.I * (n : ℂ) * (ω₀ : ℂ) * (t : ℂ)) =
        AddCircle.fourier n (t : AddCircle (b - a)) := by
    rw [fourier_coe_apply, hperiod]
    congr 1
    push_cast
    field_simp [hω.ne', Real.pi_ne_zero]
  have herr (m : ℕ) : meanSquareError f ω₀ hω m = (b - a) *
      ∑' n : ℤ, (if n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) then 0
        else ‖AddCircle.fourierCoeffOn hab (fun t => (f t : ℂ)) n‖ ^ 2) := by
    have he : partialFourierSum (fun t => (f t : ℂ)) ω₀ hω m =
        fun t : ℝ => ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          AddCircle.fourierCoeffOn hab (fun s => (f s : ℂ)) n * AddCircle.fourier n (t : AddCircle (b - a)) := by
      funext t
      simp only [partialFourierSum]
      apply Finset.sum_congr rfl
      intro n _
      rw [hwave]
    have ha : -(2 * Real.pi / ω₀) / 2 = a := by dsimp [a]; ring
    have hb : (2 * Real.pi / ω₀) / 2 = b := by dsimp [b]; ring
    simpa only [meanSquareError, ha, hb, he] using
      integral_fourier_residual (fun t => (f t : ℂ)) a b hab hmem
        (Finset.Icc (-(m : ℤ)) (m : ℤ))
  have hgeneral (m : ℕ) (hm : 1 ≤ m) :
      meanSquareError f ω₀ hω m ≤ (V : ℝ) ^ 2 / (Real.pi * ω₀ * (m : ℝ)) := by
    obtain ⟨hs, htail⟩ := two_sided_reciprocal_sq_tail m hm
    let c := (V : ℝ) ^ 2 / (2 * Real.pi) ^ 2
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hpoint (n : ℤ) :
        (if n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) then 0
          else ‖AddCircle.fourierCoeffOn hab (fun t => (f t : ℂ)) n‖ ^ 2) ≤
        c * (if n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) then 0 else 1 / (n : ℝ) ^ 2) := by
      by_cases hnmem : n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ)
      · simp only [hnmem, ↓reduceIte, mul_zero, le_refl]
      have hn : n ≠ 0 := by
        intro hn
        subst n
        simp only [Finset.mem_Icc] at hnmem
        omega
      have hcoef := (norm_fourierCoeffOn_le_variation f a b hab hf hend n hn).trans
        (div_le_div_of_nonneg_right hvreal (by positivity))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hcoef 2
      simp only [hnmem, ↓reduceIte]
      calc
        _ ≤ ((V : ℝ) / (2 * Real.pi * |(n : ℝ)|)) ^ 2 := hsq
        _ = _ := by dsimp [c]; rw [div_pow, mul_pow, sq_abs]; field_simp
    have hsum : (∑' n : ℤ, (if n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) then 0
        else ‖AddCircle.fourierCoeffOn hab (fun t => (f t : ℂ)) n‖ ^ 2)) ≤ c * (2 / (m : ℝ)) := by
      calc
        _ ≤ ∑' n : ℤ, c *
            (if n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) then 0 else 1 / (n : ℝ) ^ 2) :=
          Summable.tsum_le_tsum hpoint
            (Summable.of_nonneg_of_le (fun n => by split <;> positivity) hpoint (hs.mul_left c))
            (hs.mul_left c)
        _ = c * ∑' n : ℤ,
            (if n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) then 0 else 1 / (n : ℝ) ^ 2) :=
          tsum_mul_left
        _ ≤ _ := mul_le_mul_of_nonneg_left htail hc
    rw [herr]
    calc
      _ ≤ (b - a) * (c * (2 / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hab.le)
      _ = _ := by rw [hperiod]; dsimp [c]; field_simp
  refine ⟨hgeneral, ?_⟩
  simpa using hgeneral 1 le_rfl

end WantedExt.Biology.DescribingFunctionErrorWanted
