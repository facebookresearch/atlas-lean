/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Analysis.Fourier.AddCircle.FejerTheorem
import MathlibExt.Analysis.Fourier.CircleProduct
import MathlibExt.Analysis.Normed.Algebra.ExponentialLimit
import MathlibExt.NumberTheory.HarmonicValuation
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# Littlewood's lower bound for cosine sums

A bounded dual polynomial is constructed in frequency blocks. The damping factor at each
stage has only nonpositive frequencies, so it cannot introduce terms above the old cutoff.
-/

@[expose] public section

namespace MathlibExt.Analysis.LittlewoodL1ConjectureWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-4019`), CC BY 4.0 (Research Problems in Function Theory,
Problem 4.19). -/

open scoped BigOperators in
/-- Littlewood conjecture ([AMR-022-4019], Research Problems in Function
Theory, Problem 4.19): there exists an absolute constant `c > 0` such that
for every `k` and every distinct positive integers `n₁, …, nₖ`, the
integral of `|∑ i, cos (nᵢ * x)|` over `[0, 2π]` exceeds `c * log k`.
The source prints `cos (n₁ x)` in the sum; this is read as `cos (nᵢ x)`.
The source's Update 4.19 records that Konyagin and McGehee--Pigno--Smith
independently proved the conjecture. -/
def conjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k → ∀ n : Fin k → ℕ,
    (∀ i, 0 < n i) → Function.Injective n →
    c * Real.log (k : ℝ) < ∫ x in (0 : ℝ)..(2 * Real.pi), |∑ i, Real.cos ((n i : ℝ) * x)|

open AddCircle MeasureTheory Complex Finset
open scoped ComplexConjugate Topology

noncomputable section

private abbrev X := AddCircle (2 * Real.pi)
private local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
private abbrev A := C(X, ℂ)
private abbrev μ := haarAddCircle (T := 2 * Real.pi)
private abbrev χ (n : ℤ) : A := fourier n

private lemma cint {E : Type*} [NormedAddCommGroup E] {f : X → E} (h : Continuous f) :
    Integrable f μ := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def coeff (n : ℤ) : A →ₗ[ℂ] ℂ where
  toFun f := fourierCoeff f n
  map_add' f g := congrFun (fourierCoeff.add (cint f.continuous) (cint g.continuous)) n
  map_smul' c f := fourierCoeff.const_smul (⇑f) c n

private lemma coeff_char (n m : ℤ) : coeff n (χ m) = if n = m then 1 else 0 := by
  simp [coeff, χ, fourierCoeff_fourier, Pi.single_apply]

private lemma coeff_shift (n m : ℤ) (F : A) : coeff n (F * χ m) = coeff (n - m) F := by
  simpa [coeff, χ, mul_comm, sub_eq_add_neg] using fourierCoeff_modulate F (-m) n

private lemma coeff_mean (F : A) : coeff 0 F = ∫ x, F x ∂μ := by
  simp [coeff, fourierCoeff]

private lemma char_zero : χ 0 = 1 := ContinuousMap.ext fun _ => fourier_zero

private def cut (b : ℤ) : Submodule ℂ A := ⨅ (n : ℤ) (_ : b < n), (coeff n).ker

private lemma mem_cut {F : A} {b : ℤ} : F ∈ cut b ↔ ∀ n > b, coeff n F = 0 := by
  simp [cut, Submodule.mem_iInf]

-- A multiplier preserves every upper cutoff and acts on its top coefficient by its mean.
private def multiplier : Subalgebra ℂ A where
  carrier := {G | ∀ b (F : A), F ∈ cut b → F * G ∈ cut b ∧
    coeff b (F * G) = coeff b F * coeff 0 G}
  algebraMap_mem' c := by
    intro b F hF
    have hc : algebraMap ℂ A c = c • (1 : A) := Algebra.algebraMap_eq_smul_one c
    have h1 : coeff 0 (1 : A) = 1 := by simpa [char_zero] using coeff_char 0 0
    simpa [hc, mul_smul_comm, h1, mul_comm] using (cut b).smul_mem c hF
  add_mem' := by
    intro G H hG hH b F hF
    obtain ⟨hg, hg'⟩ := hG b F hF
    obtain ⟨hh, hh'⟩ := hH b F hF
    simp [mul_add, hg', hh', (cut b).add_mem hg hh]
  mul_mem' := by
    intro G H hG hH b F hF
    have hG0 : G ∈ cut 0 := by
      have h1 : (1 : A) ∈ cut 0 := mem_cut.mpr fun n hn => by
        simpa [char_zero, ne_of_gt hn] using coeff_char n 0
      simpa using (hG 0 1 h1).1
    obtain ⟨hg, hg'⟩ := hG b F hF
    obtain ⟨hh, hh'⟩ := hH b (F * G) hg
    exact ⟨by simpa only [← mul_assoc] using hh, by
      rw [← mul_assoc, hh', hg', (hH 0 G hG0).2, mul_assoc]⟩

private lemma char_mem {n : ℤ} (hn : n ≤ 0) : χ n ∈ multiplier := by
  intro b F hF
  constructor
  · exact mem_cut.mpr fun m hm => (coeff_shift m n F).trans (mem_cut.mp hF _ (by omega))
  · rw [coeff_shift, coeff_char]
    by_cases hz : n = 0
    · simp [hz]
    · simp [Ne.symm hz, mem_cut.mp hF (b - n) (by omega)]

private def foldChar (c : ℂ) (n : ℤ) : A :=
  if n ≤ 0 then c • χ n else conj c • χ (-n)

private lemma fold_mem (c : ℂ) (n : ℤ) : foldChar c n ∈ multiplier := by
  unfold foldChar
  split <;> apply multiplier.smul_mem <;> apply char_mem <;> omega

private lemma fold_re (c : ℂ) (n : ℤ) (x : X) :
    ((foldChar c n) x).re = (c * χ n x).re := by
  by_cases hn : n ≤ 0
  · simp [foldChar, hn, smul_eq_mul]
  · simp [foldChar, hn, χ, smul_eq_mul, ← map_mul]

-- Reflect positive modes of a Fejér polynomial without changing its real part.
private lemma exists_majorant (f : A) {d : ℝ} (hd : 0 < d) :
    ∃ H ∈ multiplier, (coeff 0 H).im = 0 ∧
      ∀ x, ‖f x‖ + d ≤ (H x).re ∧ (H x).re ≤ ‖f x‖ + 3 * d := by
  let u : A := ⟨fun x => ↑(‖f x‖ + 2 * d), by fun_prop⟩
  have hu := (Metric.tendstoUniformly_iff.mp (fejer_uniform_convergence u)) d hd
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hu
  let w : ℝ := ((N : ℝ) + 1)⁻¹
  let p : A := (w : ℂ) • ∑ k ∈ range (N + 1), ∑ n ∈ Icc (-(k : ℤ)) k,
    foldChar (fourierCoeff u n) n
  have hp : p ∈ multiplier := multiplier.toSubmodule.smul_mem _ <| multiplier.sum_mem fun _ _ =>
    multiplier.sum_mem fun n _ => fold_mem _ n
  have hpre (x : X) : (p x).re = (cesaroFourierMean (⇑u) N x).re := by
    have hw : ((N : ℂ) + 1)⁻¹ = (w : ℂ) := by simp [w]
    unfold cesaroFourierMean; rw [hw]
    simp [p, partialFourierSum, smul_eq_mul, Complex.mul_re, fold_re, χ]
  let q := algebraMap ℂ A (↑(coeff 0 p).im * I)
  have hq (x : X) : q x = ↑(coeff 0 p).im * I := rfl
  refine ⟨p - q, multiplier.sub_mem hp (multiplier.algebraMap_mem _), ?_, fun x => ?_⟩
  · have h1 : coeff 0 (1 : A) = 1 := by simpa [char_zero] using coeff_char 0 0
    simp [q, Algebra.algebraMap_eq_smul_one, h1]
  · have hdist := hN N le_rfl x
    rw [dist_eq_norm] at hdist
    have h := lt_of_le_of_lt (Complex.abs_re_le_norm _) hdist
    rw [abs_lt] at h
    change -d < (‖f x‖ + 2 * d) - (cesaroFourierMean (⇑u) N x).re ∧
      (‖f x‖ + 2 * d) - (cesaroFourierMean (⇑u) N x).re < d at h
    rw [ContinuousMap.sub_apply, Complex.sub_re, hq, hpre]
    simp only [Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero]
    constructor <;> linarith [h.1, h.2]

private lemma majorant_energy {H : A} (hm : H ∈ multiplier) (hi : (coeff 0 H).im = 0) :
    (∫ x, ‖H x‖ ^ 2 ∂μ) ≤ 2 * ∫ x, ((H x).re) ^ 2 ∂μ := by
  have hone : (1 : A) ∈ cut 0 := mem_cut.mpr fun n hn => by
    simpa [char_zero, ne_of_gt hn] using coeff_char n 0
  have hcut : H ∈ cut 0 := by simpa using (hm 0 1 hone).1
  have hmean := (hm 0 H hcut).2
  rw [coeff_mean (H * H)] at hmean
  have hr := congrArg Complex.re hmean
  have hir : (∫ x, ((H * H) x).re ∂μ) = (∫ x, (H * H) x ∂μ).re :=
    integral_re (cint (H * H).continuous)
  rw [← hir] at hr
  have heq (x : X) : ‖H x‖ ^ 2 = 2 * (H x).re ^ 2 - ((H * H) x).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, ContinuousMap.mul_apply, Complex.mul_re]
    ring
  simp_rw [heq]
  rw [integral_sub (cint (by fun_prop)) (cint (by fun_prop)), integral_const_mul, hr,
    Complex.mul_re, hi]
  nlinarith [sq_nonneg (coeff 0 H).re]

-- A sufficiently high power of 1 - H/M gives damping inside the polynomial algebra.
private lemma damping (f H : A) {d : ℝ} (hd : 0 < d) (hH : H ∈ multiplier)
    (hlt : ∀ x, ‖f x‖ + d ≤ (H x).re) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ G ∈ multiplier, ∀ x, ‖G x‖ ≤ 1 - ‖f x‖ / 2 ∧ ‖G x - 1‖ ≤ ‖H x‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (‖H‖ ^ 2 / d + 1)
  let M : ℝ := m
  have hK := div_nonneg (sq_nonneg ‖H‖) hd.le
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hMp : 0 < M := by linarith
  have hsize : ‖H‖ ^ 2 ≤ M * d := (div_le_iff₀ hd).mp (by dsimp [M]; linarith)
  let Q : A := 1 - ((M : ℂ)⁻¹) • H
  refine ⟨Q ^ m, multiplier.pow_mem (multiplier.sub_mem multiplier.one_mem
    (multiplier.toSubmodule.smul_mem _ hH)) _, fun x => ?_⟩
  let z := H x
  let t := ‖f x‖
  have ht : 0 ≤ t := norm_nonneg _
  have ht1 : t ≤ 1 := hf x
  have htM : 0 ≤ M - t := by linarith
  have hzsq : ‖z‖ ^ 2 ≤ M * d :=
    (pow_le_pow_left₀ (norm_nonneg _) (H.norm_coe_le_norm x) 2).trans hsize
  have hgap : t + d ≤ z.re := hlt x
  have hnorm : ‖(M : ℂ) - z‖ ^ 2 = M ^ 2 - 2 * M * z.re + ‖z‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hsmall : ‖(M : ℂ) - z‖ ≤ M - t := by
    nlinarith [mul_le_mul_of_nonneg_left hgap hMp.le, sq_nonneg t, norm_nonneg ((M : ℂ) - z)]
  have hq (y : X) : Q y = 1 - ((M : ℂ)⁻¹) * (H y) := rfl
  have hcast : (M : ℂ) ≠ 0 := by exact_mod_cast hMp.ne'
  have hqnorm : ‖Q x‖ ≤ 1 - t / M := by
    rw [hq, show (1 - (M : ℂ)⁻¹ * H x) = ((M : ℂ) - z) / (M : ℂ) by dsimp [z]; field_simp,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMp]
    exact (div_le_iff₀ hMp).mpr (by field_simp; nlinarith)
  have hq1 : ‖Q x‖ ≤ 1 := hqnorm.trans (by linarith [div_nonneg ht hMp.le])
  change ‖(Q x) ^ m‖ ≤ 1 - t / 2 ∧ ‖(Q x) ^ m - 1‖ ≤ ‖H x‖
  constructor
  · have hexp : 1 - t / M ≤ Real.exp (-t / M) := by
      simpa only [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-t / M)
    calc ‖(Q x) ^ m‖ = ‖Q x‖ ^ m := norm_pow _ _
      _ ≤ (Real.exp (-t / M)) ^ m := pow_le_pow_left₀ (norm_nonneg _) (hqnorm.trans hexp) _
      _ = Real.exp (-t) := by rw [← Real.exp_nat_mul]; congr 1; change M * (-t / M) = -t; field_simp
      _ ≤ 1 / (1 + t) := by rw [Real.exp_neg, ← one_div]; gcongr; linarith [Real.add_one_le_exp t]
      _ ≤ 1 - t / 2 := (div_le_iff₀ (by linarith)).mpr (by
        nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)])
  · calc ‖(Q x) ^ m - 1‖ ≤ M * ‖Q x - 1‖ := by
           simpa only [one_pow, norm_one, max_eq_right hq1, mul_one] using
             NormedSpace.norm_pow_sub_pow_le (Q x) 1 m
      _ = ‖H x‖ := by rw [hq]; simp [Complex.norm_real, abs_of_pos hMp, hMp.ne']

private def poly {ι : Type*} (s : Finset ι) (m : ι → ℤ) : A := ∑ i ∈ s, χ (m i)

private def test {ι : Type*} (s : Finset ι) (m : ι → ℤ) (F : A) : ℝ :=
  (∑ i ∈ s, coeff (m i) F).re

private lemma coeff_poly {ι : Type*} (s : Finset ι) (m : ι → ℤ) (n : ℤ) :
    coeff n (poly s m) = ∑ i ∈ s, if n = m i then 1 else 0 := by
  simp [poly, coeff_char]

private lemma poly_cut {ι : Type*} (s : Finset ι) (m : ι → ℤ) (b : ℤ)
    (hb : ∀ i ∈ s, m i ≤ b) : poly s m ∈ cut b := by
  refine mem_cut.mpr fun n hn => ?_
  rw [coeff_poly]
  exact sum_eq_zero fun i hi => ite_eq_right (ne_of_gt (lt_of_le_of_lt (hb i hi) hn))

private lemma poly_bound {ι : Type*} (s : Finset ι) (m : ι → ℤ) (x : X) :
    ‖poly s m x‖ ≤ s.card := by
  rw [poly, ContinuousMap.sum_apply]
  simpa [χ, fourier_apply, Circle.norm_coe] using norm_sum_le (s := s) (f := fun i => χ (m i) x)

private lemma pairing {ι : Type*} (s : Finset ι) (m : ι → ℤ) (F : A) :
    test s m F = ∫ x, (conj (poly s m x) * F x).re ∂μ := by
  have hc : ∀ i : ι, coeff (m i) F = ∫ x, conj (χ (m i) x) * F x ∂μ := by
    intro i
    simp [coeff, fourierCoeff, χ, smul_eq_mul]
  unfold test
  simp_rw [hc]
  rw [← integral_finsetSum s (fun i _ => cint (by fun_prop))]
  have hir := integral_re (𝕜 := ℂ)
    (cint (f := fun x => ∑ i ∈ s, conj (χ (m i) x) * F x) (by fun_prop))
  simp only [RCLike.re_to_complex] at hir
  rw [← hir]
  congr 1; funext x
  simp [poly, ContinuousMap.sum_apply, Finset.sum_mul]

private lemma self_test {ι : Type*} (s : Finset ι) (m : ι → ℤ) (hm : Set.InjOn m s) :
    test s m (poly s m) = s.card := by
  classical
  have h (i) (hi : i ∈ s) : coeff (m i) (poly s m) = 1 := by
    rw [coeff_poly, sum_eq_single i]
    · simp
    · intro j hj hji
      exact ite_eq_right fun he => hji (hm hi hj he).symm
    · simp [hi]
  simp [test, sum_congr rfl h]

private lemma energy_poly {ι : Type*} (s : Finset ι) (m : ι → ℤ) (hm : Set.InjOn m s) :
    (∫ x, ‖poly s m x‖ ^ 2 ∂μ) = s.card := by
  rw [← self_test s m hm, pairing]; congr 1; funext x
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]

private lemma harmonic_double (n : ℕ) : harmonic (2 * n + 1) ≤ harmonic n + 1 := by
  have hn : n ≤ 2 * n + 1 := by omega
  have hs : (∑ i ∈ Ico n (2 * n + 1), ((i : ℚ) + 1)⁻¹) ≤ 1 := by
    calc _ ≤ ∑ _i ∈ Ico n (2 * n + 1), ((n : ℚ) + 1)⁻¹ := by
           gcongr with i hi; exact_mod_cast (mem_Ico.mp hi).1
         _ = 1 := by simp [Nat.card_Ico, show 2 * n + 1 - n = n + 1 by omega]; field_simp
  calc harmonic (2 * n + 1) = harmonic n + ∑ i ∈ Ico n (2 * n + 1), ((i : ℚ) + 1)⁻¹ := by
         simpa [harmonic] using (sum_range_add_sum_Ico (fun i : ℕ => ((i : ℚ) + 1)⁻¹) hn).symm
       _ ≤ _ := by linarith only [hs]

private lemma harmonic_block (N : ℕ) : harmonic N ≤ harmonic (N / 64) + 6 := by
  let a := N / 64
  have h := MetaMathlibExt.harmonic_strictMono.monotone
    (show N ≤ 64 * a + 63 by dsimp [a]; omega)
  have h1 := harmonic_double a
  have h2 := harmonic_double (2 * a + 1)
  have h3 := harmonic_double (4 * a + 3)
  have h4 := harmonic_double (8 * a + 7)
  have h5 := harmonic_double (16 * a + 15)
  have h6 := harmonic_double (32 * a + 31)
  ring_nf at h h1 h2 h3 h4 h5 h6 ⊢
  change harmonic N ≤ 6 + harmonic a
  linarith

private lemma normalized_block {ι : Type*} (s : Finset ι) (m : ι → ℤ)
    (hm : Set.InjOn m s) :
    let B := (s.card : ℝ)
    let f : A := ((B⁻¹ : ℝ) : ℂ) • poly s m
    (∀ x, ‖f x‖ ≤ 1) ∧ ∃ G ∈ multiplier, (∀ x, ‖G x‖ ≤ 1 - ‖f x‖ / 2) ∧
      (∫ x, ‖1 - G x‖ ^ 2 ∂μ) ≤ 4 / B := by
  dsimp only
  rcases Nat.eq_zero_or_pos s.card with h0 | hs
  · obtain rfl : s = ∅ := Finset.card_eq_zero.mp h0
    exact ⟨fun x => by simp [poly], 1, multiplier.one_mem, fun x => by simp [poly], by simp⟩
  let B : ℝ := s.card
  let f : A := ((B⁻¹ : ℝ) : ℂ) • poly s m
  let d := B⁻¹ / 16
  have hB : 0 < B := by dsimp [B]; exact_mod_cast hs
  have hB1 : 1 ≤ B := by dsimp [B]; exact_mod_cast (show 1 ≤ s.card from hs)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 / 16 := by dsimp [d]; gcongr; simpa using (inv_anti₀ zero_lt_one hB1)
  have fnorm (x : X) : ‖f x‖ = B⁻¹ * ‖poly s m x‖ := by
    simp [f, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  have hf (x : X) : ‖f x‖ ≤ 1 := by
    rw [fnorm, ← div_eq_inv_mul]; exact (div_le_one hB).mpr (poly_bound _ _ _)
  have hf2 : (∫ x, ‖f x‖ ^ 2 ∂μ) = B⁻¹ := by
    simp_rw [fnorm, mul_pow]; rw [integral_const_mul, energy_poly s m hm]
    change B⁻¹ ^ 2 * B = B⁻¹; field_simp
  obtain ⟨H, hmH, hiH, hr⟩ := exists_majorant f hd
  obtain ⟨G, hG, hg⟩ := damping f H hd hmH (fun x => (hr x).1) hf
  refine ⟨hf, G, hG, fun x => (hg x).1, ?_⟩
  have hsq (x : X) : (H x).re ^ 2 ≤ ‖f x‖ ^ 2 + 8 * d := by
    have h0 := (hr x).1
    have h := (hr x).2
    calc _ ≤ (‖f x‖ + 3 * d) ^ 2 := by gcongr; linarith [norm_nonneg (f x)]
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (hf x) hd.le,
                 mul_le_mul_of_nonneg_right hd1 hd.le]
  have hhr := integral_mono (μ := μ) (cint (by fun_prop)) (cint (by fun_prop)) hsq
  rw [integral_add (cint (by fun_prop)) (integrable_const _), integral_const, hf2] at hhr
  simp only [probReal_univ, one_smul] at hhr
  have hGsq (x : X) : ‖1 - G x‖ ^ 2 ≤ ‖H x‖ ^ 2 := by
    rw [norm_sub_rev]; exact pow_le_pow_left₀ (norm_nonneg _) (hg x).2 2
  have hg2 := integral_mono (μ := μ) (cint (by fun_prop)) (cint (by fun_prop)) hGsq
  have hh := majorant_energy hmH hiH
  change (∫ x, ‖1 - G x‖ ^ 2 ∂μ) ≤ 4 / B
  dsimp [d] at hhr
  rw [div_eq_mul_inv]; linarith only [hg2, hh, hhr, inv_pos.mpr hB]

private lemma pairing_loss {ι : Type*} (s : Finset ι) (m : ι → ℤ) (hinj : Set.InjOn m s)
    (F G : A) (hF : ∀ x, ‖F x‖ ≤ 1) {B : ℝ}
    (hsize : 45 * (s.card : ℝ) ≤ B) (hG : (∫ x, ‖1 - G x‖ ^ 2 ∂μ) ≤ 4 / B) :
    test s m F ≤ test s m (F * G) + 3 / 10 := by
  rcases le_or_gt B 0 with hB0 | hB
  · have h0 : (s.card : ℝ) = 0 := le_antisymm (by linarith) (Nat.cast_nonneg _)
    obtain rfl : s = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast h0)
    norm_num [test]
  let P := poly s m
  have hpw (x : X) : (conj (P x) * F x).re ≤ (conj (P x) * (F * G) x).re +
      ((27 / (4 * B)) * ‖P x‖ ^ 2 + (B / 27) * ‖1 - G x‖ ^ 2) := by
    have hh : (conj (P x) * F x - conj (P x) * (F * G) x) = conj (P x) * F x * (1 - G x) := by
      rw [ContinuousMap.mul_apply]; ring
    have h := Complex.re_le_norm (conj (P x) * F x - conj (P x) * (F * G) x)
    rw [Complex.sub_re, hh, norm_mul, norm_mul, Complex.norm_conj] at h
    have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF x) (norm_nonneg (P x)))
      (norm_nonneg (1 - G x))
    have hy : ‖P x‖ * ‖1 - G x‖ ≤ 27 / (4 * B) * ‖P x‖ ^ 2 + B / 27 * ‖1 - G x‖ ^ 2 := by
      field_simp; nlinarith [sq_nonneg (27 * ‖P x‖ - 2 * B * ‖1 - G x‖)]
    linarith
  have hint := integral_mono (μ := μ) (cint (by fun_prop)) (cint (by fun_prop)) hpw
  rw [integral_add (cint (by fun_prop)) (cint (by fun_prop)),
    integral_add (cint (by fun_prop)) (cint (by fun_prop)), integral_const_mul, integral_const_mul,
    show (∫ x, ‖P x‖ ^ 2 ∂μ) = s.card from energy_poly s m hinj] at hint
  have ha : 27 / (4 * B) * (s.card : ℝ) ≤ 3 / 20 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hb := mul_le_mul_of_nonneg_left hG (show 0 ≤ B / 27 by positivity)
  have hbb : B / 27 * (4 / B) = 4 / 27 := by field_simp
  rw [hbb] at hb
  rw [pairing, pairing]
  dsimp only [P] at hint
  linarith only [hint, ha, hb]

private lemma test_add {ι : Type*} (s : Finset ι) (m : ι → ℤ) (F G : A) :
    test s m (F + G) = test s m F + test s m G := by simp [test, sum_add_distrib]

private lemma test_smul {ι : Type*} (s : Finset ι) (m : ι → ℤ) (c : ℝ) (F : A) :
    test s m ((c : ℂ) • F) = c * test s m F := by
  simp [test, ← Finset.mul_sum]

private lemma test_eq_subset {ι : Type*} (s t : Finset ι) (m : ι → ℤ) (F : A)
    (hst : s ⊆ t) (h : ∀ i ∈ t, i ∉ s → coeff (m i) F = 0) : test t m F = test s m F :=
  congrArg Complex.re (sum_subset hst h).symm

private lemma test_block {ι : Type*} (s t : Finset ι) (m : ι → ℤ) (hst : s ⊆ t)
    (hm : Set.InjOn m t) : test t m (poly s m) = s.card := by
  rw [← self_test s m (hm.mono hst)]
  apply test_eq_subset _ _ _ _ hst
  intro i hi his
  rw [coeff_poly]; apply sum_eq_zero; intro j hj
  exact ite_eq_right fun he => his ((hm hi (hst hj) he) ▸ hj)

-- Retain the lowest floor(N/64) frequencies. The new block gains 1/2 in the pairing,
-- loses at most 3/10 on the old block, and adds at most 6 to the harmonic sum.
private lemma dual_exists (N : ℕ) (m : ℕ → ℤ) (hm : Set.InjOn m (Set.Iio N)) :
    ∃ F : A, (∀ x, ‖F x‖ ≤ 1) ∧ (harmonic N : ℝ) / 30 ≤ test (range N) m F ∧
      ∀ b, (∀ j < N, m j ≤ b) → F ∈ cut b := by
  -- The original induction, for strictly increasing enumerations.
  have dual_exists_mono (N : ℕ) (m : ℕ → ℤ) (hm : StrictMonoOn m (Set.Iio N)) :
      ∃ F : A, (∀ x, ‖F x‖ ≤ 1) ∧ (harmonic N : ℝ) / 30 ≤ test (range N) m F ∧
        ∀ b, (∀ j < N, m j ≤ b) → F ∈ cut b := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      by_cases hzero : N = 0
      · subst N; exact ⟨0, by simp, by simp [test], fun b _ => (cut b).zero_mem⟩
      let a := N / 64
      have ha : a < N := by dsimp [a]; omega
      let s := Ico a N
      have hsub : s ⊆ range N := fun i hi => mem_range.mpr (mem_Ico.mp hi).2
      have hinj : Set.InjOn m (range N) := by simpa only [coe_range] using hm.injOn
      have hcard : s.card = N - a := Nat.card_Ico _ _
      have hc : 0 < s.card := by omega
      let B : ℝ := s.card
      have hB : 0 < B := by dsimp [B]; exact_mod_cast hc
      have hsize : 45 * ((range a).card : ℝ) ≤ B := by
        change 45 * ((range a).card : ℝ) ≤ (s.card : ℝ)
        exact_mod_cast (show 45 * (range a).card ≤ s.card by
          rw [card_range, hcard]; dsimp [a]; omega)
      let f : A := ((B⁻¹ : ℝ) : ℂ) • poly s m
      obtain ⟨F, hF, hFt, hcut⟩ := ih a ha (hm.mono (Set.Iio_subset_Iio ha.le))
      obtain ⟨_, G, hmG, hG, hGE⟩ := normalized_block s m (hinj.mono hsub)
      let L : A := F * G + ((1 / 2 : ℝ) : ℂ) • f
      have hFG (b : ℤ) (hb : ∀ j < a, m j ≤ b) := (hmG b F (hcut b hb)).1
      refine ⟨L, fun x => ?_, ?_, fun b hb => ?_⟩
      · calc ‖L x‖ ≤ ‖F x * G x‖ + ‖((1 / 2 : ℝ) : ℂ) • f x‖ := norm_add_le _ _
             _ ≤ 1 * ‖G x‖ + 1 / 2 * ‖f x‖ := by
               rw [norm_mul, norm_smul]; gcongr <;> first | exact hF x | norm_num
             _ ≤ 1 := by have hx : ‖G x‖ ≤ 1 - ‖f x‖ / 2 := hG x; linarith
      · have hout : test (range N) m (F * G) = test (range a) m (F * G) := by
          apply test_eq_subset _ _ _ _ (range_mono ha.le)
          intro i hi hin
          rw [mem_range] at hi hin
          apply mem_cut.mp (hFG (m a - 1) (fun j hj => by have := hm (lt_trans hj ha) ha hj; omega))
          have hi' : a ≤ i := by omega
          have := hm.monotoneOn (show a ∈ Set.Iio N from ha) (show i ∈ Set.Iio N from hi) hi'; omega
        have hunit : test (range N) m f = 1 := by
          change test (range N) m (((B⁻¹ : ℝ) : ℂ) • poly s m) = 1
          rw [test_smul, test_block s (range N) m hsub hinj]; change B⁻¹ * B = 1; field_simp
        have hloss := pairing_loss (range a) m (hinj.mono (range_mono ha.le)) F G hF hsize hGE
        have hblock : (harmonic N : ℝ) ≤ (harmonic a : ℝ) + 6 := by
          dsimp [a]; exact_mod_cast harmonic_block N
        change (harmonic N : ℝ) / 30 ≤ test (range N) m (F * G + ((1 / 2 : ℝ) : ℂ) • f)
        rw [test_add, test_smul, hunit, hout]; linarith
      · apply (cut b).add_mem (hFG b fun j hj => hb j (lt_trans hj ha))
        change ((1 / 2 : ℝ) : ℂ) • (((B⁻¹ : ℝ) : ℂ) • poly s m) ∈ cut b
        apply (cut b).smul_mem; apply (cut b).smul_mem
        exact poly_cut s m b fun j hj => hb j (mem_Ico.mp hj).2
  classical
  -- Enumerate the frequency set increasingly; the test and the cutoffs only see the set.
  let s := (range N).image m
  have hinj : Set.InjOn m (range N) := by simpa only [coe_range] using hm
  have hcard : s.card = N := by rw [card_image_of_injOn hinj, card_range]
  let e := s.orderIsoOfFin hcard
  let m' (j : ℕ) : ℤ := if hj : j < N then (e ⟨j, hj⟩ : ℤ) else 0
  have hm' : StrictMonoOn m' (Set.Iio N) := by
    intro i hi j hj hij
    change i < N at hi
    change j < N at hj
    simpa [m', hi, hj] using (show (e ⟨i, hi⟩ : ℤ) < (e ⟨j, hj⟩ : ℤ) from e.strictMono hij)
  have hmem (j : ℕ) (hj : j < N) : m' j ∈ s := by
    simp only [m', hj, ↓reduceDIte]; exact (e _).property
  obtain ⟨F, hF, ht, hc⟩ := dual_exists_mono N m' hm'
  refine ⟨F, hF, ?_, fun b hb => hc b fun j hj => ?_⟩
  · have h1 : ∑ j ∈ range N, coeff (m j) F = ∑ z ∈ s, coeff z F :=
      (sum_image (f := fun z => coeff z F) hinj).symm
    have h2 : ∑ j ∈ range N, coeff (m' j) F = ∑ z ∈ s, coeff z F := by
      apply sum_bij (fun j _ => m' j)
      · intro j hj; exact hmem j (mem_range.mp hj)
      · intro i hi j hj h; exact hm'.injOn (mem_range.mp hi) (mem_range.mp hj) h
      · intro z hz; let i := e.symm ⟨z, hz⟩
        exact ⟨i.val, mem_range.mpr i.isLt, by simp [m', i.isLt, i]⟩
      · intros; rfl
    have : test (range N) m F = test (range N) m' F := by
      unfold test; rw [h1, h2]
    rw [this]; exact ht
  · obtain ⟨i, hi, hieq⟩ := mem_image.mp (hmem j hj)
    rw [← hieq]; exact hb i (mem_range.mp hi)

private lemma lower_finset (s : Finset ℤ) :
    (harmonic s.card : ℝ) / 30 ≤ ∫ x, ‖poly s id x‖ ∂μ := by
  let e := s.orderIsoOfFin rfl
  let m (j : ℕ) := if hj : j < s.card then (e ⟨j,hj⟩ : ℤ) else 0
  have hm : StrictMonoOn m (Set.Iio s.card) := by
    intro i hi j hj hij
    change i < s.card at hi
    change j < s.card at hj
    simpa [m, hi, hj] using (show (e ⟨i,hi⟩ : ℤ) < (e ⟨j,hj⟩ : ℤ) from e.strictMono hij)
  obtain ⟨F, hF, htest, _⟩ := dual_exists s.card m hm.injOn
  have hpoly : poly (range s.card) m = poly s id := by
    unfold poly; apply sum_bij (fun j hj => m j)
    · intro j hj; simp only [m, dite_eq_left (mem_range.mp hj)]; exact (e _).property
    · intro i hi j hj h; exact hm.injOn (mem_range.mp hi) (mem_range.mp hj) h
    · intro n hn; let i := e.symm ⟨n,hn⟩
      exact ⟨i.val, mem_range.mpr i.isLt, by simp [m, i.isLt, i]⟩
    · intros; rfl
  rw [pairing, hpoly] at htest
  refine htest.trans (integral_mono (cint (by fun_prop)) (cint (by fun_prop)) (fun x => ?_))
  calc _ ≤ ‖conj (poly s id x) * F x‖ := Complex.re_le_norm _
       _ ≤ ‖poly s id x‖ := by rw [norm_mul, Complex.norm_conj]; simpa using
                                 mul_le_mul_of_nonneg_left (hF x) (norm_nonneg (poly s id x))

private lemma cos_character (m : ℕ) (x : ℝ) :
    χ (m : ℤ) (x : X) + χ (-(m : ℤ)) (x : X) = ↑(2 * Real.cos ((m : ℝ) * x)) := by
  have he : χ (m : ℤ) (x : X) = Complex.exp (↑((m : ℝ) * x) * I) := by
    rw [χ, fourier_coe_apply]; congr 1; push_cast; field_simp [Real.pi_ne_zero]
  have hn : χ (-(m : ℤ)) (x : X) = conj (χ m (x : X)) := fourier_neg
  rw [hn, he, Complex.exp_mul_I]
  generalize ((m : ℝ) * x) = θ
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp
  ring

private lemma signed_bound (k : ℕ) (n : Fin k → ℕ) (hp : ∀ i, 0 < n i) (hi : Function.Injective n) :
    (harmonic (2 * k) : ℝ) / 30 ≤
      (1 / Real.pi) * ∫ x in (0 : ℝ)..2 * Real.pi, |∑ i, Real.cos ((n i : ℝ) * x)| := by
  classical
  let v (i : Fin k) : ℤ := n i
  let p := univ.image v
  let q := univ.image fun i => -v i
  have hv : Function.Injective v := fun i j h => hi (by dsimp [v] at h; exact_mod_cast h)
  have hw : Function.Injective (fun i => -v i) := fun i j h => hv (neg_inj.mp h)
  have hd : Disjoint p q := by
    rw [Finset.disjoint_left]; intro z hz hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    obtain ⟨j, _, hh⟩ := mem_image.mp hn
    have h1 : 0 < v i := by dsimp [v]; exact_mod_cast hp i
    have h2 : 0 < v j := by dsimp [v]; exact_mod_cast hp j
    omega
  have hc : (p ∪ q).card = 2 * k := by
    rw [card_union_of_disjoint hd, card_image_of_injective _ hv, card_image_of_injective _ hw]
    simp; omega
  have hs (x : ℝ) : ‖poly (p ∪ q) id (x : X)‖ = 2 * |∑ i, Real.cos ((n i : ℝ) * x)| := by
    have ha : poly (p ∪ q) id (x : X) = ↑(2 * ∑ i, Real.cos ((n i : ℝ) * x)) := by
      simp only [poly, sum_union hd, id_eq]
      rw [sum_image hv.injOn, sum_image hw.injOn, ← sum_add_distrib, Finset.mul_sum]
      push_cast
      rw [ContinuousMap.sum_apply]
      apply sum_congr rfl; intro i _
      simpa [v, Complex.ofReal_mul] using cos_character (n i) x
    rw [ha, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hh := lower_finset (p ∪ q)
  rw [hc, AddCircle.integral_haarAddCircle] at hh
  have he : (∫ x : X, ‖poly (p ∪ q) id x‖) =
      ∫ x in (0 : ℝ)..2 * Real.pi, ‖poly (p ∪ q) id (x : X)‖ := by
    simpa using (AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun x : X => ‖poly (p ∪ q) id x‖)).symm
  rw [he] at hh; simp_rw [hs] at hh
  rw [intervalIntegral.integral_const_mul, smul_eq_mul] at hh
  convert hh using 1; field_simp

-- Carried source audit `AMR-022-4019` (see the Moved/ record).

/--
Resolved true: Hayman-Lingham Problem 4.19 (printed with the n_1-for-n_i typo) and Update 4.19:
solved independently by Konyagin and by McGehee-Pigno-Smith. Encyclopedia of Mathematics
confirms the exponential-sum form int |sum_k e^{i m_k x}| > C log n was settled affirmatively by
both in 1981. The cosine form follows: sum cos(n_i x) = (1/2) sum over 2k distinct frequencies
+-n_i, so the integral is >= (C/2) log(2k); strict '>' with k=1 holds since log 1 = 0 < 4. Lean
has c>0 existential, all k>0, injective positive n. Polarity holds. This records external
mathematics; no external Lean proof was replayed or imported by this migration. Source:
Hayman-Lingham, Research Problems in Function Theory, Problem 4.19 and Update 4.19,
https://arxiv.org/abs/1809.07200v2; Encyclopedia of Mathematics, Littlewood problem,
https://encyclopediaofmath.org/wiki/Littlewood_problem; McGehee, Pigno, Smith, Ann. of Math. 113
(1981) 613-618, https://doi.org/10.2307/2007000. Moved from
`OpenConjectures/Analysis/LittlewoodL1Conjecture`.
-/
public theorem conjecture_holds : conjecture := by
  refine ⟨Real.pi/30, by positivity, fun k hk n hp hi => ?_⟩
  have hs := signed_bound k n hp hi
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hstrict : Real.log (k : ℝ) < Real.log ((2 * k + 1 : ℕ) : ℝ) := by
    apply Real.strictMonoOn_log hk' (show 0 < ((2 * k + 1 : ℕ) : ℝ) by positivity)
    push_cast; linarith
  have hm := lt_of_lt_of_le hstrict (log_add_one_le_harmonic (2 * k))
  rw [one_div, ← div_eq_inv_mul] at hs
  have := (le_div_iff₀ Real.pi_pos).mp hs
  nlinarith [mul_lt_mul_of_pos_right hm Real.pi_pos]

end
end MathlibExt.Analysis.LittlewoodL1ConjectureWanted
