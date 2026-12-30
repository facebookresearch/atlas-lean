/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Fejer

import Mathlib.Tactic

/-!
# Smoothing by the Fejér kernel

Convolution with the Fejér kernel in terms of Fourier modes, an `L²` bound for trigonometric
polynomials with Fejér weights, and convergence of the smoothed functions, uniformly for a
continuous function and in `L¹` for an integrable one.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ENNReal Real ComplexConjugate

variable {d N K : ℕ}

/-- Convolution of a function on the torus with the product Fejér kernel. -/
noncomputable def smooth (K : ℕ) (f : Torus d → ℝ) (u : Torus d) : ℝ :=
  ∫ w, fejer K (u - w) * f w ∂torusVolume d

/-- Continuous functions on the torus are integrable. -/
theorem integrable_of_continuous {E : Type*} [NormedAddCommGroup E] {f : Torus d → E}
    (hf : Continuous f) : Integrable f (torusVolume d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- An integrable function times a translate of the Fejér kernel is integrable. -/
theorem integrable_fejer_mul (K : ℕ) {f : Torus d → ℝ} (hf : Integrable f (torusVolume d))
    (u : Torus d) : Integrable (fun w => fejer K (u - w) * f w) (torusVolume d) := by
  refine hf.bdd_mul (c := (K : ℝ) ^ d) ?_ (Eventually.of_forall fun w => ?_)
  · exact ((continuous_fejer K).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (fejer_nonneg _ _)]
    exact fejer_le _ _

/-- An integrable function times a real Fourier mode is integrable. -/
theorem integrable_mode_mul (k : Fin d → ℤ) (σ : Bool) {f : Torus d → ℝ}
    (hf : Integrable f (torusVolume d)) :
    Integrable (fun w => mode k σ w * f w) (torusVolume d) :=
  hf.bdd_mul (c := 1) (mode k σ).continuous.aestronglyMeasurable
    (Eventually.of_forall fun w => abs_mode_le k σ w)

/-- The smoothing of an integrable function is a Fejér-weighted sum of its Fourier modes. -/
theorem smooth_eq (K : ℕ) {f : Torus d → ℝ} (hf : Integrable f (torusVolume d)) (u : Torus d) :
    smooth K f u = (1 / K : ℝ) ^ d * ∑ P : Fin d → Fin K × Fin K, ∑ σ,
      mode (freq P) σ u * ∫ w, mode (freq P) σ w * f w ∂torusVolume d := by
  simp only [smooth, fejer_sub_eq, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ fun P _ => ?_]
  · congr 1
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [integral_finsetSum _ fun σ _ => (integrable_mode_mul _ _ hf).const_mul _]
    exact Finset.sum_congr rfl fun σ _ => integral_const_mul _ _
  · exact integrable_finsetSum _ fun σ _ => (integrable_mode_mul _ _ hf).const_mul _

/-- The smoothing of a nonnegative function is nonnegative. -/
theorem smooth_nonneg (K : ℕ) {f : Torus d → ℝ} (hf : ∀ u, 0 ≤ f u) (u : Torus d) :
    0 ≤ smooth K f u :=
  integral_nonneg fun w => mul_nonneg (fejer_nonneg _ _) (hf w)

/-- Smoothing is monotone on integrable functions. -/
theorem smooth_mono (K : ℕ) {f h : Torus d → ℝ} (hf : Integrable f (torusVolume d))
    (hh : Integrable h (torusVolume d)) (hfh : ∀ u, f u ≤ h u) (u : Torus d) :
    smooth K f u ≤ smooth K h u :=
  integral_mono (integrable_fejer_mul K hf u) (integrable_fejer_mul K hh u) fun w =>
    mul_le_mul_of_nonneg_left (hfh w) (fejer_nonneg _ _)

/-- For `K > 0`, smoothing fixes the constants. -/
theorem smooth_const (hK : 0 < K) (c : ℝ) (u : Torus d) :
    smooth K (fun _ => c) u = c := by
  rw [smooth, integral_mul_const, integral_fejer_sub hK, one_mul]

/-- For `K > 0`, an upper bound of an integrable function also bounds its smoothing. -/
theorem smooth_le (hK : 0 < K) {f : Torus d → ℝ} (hf : Integrable f (torusVolume d)) {A : ℝ}
    (hA : ∀ u, f u ≤ A) (u : Torus d) : smooth K f u ≤ A :=
  (smooth_mono K hf (integrable_const A) hA u).trans_eq (smooth_const hK A u)

/-- The smoothing of an integrable function is continuous. -/
theorem continuous_smooth (K : ℕ) {f : Torus d → ℝ} (hf : Integrable f (torusVolume d)) :
    Continuous (smooth K f) := by
  have h1 : smooth K f = fun u => (1 / K : ℝ) ^ d * ∑ P : Fin d → Fin K × Fin K, ∑ σ,
      mode (freq P) σ u * ∫ w, mode (freq P) σ w * f w ∂torusVolume d :=
    funext fun u => smooth_eq K hf u
  rw [h1]
  fun_prop

section Orthogonality

/-- The product of `mFourier k` with the conjugate of `mFourier l` is `mFourier (k - l)`. -/
theorem mFourier_mul_conj (k l : Fin d → ℤ) (u : Torus d) :
    mFourier k u * conj (mFourier l u) = mFourier (k - l) u := by
  rw [sub_eq_add_neg, mFourier_add, mFourier_neg]

private theorem integral_norm_sq_sum_mFourier {ι : Type*} [Fintype ι] (k : ι → Fin d → ℤ)
    (hk : Function.Injective k) (a : ι → ℂ) :
    ∫ u, ‖∑ i, a i * mFourier (k i) u‖ ^ 2 ∂torusVolume d = ∑ i, ‖a i‖ ^ 2 := by
  classical
  have h1 : ((∫ u, ‖∑ i, a i * mFourier (k i) u‖ ^ 2 ∂torusVolume d : ℝ) : ℂ) =
      ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have h2 : ∀ u : Torus d, ((‖∑ i, a i * mFourier (k i) u‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, a i * conj (a j) * mFourier (k i - k j) u := by
      intro u
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← mFourier_mul_conj, map_mul]
      ring
    simp only [h2]
    rw [integral_finsetSum _ fun i _ => integrable_of_continuous (by fun_prop)]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_of_continuous (by fun_prop),
      Finset.sum_eq_single i]
    · rw [integral_const_mul, sub_self, mFourier_zero, Complex.mul_conj']
      simp
    · intro j _ hj
      rw [integral_const_mul, integral_mFourier, mul_zero]
      exact fun h => hj (hk (sub_eq_zero.1 h)).symm
    · simp
  exact_mod_cast h1

/-- For `K > 0`, the weighted squares of the coefficients bound a Fejér-weighted sum in `L²`. -/
theorem integral_sq_sum_modes_le (hK : 0 < K) (Y : (Fin d → ℤ) → Bool → ℝ) :
    ∫ u, ((1 / K : ℝ) ^ d * ∑ P : Fin d → Fin K × Fin K, ∑ σ,
      mode (freq P) σ u * Y (freq P) σ) ^ 2 ∂torusVolume d ≤
      (1 / K : ℝ) ^ d * ∑ P : Fin d → Fin K × Fin K, ∑ σ, Y (freq P) σ ^ 2 := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  set c : (Fin d → ℤ) → ℂ := fun k => (Y k true : ℂ) - (Y k false : ℂ) * Complex.I
  set l : (Fin d → Fin K) → (Fin d → Fin K) → Fin d → ℤ :=
    fun J I i => ((I i : ℕ) : ℤ) - ((J i : ℕ) : ℤ)
  have hsum : ∀ {β : Type} [AddCommMonoid β] (F : (Fin d → ℤ) → β),
      ∑ P : Fin d → Fin K × Fin K, F (freq P) = ∑ J, ∑ I, F (l J I) := by
    intro β _ F
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Fin K) fun _ => Fin K)
      _ _ fun P => rfl
  have hre : ∀ (k : Fin d → ℤ) (u : Torus d), ∑ σ, mode k σ u * Y k σ =
      (c k * mFourier k u).re := by
    intro k u
    rw [Fintype.sum_bool, mode_true, mode_false]
    simp [c]
    ring
  have hnorm : ∀ k : Fin d → ℤ, ∑ σ, Y k σ ^ 2 = ‖c k‖ ^ 2 := by
    intro k
    rw [Fintype.sum_bool, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [c]
    ring
  have hinj : ∀ J, Function.Injective (l J) := by
    intro J I I' h
    funext i
    have := congrFun h i
    simp only [l] at this
    exact Fin.ext (by omega)
  have h1 : ∀ u : Torus d, ((1 / K : ℝ) ^ d * ∑ P : Fin d → Fin K × Fin K, ∑ σ,
      mode (freq P) σ u * Y (freq P) σ) ^ 2 ≤
      (1 / K : ℝ) ^ d * ∑ J, ‖∑ I, c (l J I) * mFourier (l J I) u‖ ^ 2 := by
    intro u
    simp only [hre]
    rw [hsum fun k => (c k * mFourier k u).re]
    simp only [← Complex.re_sum]
    rw [mul_pow]
    set h : (Fin d → Fin K) → ℂ := fun J => ∑ I, c (l J I) * mFourier (l J I) u
    have h2 : (∑ J, h J).re ^ 2 ≤ (K : ℝ) ^ d * ∑ J, ‖h J‖ ^ 2 := by
      have h3 : (∑ J, h J).re ^ 2 ≤ (∑ J, ‖h J‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (norm_sum_le _ _)) 2
      refine h3.trans ?_
      have h4 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d → Fin K)))
        (f := fun J => ‖h J‖)
      refine h4.trans (le_of_eq ?_)
      simp
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    rw [← mul_assoc]
    congr 1
    rw [sq, mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hK'.ne', one_pow, mul_one]
  refine (integral_mono (integrable_of_continuous (by fun_prop))
    (integrable_of_continuous (by fun_prop)) h1).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun J _ => integrable_of_continuous (by fun_prop)]
  congr 1
  simp only [hnorm]
  rw [hsum fun k => ‖c k‖ ^ 2]
  exact Finset.sum_congr rfl fun J _ => integral_norm_sq_sum_mFourier (l J) (hinj J) _

end Orthogonality

section Approximation

private theorem abs_smooth_sub_le (hK : 0 < K) {h : Torus d → ℝ} (hh : Integrable h (torusVolume d))
    (u : Torus d) :
    |smooth K h u - h u| ≤ ∫ w, fejer K (u - w) * |h w - h u| ∂torusVolume d := by
  have h1 : smooth K h u - h u = ∫ w, fejer K (u - w) * (h w - h u) ∂torusVolume d := by
    have h0 : ∫ w, fejer K (u - w) * h u ∂torusVolume d = h u := smooth_const hK (h u) u
    calc smooth K h u - h u = (∫ w, fejer K (u - w) * h w ∂torusVolume d) -
          ∫ w, fejer K (u - w) * h u ∂torusVolume d := by rw [h0]; rfl
      _ = _ := by
        rw [← integral_sub (integrable_fejer_mul K hh u)
          (integrable_fejer_mul K (integrable_const _) u)]
        exact integral_congr_ae (Eventually.of_forall fun w => by simp only [mul_sub])
  rw [h1]
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  exact integral_congr_ae (Eventually.of_forall fun w => by
    simp only [abs_mul, abs_of_nonneg (fejer_nonneg _ _)])

/-- The smoothings of a continuous function converge to it uniformly as `K → ∞`. -/
theorem eventually_abs_smooth_sub_le (h : C(Torus d, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ u, |smooth K h u - h u| ≤ ε := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous h.continuous) (ε / 2) (half_pos hε)
  set C := ‖h‖
  have hC : 0 ≤ C := norm_nonneg _
  have hb : ∀ u, |h u| ≤ C := fun u => h.norm_coe_le_norm u
  -- pointwise modulus
  have h1 : ∀ u w : Torus d, |h w - h u| ≤
      ε / 2 + C / (8 * δ ^ 2) * ∑ i, ‖1 - fourier 1 (u i - w i)‖ ^ 2 := by
    intro u w
    by_cases hd : dist w u < δ
    · have := (hδ' hd).le
      rw [Real.dist_eq] at this
      have h2 : 0 ≤ C / (8 * δ ^ 2) * ∑ i, ‖1 - fourier 1 (u i - w i)‖ ^ 2 := by positivity
      linarith
    · have h3 : ∃ i, δ ≤ ‖u i - w i‖ := by
        by_contra hcon
        push Not at hcon
        refine hd ((dist_pi_lt_iff hδ).2 fun i => ?_)
        rw [dist_comm, dist_eq_norm]
        exact hcon i
      obtain ⟨i, hi⟩ := h3
      have h4 : 16 * δ ^ 2 ≤ ‖1 - fourier 1 (u i - w i)‖ ^ 2 := by
        have h5 := norm_fourier_one_sub_one_ge (u i - w i)
        have h6 := pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hi
          (by norm_num : (0 : ℝ) ≤ 4)).trans h5) 2
        linarith [mul_pow 4 δ 2]
      have h7 : 16 * δ ^ 2 ≤ ∑ i, ‖1 - fourier 1 (u i - w i)‖ ^ 2 :=
        h4.trans (Finset.single_le_sum (f := fun i => ‖1 - fourier 1 (u i - w i)‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      have h8 : |h w - h u| ≤ 2 * C := by
        have := abs_sub (h w) (h u)
        linarith [hb u, hb w]
      have h9 : C / (8 * δ ^ 2) * (16 * δ ^ 2) = 2 * C := by field_simp; ring
      have h10 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ C / (8 * δ ^ 2) by positivity)
      linarith
  have h2 : Tendsto (fun K : ℕ => ε / 2 + C / (8 * δ ^ 2) * (d * (4 / (K : ℝ)))) atTop
      (𝓝 (ε / 2 + C / (8 * δ ^ 2) * (d * 0))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat 4).const_mul _ |>.const_mul _).const_add _
  rw [mul_zero, mul_zero, add_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds (half_lt_self hε)), eventually_gt_atTop 0]
    with K hK1 hK u
  refine (abs_smooth_sub_le hK (integrable_of_continuous h.continuous) u).trans (le_trans ?_ hK1.le)
  have hcont := (continuous_fejer (d := d) K)
  have h3 : ∀ i, Integrable (fun w : Torus d => fejer K (u - w) * ‖1 - fourier 1 (u i - w i)‖ ^ 2)
      (torusVolume d) := fun i => integrable_of_continuous (by fun_prop)
  calc ∫ w, fejer K (u - w) * |h w - h u| ∂torusVolume d
      ≤ ∫ w, (ε / 2 * fejer K (u - w) + C / (8 * δ ^ 2) *
          ∑ i, fejer K (u - w) * ‖1 - fourier 1 (u i - w i)‖ ^ 2) ∂torusVolume d := by
        refine integral_mono (integrable_of_continuous (by fun_prop))
          (integrable_of_continuous (by fun_prop)) fun w => ?_
        have := mul_le_mul_of_nonneg_left (h1 u w) (fejer_nonneg K (u - w))
        simp only
        rw [← Finset.mul_sum]
        linarith
    _ = ε / 2 + C / (8 * δ ^ 2) *
          ∑ i, ∫ w, fejer K (u - w) * ‖1 - fourier 1 (u i - w i)‖ ^ 2 ∂torusVolume d := by
        rw [integral_add (integrable_of_continuous (by fun_prop))
          (integrable_of_continuous (by fun_prop)), integral_const_mul, integral_const_mul,
          integral_fejer_sub hK, integral_finsetSum _ fun i _ => h3 i, mul_one]
    _ ≤ ε / 2 + C / (8 * δ ^ 2) * (d * (4 / (K : ℝ))) := by
        have h4 : ∑ i : Fin d, ∫ w,
            fejer K (u - w) * ‖1 - fourier 1 (u i - w i)‖ ^ 2 ∂torusVolume d ≤
            ∑ _i : Fin d, 4 / (K : ℝ) :=
          Finset.sum_le_sum fun i _ => integral_fejer_mul_norm_sq_le hK u i
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
        have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ C / (8 * δ ^ 2) by positivity)
        linarith

private theorem integral_abs_smooth_le (hK : 0 < K) {f : Torus d → ℝ}
    (hf : Integrable f (torusVolume d)) :
    ∫ u, |smooth K f u| ∂torusVolume d ≤ ∫ u, |f u| ∂torusVolume d := by
  have hF : Integrable (fun p : Torus d × Torus d => fejer K (p.1 - p.2) * |f p.2|)
      ((torusVolume d).prod (torusVolume d)) := by
    refine (hf.abs.comp_snd (torusVolume d)).bdd_mul (c := (K : ℝ) ^ d) ?_
      (Eventually.of_forall fun p => ?_)
    · exact ((continuous_fejer K).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (fejer_nonneg _ _)]
      exact fejer_le _ _
  calc ∫ u, |smooth K f u| ∂torusVolume d
      ≤ ∫ u, ∫ w, fejer K (u - w) * |f w| ∂torusVolume d ∂torusVolume d := by
        refine integral_mono (integrable_of_continuous (continuous_smooth K hf).abs)
          hF.integral_prod_left fun u => ?_
        refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
        exact integral_congr_ae (Eventually.of_forall fun w => by
          simp only [abs_mul, abs_of_nonneg (fejer_nonneg _ _)])
    _ = ∫ w, ∫ u, fejer K (u - w) * |f w| ∂torusVolume d ∂torusVolume d :=
        integral_integral_swap hF
    _ = ∫ u, |f u| ∂torusVolume d := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [integral_mul_const, fejer_sub_comm K _ w, integral_fejer_sub hK, one_mul]

/-- The smoothings of an integrable function converge to it in `L¹` as `K → ∞`. -/
theorem tendsto_integral_abs_smooth_sub {f : Torus d → ℝ} (hf : Integrable f (torusVolume d)) :
    Tendsto (fun K : ℕ => ∫ u, |smooth K f u - f u| ∂torusVolume d) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨h, hh, hhi⟩ := hf.exists_boundedContinuous_integral_sub_le (show 0 < ε / 4 by linarith)
  obtain ⟨K₀, hK₀⟩ := (eventually_abs_smooth_sub_le h.toContinuousMap
    (show 0 < ε / 4 by linarith)).exists_forall_of_atTop
  refine ⟨max K₀ 0, fun K hK => ?_⟩
  have hK1 : K₀ ≤ K := (le_max_left _ _).trans hK.le
  have hKpos : 0 < K := (le_max_right _ _).trans_lt hK
  have h1 := hK₀ K hK1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  set F : Torus d → ℝ := fun w => f w - h w
  have hF : Integrable F (torusVolume d) := hf.sub hhi
  have h2 : ∀ u, smooth K f u - f u = smooth K F u + (smooth K h u - h u) + (h u - f u) := by
    intro u
    have : smooth K F u = smooth K f u - smooth K h u := by
      rw [smooth, smooth, smooth, ← integral_sub (integrable_fejer_mul K hf u)
        (integrable_fejer_mul K hhi u)]
      exact integral_congr_ae (Eventually.of_forall fun w => by simp only [F, mul_sub])
    rw [this]
    ring
  have hc1 : Integrable (fun u => |smooth K F u| + ε / 4) (torusVolume d) :=
    (integrable_of_continuous (continuous_smooth K hF).abs).add (integrable_const _)
  have h3 : ∫ u, |smooth K f u - f u| ∂torusVolume d ≤
      ∫ u, ((|smooth K F u| + ε / 4) + ‖f u - h u‖) ∂torusVolume d := by
    refine integral_mono ((integrable_of_continuous (continuous_smooth K hf)).sub hf).abs
      (hc1.add hF.norm) fun u => ?_
    simp only
    rw [h2 u, Real.norm_eq_abs, abs_sub_comm (f u) (h u)]
    refine (abs_add_three _ _ _).trans ?_
    have h4 : |smooth K h u - h u| ≤ ε / 4 := h1 u
    linarith
  refine h3.trans_lt ?_
  have h4 : ∫ u, ((|smooth K F u| + ε / 4) + ‖f u - h u‖) ∂torusVolume d =
      (∫ u, |smooth K F u| ∂torusVolume d) + ε / 4 + ∫ u, ‖f u - h u‖ ∂torusVolume d := by
    rw [integral_add hc1 hF.norm,
      integral_add (integrable_of_continuous (continuous_smooth K hF).abs) (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    rfl
  have h5 : ∫ u, |smooth K F u| ∂torusVolume d ≤ ∫ u, ‖f u - h u‖ ∂torusVolume d :=
    integral_abs_smooth_le hKpos hF
  rw [h4]
  linarith

end Approximation

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
