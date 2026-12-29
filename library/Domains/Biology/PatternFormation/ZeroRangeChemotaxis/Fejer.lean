/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import MathlibExt.Analysis.Fourier.AddCircle.FejerKernel
public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Modes

import Mathlib.Tactic

/-!
# The product Fejér kernel on the torus

For `K > 0`, the kernel with `K` frequencies is nonnegative, has mean one on the torus and on every
lattice with at least `K` points in each direction, is a finite sum of products of real Fourier
modes, and concentrates near the origin as `K` grows.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ENNReal Real ComplexConjugate

variable {d N K : ℕ}

/-- Fejér kernel with `K` frequencies on the circle: the squared modulus of the sum of the
characters of index `0, …, K - 1`, divided by `K`. -/
noncomputable def circleFejer (K : ℕ) (t : AddCircle (1 : ℝ)) : ℝ :=
  ‖∑ j : Fin K, fourier ((j : ℕ) : ℤ) t‖ ^ 2 / K

/-- Product Fejér kernel on the torus: the product over the coordinates of `circleFejer K`. -/
noncomputable def fejer (K : ℕ) (u : Torus d) : ℝ := ∏ i, circleFejer K (u i)

/-- Frequency whose coordinate `i` is the difference of the two indices of the pair `P i`. -/
def freq (P : Fin d → Fin K × Fin K) : Fin d → ℤ := fun i => (((P i).1 : ℕ) : ℤ) - ((P i).2 : ℕ)

section OneDim

-- The kernel with `K + 1` frequencies is the Fejér kernel `AddCircle.fejerKernel K`.
private theorem fejerKernel_eq_circleFejer (K : ℕ) (t : AddCircle (1 : ℝ)) :
    AddCircle.fejerKernel K t = circleFejer (K + 1) t := by
  rw [AddCircle.fejerKernel_eq_ofReal, circleFejer, Complex.normSq_eq_norm_sq,
    Fin.sum_univ_eq_sum_range (fun j => (fourier (j : ℤ) t : ℂ)) (K + 1), Nat.cast_add_one,
    div_eq_inv_mul]

private theorem circleFejer_nonneg (K : ℕ) (t : AddCircle (1 : ℝ)) : 0 ≤ circleFejer K t := by
  unfold circleFejer; positivity

private theorem circleFejer_le (K : ℕ) (t : AddCircle (1 : ℝ)) : circleFejer K t ≤ K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [circleFejer]
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  rw [circleFejer, div_le_iff₀ hK', ← sq]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp only [norm_fourier_apply]
  simp

private theorem circleFejer_neg (K : ℕ) (t : AddCircle (1 : ℝ)) :
    circleFejer K (-t) = circleFejer K t := by
  simp only [circleFejer, fourier_neg_var, ← map_sum, RCLike.norm_conj]

private theorem fourier_sub_index (m n : ℤ) (t : AddCircle (1 : ℝ)) :
    fourier (m - n) t = fourier m t * conj (fourier n t) := by
  rw [sub_eq_add_neg, fourier_add, fourier_neg]

private theorem circleFejer_eq (K : ℕ) (t : AddCircle (1 : ℝ)) :
    (circleFejer K t : ℂ) = (1 / K : ℂ) * ∑ c : Fin K × Fin K,
      fourier (((c.1 : ℕ) : ℤ) - ((c.2 : ℕ) : ℤ)) t := by
  rw [circleFejer, Complex.ofReal_div, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
    Finset.sum_mul_sum, Fintype.sum_prod_type, Complex.ofReal_natCast, div_eq_inv_mul, one_div]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    (fourier_sub_index _ _ _).symm

private theorem circleFejer_mul_norm_sq_le (hK : 0 < K) (t : AddCircle (1 : ℝ)) :
    circleFejer K t * ‖1 - fourier 1 t‖ ^ 2 ≤ 4 / K := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have h1 : (∑ j : Fin K, fourier ((j : ℕ) : ℤ) t) * (1 - fourier 1 t) = 1 - fourier 1 t ^ K := by
    simp only [fourier_natCast_eq_pow]
    rw [Fin.sum_univ_eq_sum_range (fun j => fourier 1 t ^ j) K]
    have := geom_sum_mul (fourier 1 t) K
    linear_combination -this
  rw [circleFejer, div_mul_eq_mul_div, ← mul_pow, ← norm_mul, h1]
  refine div_le_div_of_nonneg_right ?_ hK'.le
  have h2 : ‖1 - fourier 1 t ^ K‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_fourier_apply, one_pow, norm_one]
    norm_num
  calc ‖1 - fourier 1 t ^ K‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = 4 := by norm_num

private theorem sum_fourier_div [NeZero N] {n : ℤ} (hn : ¬ (N : ℤ) ∣ n) :
    ∑ j : Fin N, fourier n (((j.val : ℝ) / N : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  have h1 := sum_mFourier_siteEmbed (d := 1) (N := N) (k := fun _ => n) (i := 0) hn
  rw [← h1]
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N)) _ _ fun x => ?_).symm
  simp [mFourier, siteEmbed]

private theorem sum_circleFejer_sub [NeZero N] (hK : 0 < K) (hKN : K ≤ N) (t : AddCircle (1 : ℝ)) :
    ∑ j : Fin N, circleFejer K (t - (((j.val : ℝ) / N : ℝ) : AddCircle (1 : ℝ))) = N := by
  have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have h1 :
      ((∑ j : Fin N, circleFejer K (t - (((j.val : ℝ) / N : ℝ) : AddCircle (1 : ℝ))) : ℝ) : ℂ) =
      (N : ℂ) := by
    push_cast
    simp only [circleFejer_eq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∀ c : Fin K × Fin K, ∑ j : Fin N,
        fourier (((c.1 : ℕ) : ℤ) - ((c.2 : ℕ) : ℤ))
          (t - (((j.val : ℝ) / N : ℝ) : AddCircle (1 : ℝ))) =
            if c.1 = c.2 then (N : ℂ) else 0 := by
      intro c
      split_ifs with hc
      · simp [hc]
      · simp only [sub_eq_add_neg t, fourier_add_var, fourier_neg_var, ← Finset.mul_sum, ← map_sum]
        rw [sum_fourier_div, map_zero, mul_zero]
        rintro ⟨m, hm⟩
        have h3 := c.1.isLt
        have h4 := c.2.isLt
        have h5 : (((c.1 : ℕ) : ℤ) - ((c.2 : ℕ) : ℤ)) = 0 := by
          refine Int.eq_zero_of_abs_lt_dvd ⟨m, hm⟩ ?_
          rw [abs_lt]
          constructor <;> omega
        exact hc (Fin.ext (by omega))
    simp only [h2, Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  exact_mod_cast h1

private theorem integral_fourier_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ t : AddCircle (1 : ℝ), fourier n t = 0 := by
  have h2 := integral_add_right_eq_self (μ := (volume : Measure (AddCircle (1 : ℝ))))
    (fun t => fourier n t) ((1 / 2 / (n : ℝ) : ℝ) : AddCircle (1 : ℝ))
  simp only [fourier_add_half_inv_index hn one_pos, integral_neg] at h2
  exact self_eq_neg.1 h2.symm

private theorem continuous_circleFejer (K : ℕ) : Continuous (circleFejer K) := by
  unfold circleFejer; fun_prop

private theorem integral_circleFejer_sub (hK : 0 < K) (t : AddCircle (1 : ℝ)) :
    ∫ s : AddCircle (1 : ℝ), circleFejer K (t - s) = 1 := by
  have := isProbabilityMeasure_circle
  have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have h1 : ((∫ s : AddCircle (1 : ℝ), circleFejer K (t - s) : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    simp only [circleFejer_eq]
    rw [integral_const_mul, integral_finsetSum _ fun c _ => ?_]
    · have h2 : ∀ c : Fin K × Fin K, ∫ s : AddCircle (1 : ℝ),
          fourier (((c.1 : ℕ) : ℤ) - ((c.2 : ℕ) : ℤ)) (t - s) =
          if c.1 = c.2 then (1 : ℂ) else 0 := by
        intro c
        split_ifs with hc
        · simp [hc]
        · simp only [sub_eq_add_neg t, fourier_add_var, fourier_neg_var]
          rw [integral_const_mul, integral_conj, integral_fourier_eq_zero, map_zero, mul_zero]
          intro h
          exact hc (Fin.ext (by omega))
      simp only [h2, Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)
  exact_mod_cast h1

end OneDim

section Torus

/-- The product Fejér kernel is nonnegative. -/
theorem fejer_nonneg (K : ℕ) (u : Torus d) : 0 ≤ fejer K u :=
  Finset.prod_nonneg fun _ _ => circleFejer_nonneg _ _

/-- The product Fejér kernel is at most `K ^ d`. -/
theorem fejer_le (K : ℕ) (u : Torus d) : fejer K u ≤ (K : ℝ) ^ d := by
  refine (Finset.prod_le_prod₀ (fun i _ => circleFejer_nonneg _ _) fun i _ =>
    circleFejer_le K (u i)).trans ?_
  simp

/-- The product Fejér kernel is even. -/
theorem fejer_neg (K : ℕ) (u : Torus d) : fejer K (-u) = fejer K u :=
  Finset.prod_congr rfl fun _ _ => circleFejer_neg _ _

/-- The product Fejér kernel takes the same value at `u - w` and at `w - u`. -/
theorem fejer_sub_comm (K : ℕ) (u w : Torus d) : fejer K (u - w) = fejer K (w - u) := by
  rw [← fejer_neg, neg_sub]

/-- The product Fejér kernel is continuous. -/
theorem continuous_fejer (K : ℕ) : Continuous (fejer K : Torus d → ℝ) :=
  continuous_finsetProd _ fun i _ => (continuous_circleFejer K).comp (continuous_apply i)

/-- The product Fejér kernel is `(1 / K) ^ d` times the sum of `mFourier (freq P)` over `P`. -/
theorem fejer_eq (K : ℕ) (u : Torus d) :
    (fejer K u : ℂ) = (1 / K : ℂ) ^ d * ∑ P : Fin d → Fin K × Fin K, mFourier (freq P) u := by
  rw [fejer, Complex.ofReal_prod]
  simp only [circleFejer_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rfl

/-- The product Fejér kernel at `u - w` is a finite sum of products of real Fourier modes. -/
theorem fejer_sub_eq (K : ℕ) (u w : Torus d) :
    fejer K (u - w) = (1 / K : ℝ) ^ d * ∑ P : Fin d → Fin K × Fin K, ∑ σ,
      mode (freq P) σ u * mode (freq P) σ w := by
  have h1 := congrArg Complex.re (fejer_eq K (u - w))
  rw [Complex.ofReal_re] at h1
  rw [h1]
  have h2 : ((1 / K : ℂ) ^ d) = (((1 / K : ℝ) ^ d : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [sum_mode_mul_mode]

/-- For `0 < K ≤ N`, the values `fejer K (u - y / N)` add up to `N ^ d` over the lattice. -/
theorem sum_fejer_sub [NeZero N] (hK : 0 < K) (hKN : K ≤ N) (u : Torus d) :
    ∑ y : Site d N, fejer K (u - siteEmbed y) = (N : ℝ) ^ d := by
  have h1 : ∏ i : Fin d, ∑ j : Fin N,
      circleFejer K (u i - (((j.val : ℝ) / N : ℝ) : AddCircle (1 : ℝ))) = (N : ℝ) ^ d := by
    simp [sum_circleFejer_sub hK hKN]
  rw [← h1, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rfl

private theorem sum_fejer_mul_norm_sq_le [NeZero N] (hK : 0 < K) (hKN : K ≤ N) (i : Fin d) :
    ∑ y : Site d N, fejer K (siteEmbed y) * ‖1 - fourier 1 (siteEmbed y i)‖ ^ 2 ≤
      4 / K * (N : ℝ) ^ d := by
  classical
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  set e : Fin N → AddCircle (1 : ℝ) := fun j => (((j.val : ℝ) / N : ℝ) : AddCircle (1 : ℝ))
  have h0 : ∑ j : Fin N, circleFejer K (e j) = N := by
    have := sum_circleFejer_sub (N := N) hK hKN 0
    simpa only [zero_sub, circleFejer_neg] using this
  have h1 : ∏ l : Fin d, ∑ j : Fin N,
      circleFejer K (e j) * (if l = i then ‖1 - fourier 1 (e j)‖ ^ 2 else 1) =
      ∑ y : Site d N, fejer K (siteEmbed y) * ‖1 - fourier 1 (siteEmbed y i)‖ ^ 2 := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i,
      ite_eq_left (Finset.mem_univ i)]
    rfl
  rw [← h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h2 : ∏ l ∈ Finset.univ.erase i, ∑ j : Fin N,
      circleFejer K (e j) * (if l = i then ‖1 - fourier 1 (e j)‖ ^ 2 else 1) =
        (N : ℝ) ^ (d - 1) := by
    rw [Finset.prod_congr rfl fun l hl => ?_, Finset.prod_const, Finset.card_erase_of_mem
      (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp only [ite_eq_right (Finset.ne_of_mem_erase hl), mul_one]
    exact h0
  rw [h2]
  simp only [ite_true]
  have h3 : ∑ j : Fin N, circleFejer K (e j) * ‖1 - fourier 1 (e j)‖ ^ 2 ≤ 4 / K * N := by
    refine (Finset.sum_le_sum fun j _ => circleFejer_mul_norm_sq_le hK (e j)).trans (le_of_eq ?_)
    simp [mul_comm]
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
  rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (Fin.pos i)]

/-- For `0 < K ≤ N`, the sum of `fejer K (y / N) * ‖y_i / N‖` over `y` is at most `N ^ d / √K`. -/
theorem sum_fejer_mul_norm_le [NeZero N] (hK : 0 < K) (hKN : K ≤ N) (i : Fin d) :
    ∑ y : Site d N, fejer K (siteEmbed y) * ‖siteEmbed y i‖ ≤ (N : ℝ) ^ d / √K := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hs : 0 < √(K : ℝ) := Real.sqrt_pos.2 hK'
  have hs2 : √(K : ℝ) ^ 2 = K := Real.sq_sqrt hK'.le
  have h1 : ∑ y : Site d N, fejer K (siteEmbed y) = (N : ℝ) ^ d := by
    have := sum_fejer_sub (N := N) hK hKN (0 : Torus d)
    simpa only [zero_sub, fejer_neg] using this
  have h2 := sum_fejer_mul_norm_sq_le (N := N) hK hKN i
  have h3 : ∀ y : Site d N, fejer K (siteEmbed y) * ‖siteEmbed y i‖ ≤
      √K / 32 * (fejer K (siteEmbed y) * ‖1 - fourier 1 (siteEmbed y i)‖ ^ 2) +
        1 / (2 * √K) * fejer K (siteEmbed y) := by
    intro y
    have h4 := norm_fourier_one_sub_one_ge (siteEmbed y i)
    set t := ‖siteEmbed y i‖
    have ht : 0 ≤ t := norm_nonneg _
    have h5 : 16 * t ^ 2 ≤ ‖1 - fourier 1 (siteEmbed y i)‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h4 2
      linarith [mul_pow 4 t 2]
    have h6 : t ≤ √K / 2 * t ^ 2 + 1 / (2 * √K) := by
      have h7 : 0 ≤ (√K * t - 1) ^ 2 / (2 * √K) := by positivity
      have h8 : (√K * t - 1) ^ 2 / (2 * √K) = √K / 2 * t ^ 2 + 1 / (2 * √K) - t := by
        field_simp
        ring
      linarith
    have h9 : t ≤ √K / 32 * ‖1 - fourier 1 (siteEmbed y i)‖ ^ 2 + 1 / (2 * √K) := by
      have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ √(K : ℝ) / 32 by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left h9 (fejer_nonneg K (siteEmbed y))
    linarith
  refine (Finset.sum_le_sum fun y _ => h3 y).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ √(K : ℝ) / 32 by positivity)
  have h5 : √K / 32 * (4 / K * (N : ℝ) ^ d) = (N : ℝ) ^ d / √K * (1 / 8) := by
    rw [show (4 : ℝ) / K = 4 / √K ^ 2 by rw [hs2]]
    field_simp
    ring
  have h6 : 1 / (2 * √K) * (N : ℝ) ^ d = (N : ℝ) ^ d / √K * (1 / 2) := by
    field_simp
  rw [h5] at h4
  rw [h6]
  have h7 : 0 ≤ (N : ℝ) ^ d / √K := by positivity
  linarith

/-- For `K > 0`, the integral of `fejer K (u - w)` over `w` is `1`. -/
theorem integral_fejer_sub (hK : 0 < K) (u : Torus d) :
    ∫ w, fejer K (u - w) ∂torusVolume d = 1 := by
  have := isProbabilityMeasure_circle
  have h1 := integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : Fin d => AddCircle (1 : ℝ))
    (fun i s => circleFejer K (u i - s)) (μ := fun _ => volume)
  simp only [integral_circleFejer_sub hK, Finset.prod_const_one] at h1
  exact h1

/-- For `K > 0`, the Fejér mean over `w` of `‖1 - fourier 1 (u i - w i)‖ ^ 2` is at most `4 / K`. -/
theorem integral_fejer_mul_norm_sq_le (hK : 0 < K) (u : Torus d) (i : Fin d) :
    ∫ w, fejer K (u - w) * ‖1 - fourier 1 (u i - w i)‖ ^ 2 ∂torusVolume d ≤ 4 / K := by
  classical
  have := isProbabilityMeasure_circle
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have h1 := integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : Fin d => AddCircle (1 : ℝ))
    (fun l s => circleFejer K (u l - s) * (if l = i then ‖1 - fourier 1 (u l - s)‖ ^ 2 else 1))
    (μ := fun _ => volume)
  have h2 : ∀ w : Torus d, ∏ l, (circleFejer K (u l - w l) *
      (if l = i then ‖1 - fourier 1 (u l - w l)‖ ^ 2 else 1)) =
      fejer K (u - w) * ‖1 - fourier 1 (u i - w i)‖ ^ 2 := by
    intro w
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
    rfl
  simp only [h2] at h1
  unfold torusVolume
  rw [h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h3 : ∏ l ∈ Finset.univ.erase i, ∫ s : AddCircle (1 : ℝ),
      circleFejer K (u l - s) * (if l = i then ‖1 - fourier 1 (u l - s)‖ ^ 2 else 1) = 1 := by
    refine Finset.prod_eq_one fun l hl => ?_
    simp only [ite_eq_right (Finset.ne_of_mem_erase hl), mul_one]
    exact integral_circleFejer_sub hK _
  rw [h3, mul_one]
  simp only [ite_true]
  have h4 : ∫ s : AddCircle (1 : ℝ), circleFejer K (u i - s) * ‖1 - fourier 1 (u i - s)‖ ^ 2 ≤
      ∫ _s : AddCircle (1 : ℝ), 4 / (K : ℝ) := by
    refine integral_mono ?_ (integrable_const _) fun s => circleFejer_mul_norm_sq_le hK _
    have h5 := continuous_circleFejer K
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  simpa using h4

end Torus

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
