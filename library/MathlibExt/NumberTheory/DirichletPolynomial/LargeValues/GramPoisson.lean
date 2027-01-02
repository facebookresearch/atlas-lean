/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.FourierDecay
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Poisson summation for the Gram kernel

For a natural number $N \ge 1$ and real $t$, the Gram kernel
$G_N(t) = \sum_{N \le n \le 2N} h_t(n/N)$, where $h_t(u) = w(u)^2 u^{it}$, is by Poisson
summation equal to $N \sum_{m \in \mathbb{Z}} \hat h_t(mN)$. The term $m = 0$ is the main
term, and the decay of $\hat h_t$ bounds the remaining terms: for every $j \ge 0$,
$|\sum_{m \ne 0} \hat h_t(mN)| \ll_j (1 + |t|)^j N^{-j}$. These are the Fourier-analytic
inputs of the Hilbert–Schmidt norm estimate and of the expansion of the cubic trace in
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemmas 4.4 and 4.5)][guth2024largevalues].

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Asymptotics
open scoped FourierTransform Real

-- Fourier transform of the rescaled function `u ↦ h_t(u / N)`.
private theorem fourier_hFun_comp_div (N : ℕ) (hN : 1 ≤ N) (t ξ : ℝ) :
    𝓕 (fun u => hFun t (u / N)) ξ = N * 𝓕 (hFun t) (ξ * N) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  have : (fun u : ℝ => 𝐞 (-(u * ξ)) • hFun t (u / N)) =
      fun u => (fun v => 𝐞 (-(v * (ξ * N))) • hFun t v) (u / N) := by
    funext u
    dsimp only
    rw [show u / N * (ξ * N) = u * ξ by field_simp]
  rw [this, Measure.integral_comp_div (fun v => 𝐞 (-(v * (ξ * N))) • hFun t v) (N : ℝ),
    abs_of_nonneg (Nat.cast_nonneg N), Complex.real_smul]
  push_cast
  rfl

/-- **Summability of the dual sum at a real scale.** For real $X \ge 1$ and real $t$, the series
$\sum_{m \in \mathbb{Z}} \hat h_t(mX)$ converges absolutely. -/
public theorem summable_fourier_hFun_real {X : ℝ} (hX : 1 ≤ X) (t : ℝ) :
    Summable fun m : ℤ => 𝓕 (hFun t) (m * X) := by
  obtain ⟨K, hK⟩ := fourier_hFun_decay_freq 2
  have hK0 := nonneg_of_fourier_hFun_decay hK
  have hs : Summable fun m : ℤ => K * (1 + |t|) ^ 2 * (1 / (m : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left _
  refine Summable.of_norm_bounded_eventually hs ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset fun m hm => ?_
  by_contra h0
  refine hm ?_
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast h0
  have hX0 : X ≠ 0 := by linarith
  refine (norm_fourier_hFun_le_div hK t (mul_ne_zero hm0 hX0)).trans ?_
  rw [abs_mul, mul_pow, sq_abs, abs_of_pos (by linarith : (0 : ℝ) < X), mul_one_div]
  gcongr
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hX)

-- The rescaled function `u ↦ h_t(u / N)` and the hypotheses of Poisson summation.
private theorem continuous_hFun_comp_div (N : ℕ) (t : ℝ) :
    Continuous fun u : ℝ => hFun t (u / N) :=
  (contDiff_hFun t).continuous.comp (continuous_id.div_const _)

private theorem hFun_comp_div_eq_zero (N : ℕ) (hN : 1 ≤ N) (t : ℝ) {u : ℝ}
    (hu : u ∉ Set.Icc (N : ℝ) (2 * N)) : hFun t (u / N) = 0 := by
  have hNpos : (0 : ℝ) < N := by positivity
  refine hFun_eq_zero_of_notMem t fun h => hu ⟨?_, ?_⟩
  · have := h.1
    rwa [le_div_iff₀ hNpos, one_mul] at this
  · have := h.2
    rwa [div_le_iff₀ hNpos] at this

private theorem isBigO_hFun_comp_div (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    (fun u : ℝ => hFun t (u / N)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [(isCompact_Icc (a := (N : ℝ)) (b := 2 * N)).compl_mem_cocompact] with u hu
  rw [hFun_comp_div_eq_zero N hN t hu, norm_zero, zero_mul]

private theorem isBigO_fourier_hFun_comp_div (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    (𝓕 fun u : ℝ => hFun t (u / N)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  obtain ⟨K, hK⟩ := fourier_hFun_decay_freq 2
  have hK0 := nonneg_of_fourier_hFun_decay hK
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine IsBigO.of_bound (K * (1 + |t|) ^ 2) ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with x hx
  have hx0 : x ≠ 0 := hx
  rw [fourier_hFun_comp_div N hN t, norm_mul, Complex.norm_natCast,
    Real.norm_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg x), Real.rpow_two]
  have h := norm_fourier_hFun_le_div hK t (mul_ne_zero hx0 (by positivity : (N : ℝ) ≠ 0))
  rw [abs_mul, mul_pow, Nat.abs_cast] at h
  calc (N : ℝ) * ‖𝓕 (hFun t) (x * N)‖
      ≤ N * (K * (1 + |t|) ^ 2 / (|x| ^ 2 * N ^ 2)) := by gcongr
    _ = K * (1 + |t|) ^ 2 * (|x| ^ 2)⁻¹ * (1 / N) := by field_simp
    _ ≤ K * (1 + |t|) ^ 2 * (|x| ^ 2)⁻¹ * 1 := by
        gcongr
        exact div_le_one_of_le₀ hN1 (by positivity)
    _ = _ := mul_one _

-- The Gram kernel as a sum over all integers.
private theorem tsum_hFun_comp_div (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    ∑' n : ℤ, hFun t ((n : ℝ) / N) = gramKernel N t := by
  have hNpos : (0 : ℝ) < N := by positivity
  rw [tsum_eq_sum (s := (Finset.Icc N (2 * N)).map Nat.castEmbedding), Finset.sum_map]
  · unfold gramKernel
    simp
  · intro n hn
    refine hFun_comp_div_eq_zero N hN t fun h => hn ?_
    have h₁ : (N : ℤ) ≤ n := by exact_mod_cast h.1
    have h₂ : n ≤ 2 * (N : ℤ) := by exact_mod_cast h.2
    simp only [Finset.mem_map, Finset.mem_Icc, Nat.castEmbedding_apply]
    exact ⟨n.toNat, ⟨by omega, by omega⟩, by omega⟩

/-- **Poisson summation for the Gram kernel.** For a natural number $N \ge 1$ and real $t$,
$G_N(t) = \sum_{N \le n \le 2N} h_t(n/N) = N \sum_{m \in \mathbb{Z}} \hat h_t(mN)$. -/
public theorem gramKernel_eq_tsum (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    gramKernel N t = N * ∑' m : ℤ, 𝓕 (hFun t) (m * N) := by
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay (continuous_hFun_comp_div N t)
    one_lt_two (isBigO_hFun_comp_div N hN t) (isBigO_fourier_hFun_comp_div N hN t) 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at hP
  rw [← tsum_hFun_comp_div N hN t, hP]
  simp_rw [fourier_hFun_comp_div N hN t]
  exact tsum_mul_left

private theorem norm_gramKernel_le (N : ℕ) (t : ℝ) : ‖gramKernel N t‖ ≤ N + 1 := by
  unfold gramKernel
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun n _ => norm_hFun_le t _).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  norm_cast
  omega

-- Trivial bound for the terms `m ≠ 0`, from Poisson summation.
private theorem norm_tsum_ne_zero_le_three (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * N)‖ ≤ 3 := by
  set T := ∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * N)
  have hNpos : (0 : ℝ) < N := by positivity
  have hG : gramKernel N t = N * (𝓕 (hFun t) 0 + T) := by
    rw [gramKernel_eq_tsum N hN t,
      tsum_int_eq_add_tsum_ne_zero
        (summable_fourier_hFun_real (X := N) (by exact_mod_cast hN) t)]
    simp [T]
  have h : (N : ℂ) * T = gramKernel N t - N * 𝓕 (hFun t) 0 := by
    rw [hG]
    ring
  have h' : (N : ℝ) * ‖T‖ ≤ N * 3 := by
    calc (N : ℝ) * ‖T‖ = ‖gramKernel N t - N * 𝓕 (hFun t) 0‖ := by
          rw [← h, norm_mul, Complex.norm_natCast]
      _ ≤ ‖gramKernel N t‖ + N * ‖𝓕 (hFun t) 0‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_natCast]
      _ ≤ (N + 1) + N * 1 := by
          gcongr
          · exact norm_gramKernel_le N t
          · exact norm_fourier_hFun_le t 0
      _ ≤ N * 3 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
  exact le_of_mul_le_mul_left h' hNpos

/-- **The non-zero frequencies of the Gram kernel.** For every $j \ge 0$ there is $C$ such that
for all natural $N \ge 1$ and real $t$,
$|\sum_{m \ne 0} \hat h_t(mN)|\, N^j \le C (1 + |t|)^j$. -/
public theorem norm_tsum_fourier_hFun_ne_zero_le (j : ℕ) :
    ∃ C : ℝ, ∀ (N : ℕ), 1 ≤ N → ∀ t : ℝ,
      ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * N)‖ * (N : ℝ) ^ j ≤
        C * (1 + |t|) ^ j := by
  obtain ⟨K, hK⟩ := fourier_hFun_decay_freq (j + 2)
  have hK0 := nonneg_of_fourier_hFun_decay hK
  have hS : Summable fun m : {m : ℤ // m ≠ 0} => 1 / |((m : ℤ) : ℝ)| ^ (j + 2) := by
    have h := (Real.summable_one_div_int_pow.mpr (by omega : 1 < j + 2)).abs
    refine (h.subtype (fun m : ℤ => m ≠ 0)).congr fun m => ?_
    simp [abs_pow]
  set S := ∑' m : {m : ℤ // m ≠ 0}, 1 / |((m : ℤ) : ℝ)| ^ (j + 2)
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨3 + K * S, fun N hN t => ?_⟩
  set T := ∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * N)
  have hNpos : (0 : ℝ) < N := by positivity
  have hτ : 0 < 1 + |t| := by positivity
  rcases le_or_gt (N : ℝ) (1 + |t|) with hNτ | hNτ
  · calc ‖T‖ * (N : ℝ) ^ j ≤ 3 * (1 + |t|) ^ j := by
          gcongr
          exact norm_tsum_ne_zero_le_three N hN t
      _ ≤ (3 + K * S) * (1 + |t|) ^ j := by
          gcongr
          linarith [mul_nonneg hK0 hS0]
  · have hb : ‖T‖ ≤ K * (1 + |t|) ^ (j + 2) / (N : ℝ) ^ (j + 2) * S := by
      refine tsum_of_norm_bounded (hS.hasSum.mul_left _) fun m => ?_
      have hm0 : ((m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast m.2
      refine (norm_fourier_hFun_le_div hK t (mul_ne_zero hm0 hNpos.ne')).trans (le_of_eq ?_)
      rw [abs_mul, mul_pow, abs_of_pos hNpos]
      field_simp
    calc ‖T‖ * (N : ℝ) ^ j
        ≤ K * (1 + |t|) ^ (j + 2) / (N : ℝ) ^ (j + 2) * S * (N : ℝ) ^ j := by gcongr
      _ = K * S * (1 + |t|) ^ j * ((1 + |t|) ^ 2 / (N : ℝ) ^ 2) := by
          field_simp
          ring
      _ ≤ K * S * (1 + |t|) ^ j * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          exact pow_le_pow_left₀ hτ.le hNτ.le 2
      _ ≤ (3 + K * S) * (1 + |t|) ^ j := by
          rw [mul_one]
          gcongr
          linarith

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
