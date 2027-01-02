/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.FourierDecay
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.GramPoisson
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Poisson summation for smoothly weighted sums at a real scale

For reals $X \ge 1$ and $\tau$, the smoothly weighted sum
$F_X(\tau) = \sum_n w(n/X)^2 n^{i\tau}$, with $w$ the smooth weight on $[1, 2]$, satisfies
$F_X(\tau) = X^{1 + i\tau} \sum_{m \in \mathbb{Z}} \hat h_\tau(mX)$ by Poisson summation, where
$h_\tau(u) = w(u)^2 u^{i\tau}$. Hence
$|F_X(\tau)| \le X |\hat h_\tau(0)| + X |\sum_{m \ne 0} \hat h_\tau(mX)|$; the first term is
small by the decay of $\hat h_\tau(0)$ in $\tau$ and the second is controlled by the
approximate functional equation. This is the reflection step of the proof given here of
Heath-Brown's large values estimate
([Heath-Brown, *A large values estimate for Dirichlet polynomials*][heathbrown1979largevalues]
(not read; unverified)).

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
  (Theorem 1.6)][guth2024largevalues], who credit the theorem to Heath-Brown
* [Heath-Brown, *A large values estimate for Dirichlet polynomials*][heathbrown1979largevalues]
  (not read; unverified)
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Asymptotics
open scoped FourierTransform Real

/-- **Smoothly weighted sums with the squared weight.** For reals $X$ and $\tau$, the sum
$\sum_n w(n/X)^2 n^{i\tau}$ over the integers $n \in [X, 2X]$ (outside of which the weight
vanishes), where $w$ is the smooth weight on $[1, 2]$. -/
@[expose] public def weightSqSum (X τ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ((weight ((n : ℝ) / X) ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ (I * τ)

-- Fourier transform of the rescaled function `u ↦ h_t(u / X)`.
private theorem fourier_hFun_comp_div_real {X : ℝ} (hX : 0 < X) (t ξ : ℝ) :
    𝓕 (fun u => hFun t (u / X)) ξ = X * 𝓕 (hFun t) (ξ * X) := by
  have hX0 : X ≠ 0 := hX.ne'
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  have : (fun u : ℝ => 𝐞 (-(u * ξ)) • hFun t (u / X)) =
      fun u => (fun v => 𝐞 (-(v * (ξ * X))) • hFun t v) (u / X) := by
    funext u
    dsimp only
    rw [show u / X * (ξ * X) = u * ξ by field_simp]
  rw [this, Measure.integral_comp_div (fun v => 𝐞 (-(v * (ξ * X))) • hFun t v) X,
    abs_of_pos hX, Complex.real_smul]

private theorem continuous_hFun_comp_div' (X : ℝ) (t : ℝ) :
    Continuous fun u : ℝ => hFun t (u / X) :=
  (contDiff_hFun t).continuous.comp (continuous_id.div_const _)

private theorem hFun_comp_div_eq_zero' {X : ℝ} (hX : 0 < X) (t : ℝ) {u : ℝ}
    (hu : u ∉ Set.Icc X (2 * X)) : hFun t (u / X) = 0 := by
  refine hFun_eq_zero_of_notMem t fun h => hu ⟨?_, ?_⟩
  · have := h.1
    rwa [le_div_iff₀ hX, one_mul] at this
  · have := h.2
    rwa [div_le_iff₀ hX] at this

private theorem isBigO_hFun_comp_div' {X : ℝ} (hX : 0 < X) (t : ℝ) :
    (fun u : ℝ => hFun t (u / X)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [(isCompact_Icc (a := X) (b := 2 * X)).compl_mem_cocompact] with u hu
  rw [hFun_comp_div_eq_zero' hX t hu, norm_zero, zero_mul]

private theorem isBigO_fourier_hFun_comp_div' {X : ℝ} (hX : 1 ≤ X) (t : ℝ) :
    (𝓕 fun u : ℝ => hFun t (u / X)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  obtain ⟨K, hK⟩ := fourier_hFun_decay_freq 2
  have hK0 := nonneg_of_fourier_hFun_decay hK
  have hXpos : 0 < X := by linarith
  refine IsBigO.of_bound (K * (1 + |t|) ^ 2) ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with x hx
  have hx0 : x ≠ 0 := hx
  rw [fourier_hFun_comp_div_real hXpos t, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hXpos.le, Real.norm_of_nonneg (by positivity),
    Real.rpow_neg (abs_nonneg x), Real.rpow_two]
  have h := norm_fourier_hFun_le_div hK t (mul_ne_zero hx0 hXpos.ne')
  rw [abs_mul, mul_pow, abs_of_pos hXpos] at h
  calc X * ‖𝓕 (hFun t) (x * X)‖
      ≤ X * (K * (1 + |t|) ^ 2 / (|x| ^ 2 * X ^ 2)) := by gcongr
    _ = K * (1 + |t|) ^ 2 * (|x| ^ 2)⁻¹ * (1 / X) := by field_simp
    _ ≤ K * (1 + |t|) ^ 2 * (|x| ^ 2)⁻¹ * 1 := by
        gcongr
        exact div_le_one_of_le₀ hX (by positivity)
    _ = _ := mul_one _

-- The sum over all integers reduces to the integers in `[X, 2X]`.
private theorem tsum_hFun_comp_div' {X : ℝ} (hX : 1 ≤ X) (t : ℝ) :
    ∑' n : ℤ, hFun t ((n : ℝ) / X) =
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, hFun t ((n : ℝ) / X) := by
  have hXpos : 0 < X := by linarith
  rw [tsum_eq_sum (s := (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).map Nat.castEmbedding), Finset.sum_map]
  · simp
  · intro n hn
    refine hFun_comp_div_eq_zero' hXpos t fun h => hn ?_
    have h₁ : X ≤ (n : ℝ) := h.1
    have h₂ : (n : ℝ) ≤ 2 * X := h.2
    have hn0 : (0 : ℤ) ≤ n := by
      have : (0 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      have : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0
      rw [← this]
      push_cast
      rfl
    simp only [Finset.mem_map, Finset.mem_Icc, Nat.castEmbedding_apply]
    refine ⟨n.toNat, ⟨Nat.ceil_le.mpr (by rw [hcast]; exact h₁),
      Nat.le_floor (by rw [hcast]; exact h₂)⟩, Int.toNat_of_nonneg hn0⟩

/-- **Poisson summation for smoothly weighted sums.** For reals $X \ge 1$ and $\tau$,
$|\sum_n w(n/X)^2 n^{i\tau}| = X |\sum_{m \in \mathbb{Z}} \hat h_\tau(mX)|$. -/
public theorem norm_weightSqSum_eq {X : ℝ} (hX : 1 ≤ X) (τ : ℝ) :
    ‖weightSqSum X τ‖ = X * ‖∑' m : ℤ, 𝓕 (hFun τ) (m * X)‖ := by
  have hXpos : 0 < X := by linarith
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay (continuous_hFun_comp_div' X τ)
    one_lt_two (isBigO_hFun_comp_div' hXpos τ) (isBigO_fourier_hFun_comp_div' hX τ) 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at hP
  have hS : ∑' m : ℤ, 𝓕 (fun u => hFun τ (u / X)) m = X * ∑' m : ℤ, 𝓕 (hFun τ) (m * X) := by
    simp_rw [fourier_hFun_comp_div_real hXpos τ]
    exact tsum_mul_left
  have hW : weightSqSum X τ = (X : ℂ) ^ (I * τ) *
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, hFun τ ((n : ℝ) / X) := by
    unfold weightSqSum hFun
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e : (n : ℂ) = (((n : ℝ) / X : ℝ) : ℂ) * (X : ℂ) := by
      rw [← ofReal_mul, div_mul_cancel₀ _ hXpos.ne']
      push_cast
      rfl
    rw [e, mul_cpow_ofReal_nonneg (div_nonneg hn0 hXpos.le) hXpos.le]
    ring
  rw [hW, norm_mul, norm_cpow_eq_rpow_re_of_pos hXpos, ← tsum_hFun_comp_div' hX τ, hP, hS,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hXpos.le]
  simp

/-- **Main term and tail of smoothly weighted sums.** For reals $X \ge 1$ and $\tau$,
$|\sum_n w(n/X)^2 n^{i\tau}| \le X |\hat h_\tau(0)| + X |\sum_{m \ne 0} \hat h_\tau(mX)|$. -/
public theorem norm_weightSqSum_le {X : ℝ} (hX : 1 ≤ X) (τ : ℝ) :
    ‖weightSqSum X τ‖ ≤
      X * ‖𝓕 (hFun τ) 0‖ + X * ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun τ) ((m : ℤ) * X)‖ := by
  have hXpos : 0 < X := by linarith
  rw [norm_weightSqSum_eq hX τ,
    tsum_int_eq_add_tsum_ne_zero (summable_fourier_hFun_real hX τ), ← mul_add]
  gcongr
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  simp

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
