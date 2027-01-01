/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Chebyshev series of Lipschitz functions

The Chebyshev coefficients of a Lipschitz function on `[-1, 1]` are absolutely summable,
and the resulting Chebyshev series recovers the function on that interval.
The proof applies Parseval's identity to the difference quotients of the even periodic
function `θ ↦ f (cos θ)`. The module also defines the Chebyshev projection, the Chebyshev
interpolant, and the Bernstein ellipse.

At the Chebyshev points `cos (j π / n)`, `T_k` takes the values of `T_m` whenever
`k ≡ ±m (mod 2n)`, so for `m ≤ n` the degree-`n` Chebyshev interpolant of `T_k` is `T_m`
(`chebInterp_T_of_modEq`). Interpolating the Chebyshev series of a Lipschitz function term by
term, each `T_k` with `k > n` is replaced by such a `T_m`, and the terms with `k ≤ n` are kept,
so for every `n` the interpolation error on `[-1, 1]` is at most twice the sum of `|a_k|` over
`k > n` (`norm_sub_chebInterp_le_of_lipschitz`). For `n = 0` the single Chebyshev point is `1`,
every `T_k` interpolates to `T_0`, and the bound reads `|f(x) - f(1)| ≤ 2 ∑_{k ≥ 1} |a_k|`; the
case `n ≥ 1` stated in ATAP is a special case.
-/

@[expose] public section

open AddCircle Filter MeasureTheory Polynomial Real Topology

namespace MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted

/-- The open Bernstein ellipse `E_ρ = {z : |z - 1| + |z + 1| < ρ + ρ⁻¹}` with foci `±1`. -/
def bernsteinEllipse (ρ : ℝ) : Set ℂ :=
  {z | ‖z - 1‖ + ‖z + 1‖ < ρ + ρ⁻¹}

/-- The `k`-th Chebyshev coefficient `a_k = (c_k/π) ∫_0^π f(cos θ) cos(k θ) dθ` of
`f : ℝ → ℂ` on `[-1, 1]`, with `c_0 = 1` and `c_k = 2` for `k ≥ 1` (ATAP Chapter 3). -/
noncomputable def chebCoeff (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  (((if k = 0 then 1 else 2) / π : ℝ) : ℂ) *
    ∫ θ in (0 : ℝ)..π, f (cos θ) * (cos (k * θ) : ℂ)

/-- The Chebyshev projection `f_n(x) = ∑_{k ≤ n} a_k T_k(x)`, evaluated at `x`. -/
noncomputable def chebProj (f : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), chebCoeff f k * (((Chebyshev.T ℝ k).eval x : ℝ) : ℂ)

/-- The Chebyshev interpolant: the complex polynomial of degree `≤ n` interpolating `f` at the
Chebyshev points `x_j = cos(j π / n)`, `0 ≤ j ≤ n`. -/
noncomputable def chebInterp (f : ℝ → ℂ) (n : ℕ) : ℂ[X] :=
  Lagrange.interpolate (Finset.univ : Finset (Fin (n + 1)))
    (fun j => ((Chebyshev.node n j : ℝ) : ℂ)) (fun j => f (Chebyshev.node n j))

/-- **Characterization of the Chebyshev interpolant.** A polynomial is `chebInterp f n`
exactly when its degree is at most `n` (including the zero polynomial) and it has
value `f (Chebyshev.node n j)` at each of the `n + 1` Chebyshev nodes. -/
theorem eq_chebInterp_iff (f : ℝ → ℂ) (n : ℕ) (p : ℂ[X]) :
    p = chebInterp f n ↔
      p.degree < (↑(n + 1 : ℕ) : WithBot ℕ) ∧
        ∀ j : Fin (n + 1), p.eval (Chebyshev.node n j : ℂ) = f (Chebyshev.node n j) := by
  have hnode : Function.Injective (fun j : Fin (n + 1) => (Chebyshev.node n j : ℂ)) := by
    intro i j h
    apply Fin.ext
    exact (Chebyshev.strictAntiOn_node n).injOn
      (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt)) (Complex.ofReal_injective h)
  simpa only [chebInterp, Finset.card_univ, Fintype.card_fin, Finset.mem_univ, forall_const] using
    (Lagrange.eq_interpolate_iff (fun j : Fin (n + 1) => f (Chebyshev.node n j))
      (s := Finset.univ) hnode.injOn (f := p)).symm

/-- **Chebyshev coefficients of a basis polynomial.** The coefficient of index $k$ of $T_m$ is
$1$ for $k=m$ and $0$ otherwise, by Chebyshev orthogonality. -/
theorem chebCoeff_T (m k : ℕ) :
    chebCoeff (fun x ↦ ((Chebyshev.T ℝ m).eval x : ℝ)) k = if k = m then 1 else 0 := by
  have hInt : (∫ θ in (0 : ℝ)..π,
      ((Chebyshev.T ℝ m).eval (cos θ) : ℝ) * (cos (k * θ) : ℂ)) =
      ((∫ x, (Chebyshev.T ℝ m).eval x * (Chebyshev.T ℝ k).eval x
        ∂Chebyshev.measureT : ℝ) : ℂ) := by
    rw [Chebyshev.integral_measureT_eq_integral_cos, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [Complex.ofReal_mul, Chebyshev.T_real_cos, Int.cast_natCast]
  rw [chebCoeff, hInt]
  by_cases h : k = m
  · subst m
    rw [ite_eq_left rfl]
    by_cases hk : k = 0
    · subst k
      simp only [Nat.cast_zero]
      rw [Chebyshev.integral_eval_T_real_mul_self_measureT_zero, ← Complex.ofReal_mul]
      simp [Real.pi_ne_zero]
    · rw [Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hk, ite_eq_right hk,
        ← Complex.ofReal_mul]
      norm_cast
      field_simp [Real.pi_ne_zero]
  · rw [Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne (Ne.symm h)]
    simp [h]

/-- **Degree-zero Chebyshev projection.** The projection of a function to constants has value
its zeroth Chebyshev coefficient, at every evaluation point. -/
theorem chebProj_zero (f : ℝ → ℂ) (x : ℝ) : chebProj f 0 x = chebCoeff f 0 := by
  simp [chebProj, Finset.range_one]

local instance twoPiPositive : Fact (0 < 2 * π) := ⟨by positivity⟩

private theorem fourier_two_pi (n : ℤ) (t : ℝ) :
    fourier n (t : AddCircle (2 * π)) = Complex.exp ((n : ℂ) * t * Complex.I) := by
  rw [fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero]

private theorem fourierCoeff_translate (g : AddCircle (2 * π) → ℂ)
    (n : ℤ) (a : AddCircle (2 * π)) :
    fourierCoeff (fun x => g (x + a)) n = fourier n a * fourierCoeff g n := by
  simp only [fourierCoeff, smul_eq_mul, ← integral_const_mul]
  rw [← integral_add_right_eq_self
    (fun x => fourier n a * (fourier (-n) x * g x)) a]
  congr 1
  funext x
  have h_add (i : ℤ) (x y : AddCircle (2 * π)) :
      fourier i (x + y) = fourier i x * fourier i y := by
    rw [fourier_apply, smul_add, toCircle_add, Circle.coe_mul, ← fourier_apply, ← fourier_apply]
  have h_cancel : fourier n a * fourier (-n) a = 1 := by
    rw [← fourier_add, add_neg_cancel, fourier_zero]
  rw [h_add]
  calc
    _ = (fourier n a * fourier (-n) a) * (fourier (-n) x * g (x + a)) := by
      rw [h_cancel, one_mul]
    _ = _ := by ring

private theorem fourierCoeff_differenceQuotient (g : C(AddCircle (2 * π), ℂ))
    (t : ℝ) (n : ℤ) :
    fourierCoeff (fun x => t⁻¹ • (g (x + (t : AddCircle (2 * π))) - g x)) n =
      (t⁻¹ • (fourier n (t : AddCircle (2 * π)) - 1)) * fourierCoeff g n := by
  have hsub :
      fourierCoeff (fun x => g (x + (t : AddCircle (2 * π))) - g x) n =
        fourierCoeff (fun x => g (x + (t : AddCircle (2 * π)))) n - fourierCoeff g n := by
    simp only [fourierCoeff, smul_sub]
    apply integral_sub
    all_goals
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)
  simp only [Complex.real_smul]
  change fourierCoeff ((↑t⁻¹ : ℂ) • (fun x => g (x + (t : AddCircle (2 * π))) - g x)) n = _
  rw [fourierCoeff.const_smul, hsub, fourierCoeff_translate, smul_eq_mul]
  ring

private theorem tendsto_fourier_differenceQuotient (n : ℤ) :
    Tendsto (fun t : ℝ => t⁻¹ • (fourier n (t : AddCircle (2 * π)) - 1))
      (𝓝[≠] 0) (𝓝 ((n : ℂ) * Complex.I)) := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp ((n : ℂ) * z * Complex.I))
      ((n : ℂ) * Complex.I) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (n : ℂ)).mul_const Complex.I).cexp
  simpa only [zero_add, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, fourier_two_pi]
    using h.comp_ofReal.tendsto_slope_zero

private theorem summable_weighted_fourierCoeff {g : C(AddCircle (2 * π), ℂ)} {K : NNReal}
    (hg : ∀ x (t : ℝ), ‖g (x + (t : AddCircle (2 * π))) - g x‖ ≤ (K : ℝ) * |t|) :
    Summable (fun n : ℤ => (‖(n : ℂ) * Complex.I * fourierCoeff g n‖ ^ 2 : ℝ)) := by
  -- Take the limit for each finite set of frequencies under the same Parseval bound.
  apply summable_of_sum_le (c := (K : ℝ) ^ 2) (fun n => sq_nonneg _)
  intro s
  let q (t : ℝ) : C(AddCircle (2 * π), ℂ) :=
    ⟨fun x => t⁻¹ • (g (x + (t : AddCircle (2 * π))) - g x), by fun_prop⟩
  have hlim (n : ℤ) :
      Tendsto (fun t : ℝ => ‖fourierCoeff (q t) n‖ ^ 2)
        (𝓝[≠] 0) (𝓝 (‖(n : ℂ) * Complex.I * fourierCoeff g n‖ ^ 2)) := by
    simpa only [q, ContinuousMap.coe_mk, fourierCoeff_differenceQuotient] using
      ((tendsto_fourier_differenceQuotient n).mul_const (fourierCoeff g n)).norm.pow 2
  refine le_of_tendsto (tendsto_finsetSum s fun n _ => hlim n) ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht
  have ht0 : t ≠ 0 := ht
  have hbound (x : AddCircle (2 * π)) : ‖q t x‖ ≤ (K : ℝ) := by
    calc
      ‖q t x‖ = |t|⁻¹ * ‖g (x + (t : AddCircle (2 * π))) - g x‖ := by
        simp [q, Real.norm_eq_abs]
      _ ≤ |t|⁻¹ * ((K : ℝ) * |t|) := by gcongr; exact hg x t
      _ = K := by field_simp [abs_ne_zero.mpr ht0]
  let q₂ := ContinuousMap.toLp 2 haarAddCircle ℂ (q t)
  have hsum := hasSum_sq_fourierCoeff q₂
  simp_rw [q₂, fourierCoeff_toLp] at hsum
  refine (hsum.summable.sum_le_tsum s (fun n _ => sq_nonneg _)).trans ?_
  rw [hsum.tsum_eq]
  have h_integral :
      (∫ x, ‖q₂ x‖ ^ 2 ∂haarAddCircle) = ∫ x, ‖q t x‖ ^ 2 ∂haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℂ) (q t)] with x hx
    rw [show q₂ x = q t x from hx]
  have hconst : (∫ _ : AddCircle (2 * π), (K : ℝ) ^ 2 ∂haarAddCircle) = (K : ℝ) ^ 2 := by
    simp
  rw [h_integral, ← hconst]
  exact integral_mono
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
    (integrable_const _) (fun x => pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2)


private theorem summable_norm_fourierCoeff {g : C(AddCircle (2 * π), ℂ)} {K : NNReal}
    (hg : ∀ x (t : ℝ), ‖g (x + (t : AddCircle (2 * π))) - g x‖ ≤ (K : ℝ) * |t|) :
    Summable (fun n : ℤ => ‖fourierCoeff g n‖) := by
  have hWeight := summable_weighted_fourierCoeff hg
  have hInv : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hZero : Summable (fun n : ℤ => if n = 0 then ‖fourierCoeff g 0‖ else 0) :=
    summable_of_hasFiniteSupport <| (Set.finite_singleton (0 : ℤ)).subset <| by
      intro n hn
      by_contra hne
      exact hn (ite_eq_right hne)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((hWeight.add hInv).add hZero)
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hproduct :
        ‖(n : ℂ) * Complex.I * fourierCoeff g n‖ * |(n : ℝ)|⁻¹ = ‖fourierCoeff g n‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast]
      field_simp [abs_ne_zero.mpr hnR]
    have hinv : (|(n : ℝ)|⁻¹) ^ 2 = 1 / (n : ℝ) ^ 2 := by rw [inv_pow, sq_abs, one_div]
    have hAM := two_mul_le_add_pow_two ‖(n : ℂ) * Complex.I * fourierCoeff g n‖ |(n : ℝ)|⁻¹
    rw [mul_assoc, hproduct, hinv] at hAM
    simp only [hn, ite_false, add_zero]
    linarith [norm_nonneg (fourierCoeff g n)]

private theorem fourierCoeff_eq_cos_integral {f : ℝ → ℂ} {g : C(AddCircle (2 * π), ℂ)}
    (hg : ∀ t : ℝ, g (t : AddCircle (2 * π)) = f (cos t)) (n : ℤ) :
    fourierCoeff g n = (1 / π : ℝ) • ∫ t in (0 : ℝ)..π, f (cos t) * (cos (n * t) : ℂ) := by
  have hcont : Continuous (fun t : ℝ => f (cos t)) := by
    simp_rw [← hg]
    exact g.continuous.comp (AddCircle.continuous_mk' _)
  let F (t : ℝ) : ℂ := Complex.exp ((-n : ℤ) * (t : ℂ) * Complex.I) * f (cos t)
  have hF : Continuous F := by
    apply Continuous.mul (by fun_prop) hcont
  rw [fourierCoeff_eq_intervalIntegral _ _ (-π), show -π + 2 * π = π by ring]
  simp_rw [hg, fourier_two_pi, smul_eq_mul]
  change (1 / (2 * π) : ℝ) • (∫ t in -π..π, F t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (-π) 0) (hF.intervalIntegrable 0 π)]
  rw [← show (∫ t in (0 : ℝ)..π, F (-t)) = ∫ t in -π..(0 : ℝ), F t by
    simpa only [neg_zero] using intervalIntegral.integral_comp_neg F (a := 0) (b := π)]
  have hFneg : Continuous (fun t => F (-t)) := by fun_prop
  rw [← intervalIntegral.integral_add (hFneg.intervalIntegrable 0 π) (hF.intervalIntegrable 0 π)]
  have hpair (t : ℝ) : F (-t) + F t = (2 : ℂ) * (f (cos t) * (cos (n * t) : ℂ)) := by
    rw [Complex.ofReal_cos, mul_left_comm, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.two_cos, mul_add]
    have h₁ : -(n : ℂ) * -(t : ℂ) * Complex.I = (n : ℂ) * t * Complex.I := by ring
    have h₂ : -(n : ℂ) * (t : ℂ) * Complex.I = -((n : ℂ) * t) * Complex.I := by ring
    simp only [F, cos_neg, Int.cast_neg, Complex.ofReal_neg, h₁, h₂]
    ring
  simp_rw [hpair, intervalIntegral.integral_const_mul, Complex.real_smul]
  push_cast
  field_simp

private theorem chebCoeff_eq_fourierCoeff {f : ℝ → ℂ} {g : C(AddCircle (2 * π), ℂ)}
    (hg : ∀ t : ℝ, g (t : AddCircle (2 * π)) = f (cos t)) (k : ℕ) :
    chebCoeff f k = (if k = 0 then 1 else 2 : ℂ) * fourierCoeff g k := by
  rw [chebCoeff, fourierCoeff_eq_cos_integral hg, Complex.real_smul]
  push_cast
  split_ifs <;> push_cast <;> ring

/-- **Chebyshev series of Lipschitz functions** (ATAP Theorem 3.1): if `f` is Lipschitz on
`[-1, 1]`, its Chebyshev coefficients are absolutely summable and `f(x) = ∑ a_k T_k(x)` for every
`x ∈ [-1, 1]` (so the series converges absolutely and uniformly). -/
theorem hasSum_chebCoeff_of_lipschitz {f : ℝ → ℂ} {K : NNReal}
    (hf : LipschitzOnWith K f (Set.Icc (-1) 1)) :
    Summable (fun k => ‖chebCoeff f k‖) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        HasSum (fun k => chebCoeff f k * (((Chebyshev.T ℝ k).eval x : ℝ) : ℂ)) (f x) := by
  have hLip : LipschitzWith K (fun t => f (cos t)) := by
    intro t u
    have hcos : edist (cos t) (cos u) ≤ edist t u := by
      simpa only [ENNReal.coe_one, one_mul] using Real.lipschitzWith_cos t u
    refine (hf (cos_mem_Icc t) (cos_mem_Icc u)).trans ?_
    gcongr
  have hper : Function.Periodic (fun t => f (cos t)) (2 * π) :=
    fun t => congrArg f (Real.cos_periodic t)
  let g : C(AddCircle (2 * π), ℂ) := ⟨hper.lift, by
    apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    simpa only [Function.comp_def, hper.lift_coe] using hLip.continuous⟩
  have hg (t : ℝ) : g (t : AddCircle (2 * π)) = f (cos t) := hper.lift_coe t
  have hnorm : Summable (fun n : ℤ => ‖fourierCoeff g n‖) := by
    apply summable_norm_fourierCoeff (K := K)
    intro x t
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← AddCircle.coe_add, hg, hg]
    simpa only [add_sub_cancel_left, Real.norm_eq_abs] using hLip.norm_sub_le (u + t) u
  constructor
  · have hnat := hnorm.comp_injective (i := fun k : ℕ => (k : ℤ)) Nat.cast_injective
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hnat.mul_left 2)
    intro k
    rw [chebCoeff_eq_fourierCoeff hg, norm_mul]
    dsimp only [Function.comp_apply]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    split_ifs <;> norm_num
  intro x hx
  obtain ⟨θ, _, rfl⟩ := Real.surjOn_cos hx
  let F (n : ℤ) := fourierCoeff g n * fourier n (θ : AddCircle (2 * π))
  let A (k : ℕ) := chebCoeff f k * (((Chebyshev.T ℝ k).eval (cos θ) : ℝ) : ℂ)
  have hF : HasSum F (f (cos θ)) := by
    simpa only [F, smul_eq_mul, hg] using
      has_pointwise_sum_fourier_series_of_summable hnorm.of_norm (θ : AddCircle (2 * π))
  have hnat : Summable (fun k : ℕ => F k) :=
    hF.summable.comp_injective Nat.cast_injective
  have hpos := (summable_nat_add_iff 1).mpr hnat
  have hneg : Summable (fun k : ℕ => F (-((k : ℤ) + 1))) :=
    hF.summable.comp_injective (i := fun k : ℕ => -((k : ℤ) + 1)) (by
      intro i j h
      exact Nat.cast_injective (add_right_cancel (neg_injective h)))
  -- Pair opposite frequencies, counting the mode at zero just once.
  have hzero : A 0 = F 0 := by
    simp [A, F, chebCoeff_eq_fourierCoeff hg]
  have hpair (k : ℕ) (hk : k ≠ 0) : A k = F k + F (-(k : ℤ)) := by
    have hnegCoeff : fourierCoeff g (-(k : ℤ)) = fourierCoeff g k := by
      rw [fourierCoeff_eq_cos_integral hg, fourierCoeff_eq_cos_integral hg]
      simp only [Int.cast_neg, neg_mul, cos_neg]
    simp only [A, F, chebCoeff_eq_fourierCoeff hg, ite_eq_right hk, hnegCoeff,
      Chebyshev.T_real_cos, fourier_two_pi, Int.cast_neg, Int.cast_natCast,
      Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [mul_comm (2 : ℂ) (fourierCoeff g k), mul_assoc, Complex.two_cos, mul_add]
    simp only [neg_mul]
  change HasSum A (f (cos θ))
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.range_one, Finset.sum_singleton, hzero]
  have htail := hpos.hasSum.add hneg.hasSum
  have htotal : ((∑' k : ℕ, F ((k + 1 : ℕ) : ℤ)) +
      ∑' k : ℕ, F (-((k : ℤ) + 1))) = f (cos θ) - F 0 := by
    apply eq_sub_of_add_eq
    rw [add_comm _ (F 0), ← add_assoc]
    have hnat' := hnat.tsum_eq_zero_add
    simp only [Nat.cast_zero] at hnat'
    rw [← hnat', ← tsum_of_nat_of_neg_add_one hnat hneg, hF.tsum_eq]
  rw [← htotal]
  refine htail.congr_fun fun k => ?_
  simpa only [Nat.cast_add, Nat.cast_one] using hpair (k + 1) (by omega)

/-- **Chebyshev projection error as a series tail.** For a function that is Lipschitz on
$[-1,1]$, at any $x \in [-1,1]$ the error of its degree-$n$ Chebyshev projection is the sum
of the terms of its Chebyshev series of indices $n+1,n+2,\ldots$. -/
theorem hasSum_chebCoeff_tail_of_lipschitz {f : ℝ → ℂ} {L : NNReal}
    (hf : LipschitzOnWith L f (Set.Icc (-1) 1)) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    HasSum (fun k : ℕ ↦
      chebCoeff f (k + (n + 1)) * (((Chebyshev.T ℝ (k + (n + 1))).eval x : ℝ) : ℂ))
      (f x - chebProj f n x) := by
  exact (hasSum_nat_add_iff' (n + 1)).mpr ((hasSum_chebCoeff_of_lipschitz hf).2 x hx)

/-- At the Chebyshev points `cos (j π / n)`, `T_k` and `T_m` agree when `k ≡ ±m (mod 2n)`. -/
private theorem eval_T_node_eq_of_modEq {n k m : ℕ}
    (hkm : k ≡ m [MOD 2 * n] ∨ k + m ≡ 0 [MOD 2 * n]) (j : ℕ) :
    (Chebyshev.T ℝ k).eval (Chebyshev.node n j) = (Chebyshev.T ℝ m).eval (Chebyshev.node n j) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Chebyshev.node]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [Chebyshev.node, Chebyshev.T_real_cos, Int.cast_natCast]
  rcases hkm with h | h
  · obtain ⟨q, hq⟩ := Nat.modEq_iff_dvd.mp h
    have hk : (k : ℝ) = m - 2 * n * q := by
      have := congrArg (Int.cast : ℤ → ℝ) hq
      push_cast at this
      linarith
    have hθ : (k : ℝ) * (j * π / n) = m * (j * π / n) + ((-(q * j) : ℤ) : ℝ) * (2 * π) := by
      rw [hk]
      push_cast
      field_simp
      ring
    rw [hθ, Real.cos_add_int_mul_two_pi]
  · obtain ⟨q, hq⟩ := Nat.modEq_iff_dvd.mp h
    have hk : (k : ℝ) = -m - 2 * n * q := by
      have := congrArg (Int.cast : ℤ → ℝ) hq
      push_cast at this
      linarith
    have hθ : (k : ℝ) * (j * π / n) = -(m * (j * π / n)) + ((-(q * j) : ℤ) : ℝ) * (2 * π) := by
      rw [hk]
      push_cast
      field_simp
      ring
    rw [hθ, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- **Aliasing of Chebyshev polynomials at the Chebyshev points.** If `m ≤ n` and
`k ≡ ±m (mod 2n)`, then `T_k` and `T_m` take the same values at the `n + 1` Chebyshev points
`cos (j π / n)`, so the degree-`n` Chebyshev interpolant of `T_k` is `T_m`. -/
theorem chebInterp_T_of_modEq {n k m : ℕ} (hm : m ≤ n)
    (hkm : k ≡ m [MOD 2 * n] ∨ k + m ≡ 0 [MOD 2 * n]) :
    chebInterp (fun x ↦ (((Chebyshev.T ℝ k).eval x : ℝ) : ℂ)) n = Chebyshev.T ℂ m := by
  refine ((eq_chebInterp_iff _ n _).mpr ⟨?_, fun j ↦ ?_⟩).symm
  · rw [Chebyshev.degree_T ℂ (m : ℤ), Int.natAbs_natCast]
    exact_mod_cast Nat.lt_succ_of_le hm
  · rw [eval_T_node_eq_of_modEq hkm]
    simp

/-- For `n ≥ 1`, each index `k` has an alias `m ≤ n` at the Chebyshev points, `k` itself when
`k ≤ n`: reduce `k` modulo `2n`, then reflect a remainder `r > n` to `2n - r`. -/
private theorem exists_modEq_alias {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ m ≤ n, (k ≤ n → m = k) ∧ (k ≡ m [MOD 2 * n] ∨ k + m ≡ 0 [MOD 2 * n]) := by
  have hr : k % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
  by_cases h : k % (2 * n) ≤ n
  · exact ⟨k % (2 * n), h, fun hk ↦ Nat.mod_eq_of_lt (by omega),
      Or.inl (Nat.mod_modEq k _).symm⟩
  · refine ⟨2 * n - k % (2 * n), by omega, fun hk ↦ absurd ?_ h, Or.inr ?_⟩
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact hk
    · have h₁ : k + (2 * n - k % (2 * n)) ≡ k % (2 * n) + (2 * n - k % (2 * n)) [MOD 2 * n] :=
        (Nat.mod_modEq k _).symm.add_right _
      rw [Nat.add_sub_cancel' hr.le] at h₁
      exact h₁.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)

/-- The degree-`n` Chebyshev interpolant of a Lipschitz function, evaluated at any `z`, is the sum
of its Chebyshev coefficients times the interpolants of the `T_k`, evaluated at `z`. -/
private theorem hasSum_eval_chebInterp_of_lipschitz {f : ℝ → ℂ} {L : NNReal}
    (hf : LipschitzOnWith L f (Set.Icc (-1) 1)) (n : ℕ) (z : ℂ) :
    HasSum (fun k ↦ chebCoeff f k *
        (chebInterp (fun x ↦ (((Chebyshev.T ℝ k).eval x : ℝ) : ℂ)) n).eval z)
      ((chebInterp f n).eval z) := by
  have heval (g : ℝ → ℂ) : (chebInterp g n).eval z = ∑ j : Fin (n + 1),
      g (Chebyshev.node n j) * (Lagrange.basis Finset.univ
        (fun i : Fin (n + 1) ↦ ((Chebyshev.node n i : ℝ) : ℂ)) j).eval z := by
    simp only [chebInterp, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  simp only [heval, Finset.mul_sum]
  refine hasSum_sum fun j _ ↦ ?_
  simpa only [mul_assoc] using
    ((hasSum_chebCoeff_of_lipschitz hf).2 _ Chebyshev.node_mem_Icc).mul_right
      ((Lagrange.basis Finset.univ (fun i : Fin (n + 1) ↦ ((Chebyshev.node n i : ℝ) : ℂ)) j).eval z)

/-- **Chebyshev interpolation error and the coefficient tail.** If `f` is Lipschitz on `[-1, 1]`,
then for every `n` and every `x ∈ [-1, 1]` the error of the degree-`n` Chebyshev interpolant of
`f` is at most twice the sum of the absolute values of its Chebyshev coefficients of index above
`n`. The case `n ≥ 1` is the classical statement; for `n = 0` the interpolant is the constant
`f 1`. -/
theorem norm_sub_chebInterp_le_of_lipschitz {f : ℝ → ℂ} {L : NNReal}
    (hf : LipschitzOnWith L f (Set.Icc (-1) 1)) {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) :
    ‖f x - (chebInterp f n).eval (x : ℂ)‖ ≤ 2 * ∑' k, ‖chebCoeff f (k + (n + 1))‖ := by
  -- Each `T_k` interpolates to some `T_{m k}`, with `m k = k` for `k ≤ n`. For `n = 0` the only
  -- node is `1`, where every `T_k` is `1`, so `m = 0`; otherwise use the aliases modulo `2n`.
  obtain ⟨m, hmk, hinterp0⟩ : ∃ m : ℕ → ℕ, (∀ k ≤ n, m k = k) ∧
      ∀ k : ℕ, chebInterp (fun y ↦ (((Chebyshev.T ℝ k).eval y : ℝ) : ℂ)) n =
        Chebyshev.T ℂ ((m k : ℕ) : ℤ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨fun _ ↦ 0, fun k hk ↦ (Nat.le_zero.mp hk).symm, fun k ↦ ?_⟩
      refine ((eq_chebInterp_iff _ 0 _).mpr ⟨?_, fun j ↦ ?_⟩).symm
      · simp
      · simp [Chebyshev.node]
    · choose m hmn hmk hkm using exists_modEq_alias (n := n) hn
      exact ⟨m, hmk, fun k ↦ chebInterp_T_of_modEq (hmn k) (hkm k)⟩
  have hT (j : ℕ) : ‖(((Chebyshev.T ℝ j).eval x : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr hx)
  have hinterp (k : ℕ) :
      (chebInterp (fun y ↦ (((Chebyshev.T ℝ k).eval y : ℝ) : ℂ)) n).eval (x : ℂ) =
        (((Chebyshev.T ℝ (m k)).eval x : ℝ) : ℂ) := by
    rw [hinterp0 k]
    simp
  let d : ℕ → ℂ := fun k ↦ chebCoeff f k *
    ((((Chebyshev.T ℝ k).eval x : ℝ) : ℂ) - (((Chebyshev.T ℝ (m k)).eval x : ℝ) : ℂ))
  have hdiff : HasSum d (f x - (chebInterp f n).eval (x : ℂ)) := by
    have := ((hasSum_chebCoeff_of_lipschitz hf).2 x hx).sub
      (hasSum_eval_chebInterp_of_lipschitz hf n x)
    simpa only [hinterp, ← mul_sub] using this
  have hhead : ∑ i ∈ Finset.range (n + 1), d i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [d, hmk i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  have htail := (hasSum_nat_add_iff' (n + 1)).mpr hdiff
  rw [hhead, sub_zero] at htail
  have hsum : Summable (fun k ↦ ‖chebCoeff f (k + (n + 1))‖) :=
    (summable_nat_add_iff (n + 1)).mpr (hasSum_chebCoeff_of_lipschitz hf).1
  refine htail.norm_le_of_bounded (hsum.hasSum.mul_left 2) fun k ↦ ?_
  calc ‖d (k + (n + 1))‖ ≤ ‖chebCoeff f (k + (n + 1))‖ * (1 + 1) := by
        rw [norm_mul]
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add (hT _) (hT _))
    _ = 2 * ‖chebCoeff f (k + (n + 1))‖ := by ring

end MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted
