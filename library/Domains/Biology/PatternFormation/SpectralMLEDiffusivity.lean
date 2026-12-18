/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Probability.OrnsteinUhlenbeck
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.Series.StolzCesaro
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral estimation of diffusivity

Mode `k : ℕ` labels the `(k+1)`st *nonconstant* real Fourier mode; a cutoff of `N` uses exactly
`Finset.range N`. In these coordinates `−Δ` multiplies by the positive eigenvalue `λₖ`.
The data term uses `∫₀ᵀ Xₖ dXₖ = (Xₖ(T)² − Xₖ(0)² − bₖ² T)/2` for constant modal volatility
`bₖ`: no driving Wiener path is needed. The fitted reaction is a separate input; its retained
coordinates need not be determined
by the observed modes. In the paper's score, the diffusivity contrast at fixed reaction matches
the likelihood weights when `α = γ` and independent modal noises have variances per unit time
`bₖ² = σ² λₖ^(-2γ)` with common `σ > 0`. The common factor `1/σ²` and parameter-independent
terms do not affect the maximizer. Arbitrary `bₖ` or other weights do not imply this interpretation.

The last two results treat the expected diffusivity information in the zero-start linear heat
model. This is not the random observed curvature, nor the information after profiling out unknown
reaction parameters.
-/

@[expose] public section

namespace SpectralDiffusivity

open Filter MeasureTheory
open scoped Topology

noncomputable section

/-- For real contrast `α`, the cutoff pairing of modal integrals `vₖ` with eigenvalues `λₖ`
uses weights `λₖ^(1+2α)` on `0 ≤ k < N`; for `N = 0` the sum is empty.
Sources: Pasemann et al., arXiv:2005.09421, §2.2, equation (21), in eigenbasis coordinates. -/
def pairing (lam : ℕ → ℝ) (α : ℝ) (N : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, lam k ^ (1 + 2 * α) * v k

/-- For modal paths `x k t` up to time `T`, the denominator is the sum over `k < N` of
`λₖ^(1+2α) λₖ ∫₀ᵀ xₖ² dt`, i.e. the integrated squared norm of `(-Δ)^(1+α) Xᴺ` for positive
Laplacian eigenvalues. Time integrals use Lean's interval-integral convention.
Sources: Pasemann et al., arXiv:2005.09421, equation (21). -/
def energy (lam : ℕ → ℝ) (α T : ℝ) (N : ℕ) (x : ℕ → ℝ → ℝ) : ℝ :=
  pairing lam α N fun k ↦ lam k * ∫ t in 0..T, x k t ^ 2

/-- With mode path `x`, horizon `T`, and constant volatility `b`, the observed self-integral
is evaluated as `(x(T)² − x(0)² − b² T)/2`. This expression equals `∫ x dx` for a continuous
Itô process with quadratic variation `b² T` on `[0,T]`.
Sources: Pasemann et al., arXiv:2005.09421, equation (21); the modal endpoint form is Itô's
formula for the square. -/
def selfIntegral (b T : ℝ) (x : ℝ → ℝ) : ℝ :=
  (x T ^ 2 - x 0 ^ 2 - b ^ 2 * T) / 2

/-- For observed paths `x`, fitted reaction coordinates `f`, noise amplitudes `b`, cutoff `N`,
contrast `α`, eigenvalues `lam` and horizon `T`, the estimate is the weighted sum of
`∫₀ᵀ xₖ fₖ dt − ∫₀ᵀ xₖ dxₖ`, divided by the energy. The self-integral is in endpoint form.
At zero energy the totalized quotient is zero, not an identified parameter. This is a
plug-in contrast for general `b`. The likelihood weighting in (21) requires `α = γ`, positive
`λₖ`, and independent modal noise rates `bₖ² = σ² λₖ^(-2γ)` for a common `σ > 0`. The retained
reaction pairing must be available in addition to the modal observations.
Sources: Pasemann et al., arXiv:2005.09421, §2.2, equation (21). -/
def estimate (lam b : ℕ → ℝ) (α T : ℝ) (N : ℕ) (x f : ℕ → ℝ → ℝ) : ℝ :=
  (pairing lam α N (fun k ↦ ∫ t in 0..T, x k t * f k t) -
    pairing lam α N (fun k ↦ selfIntegral (b k) T (x k))) / energy lam α T N x

/-- At fixed fitted reaction `f`, for mode volatilities `b`, paths `x`, cutoff `N`, weights
from `lam, α`, and horizon `T`, write `A` for the weighted reaction integral minus the weighted
self-integral and `D` for the energy. If `D > 0`, a candidate `z` maximizes `u A − u² D/2`
over all real `u` exactly when `z` is the quotient in (21). This is an unconstrained contrast fit
for arbitrary `b`. Its likelihood interpretation uses `α = γ`, positive `λₖ`, and independent
noises with `bₖ² = σ² λₖ^(-2γ)` for a common `σ > 0`; the algebraic equivalence does not.
Sources: Pasemann et al., arXiv:2005.09421, §2.2, first score equation and (21);
uniqueness by completing the square is derived here. -/
theorem maximizes_iff (lam b : ℕ → ℝ) (α T : ℝ) (N : ℕ) (x f : ℕ → ℝ → ℝ)
    (hD : 0 < energy lam α T N x) (z : ℝ) :
    let A := pairing lam α N (fun k ↦ ∫ t in 0..T, x k t * f k t) -
      pairing lam α N (fun k ↦ selfIntegral (b k) T (x k))
    let L := fun u : ℝ ↦ u * A - u ^ 2 * energy lam α T N x / 2
    (∀ u, L u ≤ L z) ↔ z = estimate lam b α T N x f := by
  intro A L
  set D := energy lam α T N x
  change (∀ u, L u ≤ L z) ↔ z = A / D
  have gap (u : ℝ) : L (A / D) - L u = D * (u - A / D) ^ 2 / 2 := by
    change (A / D * A - (A / D) ^ 2 * D / 2) - (u * A - u ^ 2 * D / 2) = _
    field_simp [hD.ne']
    ring
  constructor
  · intro h
    by_contra hn
    have hp := mul_pos hD (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    linarith [gap z, h (A / D)]
  · rintro rfl u
    linarith [gap u, mul_nonneg hD.le (sq_nonneg (u - A / D))]

/-- Suppose the cutoff energy is nonzero and each observed mode below `N` satisfies its
integrated square Itô identity: the self-integral equals `−θ λₖ ∫ xₖ² + ∫ xₖ fₖ + bₖ wₖ`,
where `f` is the true reaction and `wₖ` denotes the unscaled integral `∫ xₖ dWₖ`. For any
fitted reaction `g`, the error is its reaction pairing less the true pairing and the noise
pairing, each divided by the same energy. This is the algebraic step after Itô's formula.
Sources: Pasemann et al., arXiv:2005.09421, equations (5), (21) and (22). -/
theorem error_decomposition (lam b w : ℕ → ℝ) (θ α T : ℝ) (N : ℕ)
    (x f g : ℕ → ℝ → ℝ) (hD : energy lam α T N x ≠ 0)
    (hmode : ∀ k < N, selfIntegral (b k) T (x k) =
      -θ * (lam k * ∫ t in 0..T, x k t ^ 2) + (∫ t in 0..T, x k t * f k t) + b k * w k) :
    estimate lam b α T N x g - θ =
      pairing lam α N (fun k ↦ ∫ t in 0..T, x k t * g k t) / energy lam α T N x -
      pairing lam α N (fun k ↦ ∫ t in 0..T, x k t * f k t) / energy lam α T N x -
      pairing lam α N (fun k ↦ b k * w k) / energy lam α T N x := by
  have hs : pairing lam α N (fun k ↦ selfIntegral (b k) T (x k)) =
      -θ * energy lam α T N x + pairing lam α N (fun k ↦ ∫ t in 0..T, x k t * f k t) +
        pairing lam α N (fun k ↦ b k * w k) := by
    unfold energy pairing
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only
    rw [hmode k (Finset.mem_range.mp hk)]
    ring
  unfold estimate
  rw [hs]
  field_simp [hD]
  ring

/-- In the zero-start linear heat model with known reaction (zero), mode `k` has decay
`θ λₖ` and noise amplitude `bₖ ≠ 0`. For `θ, λₖ, T > 0`, the instantaneous expected
likelihood curvature `λₖ² E[Xₖ(t)²]/bₖ²` simplifies by the OU covariance to
`λₖ (1 − exp(−2 θ λₖ t))/(2θ)`. Integrate this expression up to `T` and sum the first `N`
nonconstant modes. No stationarity of the initial state is assumed.
Sources: Pasemann et al., arXiv:2005.09421, (14), (21), Lemma 4 at `α = γ`;
this finite-time reference information uses the zero-start OU covariance. -/
def heatInformation (lam : ℕ → ℝ) (θ T : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, ∫ t in 0..T, lam k / (2 * θ) * (1 - Real.exp (-2 * θ * lam k * t))

open ProbabilityTheory in
open scoped NNReal ProbabilityTheory in
/-- Suppose `T ≥ 0` and each of the first `N` modes is zero-start Ornstein–Uhlenbeck under `P`,
with positive decay `θ λₖ`, nonzero volatility `bₖ`, and `θ` and every retained `λₖ` positive.
Then the linear-reference information is the sum of the time-integrated variances multiplied by
`λₖ²/bₖ²`. The modes need not be independent for this diagonal identity.
Sources: Pasemann et al., arXiv:2005.09421, (14), (21) at `α = γ`, and Lemma 4;
the equality follows from the zero-start OU covariance. -/
theorem heatInformation_eq_integrated_variance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam b : ℕ → ℝ) (X : ℕ → ℝ≥0 → Ω → ℝ) {θ T : ℝ} (N : ℕ) (hT : 0 ≤ T) (hθ : 0 < θ)
    (hl : ∀ k < N, 0 < lam k) (hb : ∀ k < N, b k ≠ 0)
    (hX : ∀ k < N, IsOrnsteinUhlenbeckFromZero (θ * lam k) (b k) (X k) P) :
    heatInformation lam θ T N = ∑ k ∈ Finset.range N,
      ∫ t in 0..T, lam k ^ 2 / b k ^ 2 * Var[X k t.toNNReal; P] := by
  unfold heatInformation
  refine Finset.sum_congr rfl fun k hk ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
  have hkn := Finset.mem_range.mp hk
  have h := hX k hkn
  rw [Set.uIcc_of_le hT] at ht
  rw [← covariance_self (h.isGaussianProcess.aemeasurable _), h.covariance_eval,
    ouCovariance_self, Real.coe_toNNReal _ ht.1]
  rw [show -2 * (θ * lam k) * t = -2 * θ * lam k * t by ring]
  field_simp [hθ.ne', (hl k hkn).ne', hb k hkn]

private theorem mode_information {l θ T : ℝ} (hθ : 0 < θ) :
    (∫ t in 0..T, l / (2 * θ) * (1 - Real.exp (-2 * θ * l * t))) =
      T * l / (2 * θ) - (1 - Real.exp (-2 * θ * l * T)) / (4 * θ ^ 2) := by
  let F := fun t : ℝ ↦ t * l / (2 * θ) + Real.exp (-2 * θ * l * t) / (4 * θ ^ 2)
  have h (t : ℝ) : HasDerivAt F (l / (2 * θ) * (1 - Real.exp (-2 * θ * l * t))) t := by
    have h₁ := ((hasDerivAt_id t).mul_const l).div_const (2 * θ)
    have h₂ := (((hasDerivAt_id t).const_mul (-2 * θ * l)).exp).div_const (4 * θ ^ 2)
    convert h₁.add h₂ using 1
    · rfl
    · simp only [id_eq, one_mul, mul_one]
      field_simp [hθ.ne']
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [F]
  ring

private theorem increment_limit {p : ℝ} :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ (p + 1) - (n : ℝ) ^ (p + 1)) / (n : ℝ) ^ p)
      atTop (𝓝 (p + 1)) := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ (p + 1)) (p + 1) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := 1) (p := p + 1) (Or.inl one_ne_zero))
  have hi : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact inv_pos.mpr (Nat.cast_pos.mpr hn)
  apply (hd.tendsto_slope_zero_right.comp hi).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : (n : ℝ) + 1 = (n : ℝ) * (1 + (n : ℝ)⁻¹) := by field_simp
  simp only [Function.comp_apply, smul_eq_mul, inv_inv, Real.one_rpow]
  rw [he, Real.mul_rpow hn'.le (by positivity), Real.rpow_add_one hn'.ne']
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hn' p)]

/-- For positive diffusivity and horizon, positive eigenvalues and positive spatial dimension
`d`, assume the Weyl asymptotic `λₖ/k^(2/d) → Λ` (mode subscripts here start at zero; the
initial term does not affect the limit). The expected information of the zero-start linear heat
model divided by `N^(1+2/d)` tends to `T Λ / (2 θ (1+2/d))`. In particular, for the positive
Weyl constant of a periodic box this is a nonzero leading coefficient.
Sources: Pasemann et al., arXiv:2005.09421, §2.1 and Lemma 4, equations (23)–(25) at `α = γ`;
the Fisher normalization divides the energy by the squared noise intensity. -/
theorem heatInformation_limit (lam : ℕ → ℝ) {θ T Λ : ℝ} {d : ℕ} (hθ : 0 < θ)
    (hT : 0 < T) (hd : 0 < d) (hl : ∀ k, 0 < lam k)
    (hweyl : Tendsto (fun n : ℕ ↦ lam n / (n : ℝ) ^ (2 / (d : ℝ))) atTop (𝓝 Λ)) :
    Tendsto (fun N : ℕ ↦ heatInformation lam θ T N / (N : ℝ) ^ (2 / (d : ℝ) + 1)) atTop
      (𝓝 (T * Λ / (2 * θ * (2 / (d : ℝ) + 1)))) := by
  let p : ℝ := 2 / (d : ℝ)
  have hp : 0 < p := div_pos (by norm_num) (Nat.cast_pos.mpr hd)
  have hu := add_pos hp zero_lt_one
  have hi : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
  let R := fun n : ℕ ↦ (1 - Real.exp (-2 * θ * lam n * T)) / (4 * θ ^ 2) / (n : ℝ) ^ p
  have hr : Tendsto R atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) (by simpa using hi.const_mul (1 / (4 * θ ^ 2)))
    · have he := Real.exp_le_one_iff.mpr (show -2 * θ * lam n * T ≤ 0 by
        nlinarith [mul_pos (mul_pos hθ (hl n)) hT])
      exact div_nonneg (div_nonneg (sub_nonneg.mpr he) (by positivity))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · dsimp [R]
      rw [div_eq_mul_inv _ ((n : ℝ) ^ p)]
      gcongr
      linarith [Real.exp_pos (-2 * θ * lam n * T)]
  have hs : Tendsto (fun n : ℕ ↦
      (heatInformation lam θ T (n + 1) - heatInformation lam θ T n) / (n : ℝ) ^ p)
      atTop (𝓝 (T / (2 * θ) * Λ)) := by
    convert ((hweyl.const_mul (T / (2 * θ))).sub hr) using 1
    · funext n
      simp only [heatInformation, Finset.sum_range_succ, add_sub_cancel_left]
      rw [mode_information hθ]
      dsimp [p, R]
      ring
    · simp
  change Tendsto _ atTop (𝓝 (T * Λ / (2 * θ * (p + 1))))
  rw [show T * Λ / (2 * θ * (p + 1)) = (T / (2 * θ) * Λ) / (p + 1) by
    field_simp [hθ.ne', hu.ne']]
  apply MetaMathlibExt.stolz_cesaro
  · intro i j hij
    exact Real.rpow_lt_rpow (Nat.cast_nonneg _) (Nat.cast_lt.mpr hij) hu
  · exact (tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop
  · apply ((hs.div (increment_limit (p := p)) hu.ne').congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [Nat.cast_add, Nat.cast_one]
    exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) p).ne' _ _

end

end SpectralDiffusivity
