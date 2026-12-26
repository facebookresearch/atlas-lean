/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import MathlibExt.Probability.LangevinMonteCarlo
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MathlibExt.Analysis.Convex.GradientDescent
import MathlibExt.MeasureTheory.OptimalTransport.Existence
import MathlibExt.Probability.Distributions.GaussianDensity
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Wasserstein convergence of Langevin Monte Carlo

Let `f : ℝ^p → ℝ` be differentiable, `m`-strongly convex and with `M`-Lipschitz gradient, let `π`
be the probability measure with density proportional to `e^{-f}`, and let `ν k` be the law of the
`k`-th iterate of the Langevin Monte Carlo algorithm `ϑ (k + 1) = ϑ k - h ∇f(ϑ k) + √(2h) ξ (k + 1)`
(`lmcStep`). For `0 < h ≤ 2 / (m + M)`,
`W₂(ν K, π) ≤ (1 - m h)^K W₂(ν 0, π) + 1.82 (M / m) (h p)^{1/2}`
([A. S. Dalalyan, *Further and stronger analogy between sampling and optimization: Langevin Monte
Carlo and gradient descent* (Theorem 1(a))][dalalyan2017further]).

## Main results

* `wasserstein_lmc_le'`: the bound, from every initial law `ν 0`.
* `wasserstein_lmc_le`: the bound with the source's hypotheses, among them a finite second moment
  of `ν 0`, which the proof does not need.

## Proof

The source couples the chain with a stationary Langevin diffusion. The proof here uses
discrete-time objects only.

* *Contraction.* For `0 < h ≤ 2 / (m + M)` the gradient step `x ↦ x - h ∇f(x)` is
  `(1 - m h)`-Lipschitz, by a co-coercivity inequality for `∇f - m • id` derived from the
  first-order strong convexity inequality and the descent lemma. Driving two chains with the same
  Gaussian noise, from an optimal coupling, gives `W₂(P_h μ, P_h ν) ≤ (1 - m h) W₂(μ, ν)` for the
  Langevin Monte Carlo step `P_h`.
* *A-priori bias bound.* Metropolis-adjusted Hamiltonian Monte Carlo, whose proposal is `L`
  leapfrog steps followed by a momentum flip, leaves `π ⊗ 𝒩(0, I)` invariant: the proposal is an
  involution and preserves Lebesgue measure, being a composition of shears, and `π ⊗ 𝒩(0, I)` has
  density proportional to `e^{-(f x + ‖v‖² / 2)}`. Coupling one Langevin Monte Carlo step of size
  `δ` with one such Metropolis–Hastings step over the time `√(2δ)`, and letting `L → ∞`, which
  makes the rejection probability vanish, gives `W₂(P_δ π, π) ≤ K δ^{3/2}` for small `δ`.
* *Moment bound.* Comparing the second moments about the minimizer of `f` before and after one step
  of size `δ → 0`, with the a-priori bound, gives `∫ ‖∇f‖² dπ ≤ M p`, the source's Lemma 2.
* *One-step bias.* One step of size `h` is coupled with `n` steps of size `h / n` driven by the same
  Gaussian increments. As `n → ∞` this gives
  `W₂(P_h π, π) ≤ M (M p)^{1/2} h² / 2 + (2√2 / 3) M p^{1/2} h^{3/2} ≤ 1.82 M h (h p)^{1/2}`,
  as `M h ≤ 2`.
* *Recursion.* The triangle inequality for `W₂` through `P_h π` and a geometric sum.

## References

* [A. S. Dalalyan, *Further and stronger analogy between sampling and optimization: Langevin Monte
  Carlo and gradient descent*][dalalyan2017further]
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open MathlibExt.Probability.LangevinMonteCarlo
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)

namespace MathlibExt.Probability.LangevinMonteCarloWanted

/-! ### Deterministic estimates for the gradient step -/

private lemma lipschitzWith_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖) :
    LipschitzWith ⟨M, hM⟩ (gradient f) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    exact hsmooth x y

private lemma bregman_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hdiff : Differentiable ℝ f)
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖) (a b : E) :
    f a - f b - inner ℝ (gradient f b) (a - b) ≤ M / 2 * ‖a - b‖ ^ 2 := by
  have h := MetaMathlibExt.gradientDescent_descent_lemma hM hdiff
    (lipschitzWith_gradient hM hsmooth) b (a - b)
  rw [add_sub_cancel] at h
  linarith

private lemma le_of_conv_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {f : E → ℝ} {m M : ℝ} (hM : 0 ≤ M)
    (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : E, m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖) : m ≤ M := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h1 := hconv v 0
  have h2 := bregman_le hM hdiff hsmooth v 0
  have hpos : 0 < ‖v - 0‖ ^ 2 := by rw [sub_zero]; exact pow_pos (norm_pos_iff.2 hv) 2
  nlinarith

/-- For every `c`, `(2 c - (M - m) c²) ‖u‖² ≤ ⟪u, x - y⟫` with `u = ∇f(x) - ∇f(y) - m (x - y)`:
co-coercivity of `∇f - m • id` (take `c = 1 / (M - m)`), in a form valid also when `M = m`. -/
private lemma cocoercive_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {m M : ℝ} (hM : 0 ≤ M) (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : E, m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖) (x y : E) (c : ℝ) :
    (2 * c - (M - m) * c ^ 2) * ‖(gradient f x - gradient f y) - m • (x - y)‖ ^ 2 ≤
      inner ℝ ((gradient f x - gradient f y) - m • (x - y)) (x - y) := by
  set d := x - y with hd
  set u := (gradient f x - gradient f y) - m • d with hu
  have a1 := hconv (x - c • u) y
  have a2 := bregman_le hM hdiff hsmooth (x - c • u) x
  have a3 := hconv (y + c • u) x
  have a4 := bregman_le hM hdiff hsmooth (y + c • u) y
  have e1 : x - c • u - y = d - c • u := by rw [hd]; abel
  have e2 : x - c • u - x = -(c • u) := by abel
  have e3 : y + c • u - x = -(d - c • u) := by rw [hd]; abel
  have e4 : y + c • u - y = c • u := by abel
  rw [e1] at a1
  rw [e2] at a2
  rw [e3] at a3
  rw [e4] at a4
  have n1 : ‖d - c • u‖ ^ 2 = ‖d‖ ^ 2 - 2 * c * inner ℝ d u + c ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have n2 : ‖c • u‖ ^ 2 = c ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [norm_neg] at a2 a3
  rw [n1] at a1 a3
  rw [n2] at a2 a4
  simp only [inner_sub_right, inner_neg_right, inner_smul_right] at a1 a2 a3 a4
  have huu : ‖u‖ ^ 2 = inner ℝ (gradient f x) u - inner ℝ (gradient f y) u - m * inner ℝ d u := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; rw [hu]
    rw [inner_sub_left, inner_sub_left, inner_smul_left]
    simp
  have hud : inner ℝ u d = inner ℝ (gradient f x) d - inner ℝ (gradient f y) d - m * ‖d‖ ^ 2 := by
    rw [hu, inner_sub_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp
  have hdu : inner ℝ d u = inner ℝ u d := real_inner_comm _ _
  rw [hdu] at a1 a3 huu
  rw [hud]
  rw [hud] at a1 a3 huu
  linear_combination a1 + a2 + a3 + a4 + 2 * c * huu

/-- **Contraction of the gradient step** (the source's Lemma 1, here from co-coercivity of
`∇f - m • id`): for `0 < h ≤ 2 / (m + M)`, `x ↦ x - h ∇f(x)` is `(1 - m h)`-Lipschitz. -/
private lemma norm_gradStep_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {m M h : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hmM : m ≤ M)
    (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : E, m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (hh : 0 < h) (hh2 : h ≤ 2 / (m + M)) (x y : E) :
    ‖(x - h • gradient f x) - (y - h • gradient f y)‖ ≤ (1 - m * h) * ‖x - y‖ := by
  have hmh : h * (m + M) ≤ 2 := by
    rw [le_div_iff₀ (by linarith)] at hh2; linarith
  have hκ : 0 ≤ 1 - m * h := by nlinarith
  set d := x - y with hd
  set u := (gradient f x - gradient f y) - m • d with hu
  have hrw : (x - h • gradient f x) - (y - h • gradient f y) = (1 - m * h) • d - h • u := by
    rw [hu, hd]
    module
  have key : h ^ 2 * ‖u‖ ^ 2 ≤ 2 * (1 - m * h) * h * inner ℝ u d := by
    rcases hκ.lt_or_eq with hκ' | hκ'
    · have hc := cocoercive_aux hM hdiff hconv hsmooth x y (h / (2 * (1 - m * h)))
      rw [← hu] at hc
      have hfac : h ^ 2 ≤ 2 * (1 - m * h) * h *
          (2 * (h / (2 * (1 - m * h))) - (M - m) * (h / (2 * (1 - m * h))) ^ 2) := by
        rw [show 2 * (1 - m * h) * h *
            (2 * (h / (2 * (1 - m * h))) - (M - m) * (h / (2 * (1 - m * h))) ^ 2) =
            h ^ 2 * (2 - (M - m) * h / (2 * (1 - m * h))) by field_simp]
        have : (M - m) * h / (2 * (1 - m * h)) ≤ 1 := by
          rw [div_le_one (by linarith)]; nlinarith
        nlinarith [sq_nonneg h]
      have hu2 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
      calc h ^ 2 * ‖u‖ ^ 2 ≤ 2 * (1 - m * h) * h *
            (2 * (h / (2 * (1 - m * h))) - (M - m) * (h / (2 * (1 - m * h))) ^ 2) * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hfac hu2
        _ ≤ 2 * (1 - m * h) * h * inner ℝ u d := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hc (by positivity)
    · have hMm : M ≤ m := by nlinarith
      have hu0 : ‖u‖ ^ 2 ≤ 0 := by
        by_contra hpos
        have hpos : 0 < ‖u‖ ^ 2 := not_le.mp hpos
        have hu1 : ‖u‖ ≠ 0 := fun h0 => by simp [h0] at hpos
        have hc := cocoercive_aux hM hdiff hconv hsmooth x y
          ((|inner ℝ u d| + 1) / (2 * ‖u‖ ^ 2))
        rw [← hu] at hc
        have h1 : (2 * ((|inner ℝ u d| + 1) / (2 * ‖u‖ ^ 2))) * ‖u‖ ^ 2 =
            |inner ℝ u d| + 1 := by field_simp
        have h2 : 0 ≤ -(M - m) * ((|inner ℝ u d| + 1) / (2 * ‖u‖ ^ 2)) ^ 2 * ‖u‖ ^ 2 := by
          have : 0 ≤ -(M - m) := by linarith
          positivity
        have h3 := le_abs_self (inner ℝ u d)
        nlinarith
      rw [← hκ']
      nlinarith [sq_nonneg h]
  have hsq : ‖(1 - m * h) • d - h • u‖ ^ 2 ≤ ((1 - m * h) * ‖d‖) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hκ, abs_of_pos hh, real_inner_comm]
    simp only [RCLike.conj_to_real]
    nlinarith [key]
  rw [hrw]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **Synchronous coupling.** If the gradient step `x ↦ x - h ∇f(x)` is `ρ`-Lipschitz, then one
Langevin Monte Carlo step is `ρ`-Lipschitz for `W₂`: drive both chains with the same Gaussian
noise, starting from an optimal coupling. -/
private lemma wasserstein_lmcStep_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {h ρ : ℝ} (hρ : 0 ≤ ρ)
    (hD : ∀ x y : E, ‖(x - h • gradient f x) - (y - h • gradient f y)‖ ≤ ρ * ‖x - y‖)
    (μ ν : ProbabilityMeasure E) :
    wasserstein 2 (⟨lmcStep f h μ, inferInstance⟩ : ProbabilityMeasure E)
      ⟨lmcStep f h ν, inferInstance⟩ ≤ ENNReal.ofReal ρ * wasserstein 2 μ ν := by
  obtain ⟨γ₀, hγ₀, hcost⟩ :=
    MathlibExt.MeasureTheory.OptimalTransport.Existence.exists_isCoupling_lintegral_eq_transportCost
      2 μ ν
  have hg : Measurable (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ f)
  set φ : E × E → E := fun q => q.1 - h • gradient f q.1 + Real.sqrt (2 * h) • q.2 with hφ
  have hφm : Measurable φ := measurable_lmcUpdate f h
  set T : (E × E) × E → E × E := fun w => (φ (w.1.1, w.2), φ (w.1.2, w.2)) with hT
  have hTm : Measurable T := by
    refine (hφm.comp ?_).prodMk (hφm.comp ?_) <;> fun_prop
  let Γ : ProbabilityMeasure (E × E) :=
    ⟨((γ₀ : Measure (E × E)).prod (stdGaussian E)).map T, inferInstance⟩
  have hfst : ∀ (κ : ProbabilityMeasure E) (j : E × E → E), Measurable j →
      (κ : Measure E) = (γ₀ : Measure (E × E)).map j →
      ((γ₀ : Measure (E × E)).prod (stdGaussian E)).map (fun w => φ (j w.1, w.2)) =
        lmcStep f h κ := by
    intro κ j hj hκ
    have e : (fun w : (E × E) × E => φ (j w.1, w.2)) = φ ∘ Prod.map j id := rfl
    rw [e, ← Measure.map_map hφm (hj.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hj measurable_id, Measure.map_id, ← hκ]
    rfl
  have hcoup : IsCoupling (⟨lmcStep f h μ, inferInstance⟩ : ProbabilityMeasure E)
      ⟨lmcStep f h ν, inferInstance⟩ Γ := by
    refine ⟨?_, ?_⟩
    · change lmcStep f h μ = (((γ₀ : Measure (E × E)).prod (stdGaussian E)).map T).map Prod.fst
      rw [Measure.map_map measurable_fst hTm]
      exact (hfst μ Prod.fst measurable_fst hγ₀.1).symm
    · change lmcStep f h ν = (((γ₀ : Measure (E × E)).prod (stdGaussian E)).map T).map Prod.snd
      rw [Measure.map_map measurable_snd hTm]
      exact (hfst ν Prod.snd measurable_snd hγ₀.2).symm
  have hD' : ∀ x y : E, edist (x - h • gradient f x) (y - h • gradient f y) ≤
      ENNReal.ofReal ρ * edist x y := by
    intro x y
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_mul hρ]
    exact ENNReal.ofReal_le_ofReal (hD x y)
  have hDm : Measurable fun z : E × E =>
      edist (z.1 - h • gradient f z.1) (z.2 - h • gradient f z.2) ^ (2 : ℝ) := by
    have : Measurable fun z : E × E => (z.1 - h • gradient f z.1, z.2 - h • gradient f z.2) := by
      fun_prop
    exact (measurable_edist.comp this).pow_const _
  have hcostΓ : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(Γ : Measure (E × E)) ≤
      ENNReal.ofReal ρ ^ (2 : ℝ) * transportCost 2 μ ν := by
    change ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ)
        ∂(((γ₀ : Measure (E × E)).prod (stdGaussian E)).map T) ≤ _
    rw [lintegral_map (measurable_edist.pow_const _) hTm]
    have e1 : ∀ w : (E × E) × E, edist (T w).1 (T w).2 ^ (2 : ℝ) =
        edist (w.1.1 - h • gradient f w.1.1) (w.1.2 - h • gradient f w.1.2) ^ (2 : ℝ) := by
      intro w
      simp only [hT, hφ, edist_add_right]
    simp_rw [e1]
    have hmap : ((γ₀ : Measure (E × E)).prod (stdGaussian E)).map Prod.fst =
        (γ₀ : Measure (E × E)) := by
      rw [Measure.map_fst_prod]; simp
    have hred : ∫⁻ w : (E × E) × E,
        edist (w.1.1 - h • gradient f w.1.1) (w.1.2 - h • gradient f w.1.2) ^ (2 : ℝ)
          ∂((γ₀ : Measure (E × E)).prod (stdGaussian E)) =
        ∫⁻ z : E × E, edist (z.1 - h • gradient f z.1) (z.2 - h • gradient f z.2) ^ (2 : ℝ)
          ∂(γ₀ : Measure (E × E)) := by
      conv_rhs => rw [← hmap]
      rw [lintegral_map hDm measurable_fst]
    rw [hred, ← hcost, ← lintegral_const_mul _ (measurable_edist.pow_const _)]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.rpow_le_rpow (hD' z.1 z.2) (by norm_num)
  calc wasserstein 2 (⟨lmcStep f h μ, inferInstance⟩ : ProbabilityMeasure E)
        ⟨lmcStep f h ν, inferInstance⟩
      ≤ (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(Γ : Measure (E × E))) ^ (1 / (2 : ℝ)) :=
        wasserstein_le_of_isCoupling (by norm_num) hcoup
    _ ≤ (ENNReal.ofReal ρ ^ (2 : ℝ) * transportCost 2 μ ν) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow hcostΓ (by norm_num)
    _ = ENNReal.ofReal ρ * wasserstein 2 μ ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, wasserstein]
        norm_num

/-- The second moment of the standard Gaussian on `ℝ^p` is `p`. -/
private lemma integral_norm_sq_stdGaussian (p : ℕ) :
    ∫ v, ‖v‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) = p := by
  set b := EuclideanSpace.basisFun (Fin p) ℝ
  have hL2 : MemLp id 2 (stdGaussian (EuclideanSpace ℝ (Fin p))) := IsGaussian.memLp_two_id
  have hsq : ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ ^ 2 = ∑ i, inner ℝ (b i) v ^ 2 :=
    fun v => (b.sum_sq_inner_right v).symm
  simp_rw [hsq]
  rw [integral_finsetSum]
  · have hi : ∀ i, ∫ v, inner ℝ (b i) v ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) = 1 := by
      intro i
      have h := covarianceBilin_apply hL2 (b i) (b i)
      rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h
      have hmean : ∫ x, id x ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) = 0 :=
        integral_id_stdGaussian
      rw [hmean, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow] at h
      simp only [sub_zero] at h
      rw [h]
      congr 1
      funext v
      ring
    simp [hi]
  · intro i _
    have := (hL2.const_inner (b i)).integrable_sq
    simpa using this

/-- **Sum of independent centered Gaussians.** `√s ξ + √δ ξ'` has the law of `√(s + δ) ξ`. -/
private lemma map_add_smul_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s δ : ℝ} (hs : 0 ≤ s)
    (hδ : 0 ≤ δ) :
    (((stdGaussian E).map (fun v => Real.sqrt s • v)).prod (stdGaussian E)).map
      (fun q : E × E => q.1 + Real.sqrt δ • q.2) =
      (stdGaussian E).map (fun v => Real.sqrt (s + δ) • v) := by
  have hm : Measurable fun v : E => Real.sqrt δ • v := by fun_prop
  have e : (fun q : E × E => q.1 + Real.sqrt δ • q.2) =
      (fun q : E × E => q.1 + q.2) ∘ Prod.map id (fun v => Real.sqrt δ • v) := rfl
  rw [e, ← Measure.map_map (by fun_prop) (measurable_id.prodMap hm),
    ← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id]
  change Measure.conv _ _ = _
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_map_smul, charFun_map_smul, charFun_map_smul, charFun_stdGaussian,
    charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have key : ‖Real.sqrt s • t‖ ^ 2 + ‖Real.sqrt δ • t‖ ^ 2 = ‖Real.sqrt (s + δ) • t‖ ^ 2 := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hs, Real.sq_sqrt hδ, Real.sq_sqrt (add_nonneg hs hδ)]
    ring
  have key' := congrArg (fun x : ℝ => (x : ℂ)) key
  push_cast at key'
  linear_combination -key' / 2

/-! ### Leapfrog integrator and Metropolis–Hastings invariance -/

/-- One leapfrog (Störmer–Verlet) step of size `τ` for the Hamiltonian `f x + ‖v‖² / 2`. -/
private noncomputable def leapfrog {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (τ : ℝ) (z : E × E) : E × E :=
  (z.1 + τ • (z.2 - (τ / 2) • gradient f z.1),
    (z.2 - (τ / 2) • gradient f z.1) -
      (τ / 2) • gradient f (z.1 + τ • (z.2 - (τ / 2) • gradient f z.1)))

/-- Momentum flip. -/
private def momFlip {E : Type*} [Neg E] (z : E × E) : E × E := (z.1, -z.2)

private lemma leapfrog_momFlip_leapfrog {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (τ : ℝ) (z : E × E) :
    leapfrog f τ (momFlip (leapfrog f τ z)) = momFlip z := by
  obtain ⟨x, v⟩ := z
  set w := v - (τ / 2) • gradient f x with hw
  set x' := x + τ • w with hx'
  have hu : -(w - (τ / 2) • gradient f x') - (τ / 2) • gradient f x' = -w := by abel
  have hx : x' + τ • (-w) = x := by rw [hx']; module
  simp only [leapfrog, momFlip]
  rw [← hw, ← hx', hu, hx, hw]
  ext <;> simp

private lemma iterate_leapfrog_momFlip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (τ : ℝ) (L : ℕ) (z : E × E) :
    (leapfrog f τ)^[L] (momFlip ((leapfrog f τ)^[L] z)) = momFlip z := by
  induction L generalizing z with
  | zero => rfl
  | succ L ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', leapfrog_momFlip_leapfrog, ih]

/-- The Hamiltonian Monte Carlo proposal: `L` leapfrog steps followed by a momentum flip. It is
an involution. -/
private noncomputable def hmcProposal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (τ : ℝ) (L : ℕ) (z : E × E) : E × E :=
  momFlip ((leapfrog f τ)^[L] z)

private lemma hmcProposal_hmcProposal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (τ : ℝ) (L : ℕ) (z : E × E) :
    hmcProposal f τ L (hmcProposal f τ L z) = z := by
  simp only [hmcProposal]
  rw [iterate_leapfrog_momFlip]
  simp [momFlip]

private lemma measurable_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) :
    Measurable (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

private lemma measurePreserving_shear_mom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [SFinite μ] [μ.IsAddRightInvariant] (φ : E → E) (hφ : Measurable φ) :
    MeasurePreserving (fun z : E × E => (z.1, z.2 - φ z.1)) (μ.prod μ) (μ.prod μ) := by
  refine MeasurePreserving.skew_product (f := id) (g := fun x v => v - φ x)
    (MeasurePreserving.id μ) (by fun_prop) (ae_of_all _ fun x => ?_)
  exact (measurePreserving_sub_right μ (φ x)).map_eq

private lemma measurePreserving_shear_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [SFinite μ] [μ.IsAddRightInvariant] (b : ℝ) :
    MeasurePreserving (fun z : E × E => (z.1 + b • z.2, z.2)) (μ.prod μ) (μ.prod μ) := by
  have h1 : MeasurePreserving (fun z : E × E => (z.1, z.2 + b • z.1)) (μ.prod μ) (μ.prod μ) :=
    MeasurePreserving.skew_product (f := id) (g := fun v x => x + b • v)
      (MeasurePreserving.id μ) (by fun_prop) (ae_of_all _ fun v =>
        (measurePreserving_add_right μ (b • v)).map_eq)
  have h2 := ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).comp h1).comp
    (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  convert h2 using 1
  funext z
  rfl

private lemma measurePreserving_leapfrog {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [SFinite μ] [μ.IsAddRightInvariant] (f : E → ℝ) (τ : ℝ) :
    MeasurePreserving (leapfrog f τ) (μ.prod μ) (μ.prod μ) := by
  have hg : Measurable fun x : E => (τ / 2) • gradient f x := (measurable_gradient f).const_smul _
  have h1 := measurePreserving_shear_mom μ (fun x => (τ / 2) • gradient f x) hg
  have h2 := measurePreserving_shear_pos μ τ
  have e : leapfrog f τ = ((fun z : E × E => (z.1, z.2 - (τ / 2) • gradient f z.1)) ∘
      fun z : E × E => (z.1 + τ • z.2, z.2)) ∘
        fun z : E × E => (z.1, z.2 - (τ / 2) • gradient f z.1) := by
    funext z; rfl
  rw [e]
  exact (h1.comp h2).comp h1

private lemma measurePreserving_momFlip {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [SFinite μ] [μ.IsNegInvariant] :
    MeasurePreserving (momFlip : E × E → E × E) (μ.prod μ) (μ.prod μ) :=
  (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg μ)

private lemma measurePreserving_hmcProposal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [SFinite μ] [μ.IsAddRightInvariant] [μ.IsNegInvariant] (f : E → ℝ) (τ : ℝ) (L : ℕ) :
    MeasurePreserving (hmcProposal f τ L) (μ.prod μ) (μ.prod μ) :=
  (measurePreserving_momFlip μ).comp ((measurePreserving_leapfrog μ f τ).iterate L)

/-- **Metropolis–Hastings with an involutive volume-preserving proposal** leaves the measure
with density `c e^{-H}` invariant. -/
private lemma lintegral_mh_eq {Z : Type*} [MeasurableSpace Z] {vol : Measure Z} {F : Z → Z}
    (hF : MeasurePreserving F vol vol) (hFF : ∀ z, F (F z) = z) {H : Z → ℝ} (hH : Measurable H)
    (c : ℝ) {g : Z → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, ENNReal.ofReal (c * Real.exp (-H z)) *
        (ENNReal.ofReal (min 1 (Real.exp (H z - H (F z)))) * g (F z) +
          ENNReal.ofReal (1 - min 1 (Real.exp (H z - H (F z)))) * g z) ∂vol =
      ∫⁻ z, ENNReal.ofReal (c * Real.exp (-H z)) * g z ∂vol := by
  have hFm := hF.measurable
  have hα : Measurable fun z => ENNReal.ofReal (min 1 (Real.exp (H z - H (F z)))) := by
    have : Measurable fun z => H z - H (F z) := hH.sub (hH.comp hFm)
    exact ENNReal.measurable_ofReal.comp (measurable_const.min (Real.measurable_exp.comp this))
  have hρ : Measurable fun z => ENNReal.ofReal (c * Real.exp (-H z)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp hH.neg))
  have hsym : ∀ z, ENNReal.ofReal (c * Real.exp (-H (F z))) *
      ENNReal.ofReal (min 1 (Real.exp (H (F z) - H (F (F z))))) =
      ENNReal.ofReal (c * Real.exp (-H z)) * ENNReal.ofReal (min 1 (Real.exp (H z - H (F z)))) := by
    intro z
    rw [hFF]
    rcases le_or_gt c 0 with hc | hc
    · simp [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc (Real.exp_pos _).le)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_min_of_nonneg _ _ (Real.exp_pos _).le,
      mul_one, mul_one, ← Real.exp_add, ← Real.exp_add]
    rw [show -H (F z) + (H (F z) - H z) = -H z by ring,
      show -H z + (H z - H (F z)) = -H (F z) by ring, min_comm]
  have h1 : ∫⁻ z, ENNReal.ofReal (c * Real.exp (-H z)) *
      (ENNReal.ofReal (min 1 (Real.exp (H z - H (F z)))) * g (F z)) ∂vol =
      ∫⁻ z, ENNReal.ofReal (c * Real.exp (-H z)) *
        (ENNReal.ofReal (min 1 (Real.exp (H z - H (F z)))) * g z) ∂vol := by
    set G : Z → ℝ≥0∞ := fun w => ENNReal.ofReal (c * Real.exp (-H (F w))) *
        (ENNReal.ofReal (min 1 (Real.exp (H (F w) - H (F (F w))))) * g w) with hGdef
    have hG : Measurable G := ((hρ.comp hFm).mul ((hα.comp hFm).mul hg))
    calc ∫⁻ z, ENNReal.ofReal (c * Real.exp (-H z)) *
          (ENNReal.ofReal (min 1 (Real.exp (H z - H (F z)))) * g (F z)) ∂vol
        = ∫⁻ z, G (F z) ∂vol := by
          congr 1; funext z; simp only [hGdef, hFF]
      _ = ∫⁻ w, G w ∂vol := hF.lintegral_comp hG
      _ = _ := by
          congr 1; funext w
          simp only [hGdef]
          rw [← mul_assoc, hsym w, mul_assoc]
  rw [show (fun z => ENNReal.ofReal (c * Real.exp (-H z)) *
      (ENNReal.ofReal (min 1 (Real.exp (H z - H (F z)))) * g (F z) +
        ENNReal.ofReal (1 - min 1 (Real.exp (H z - H (F z)))) * g z)) =
      fun z => ENNReal.ofReal (c * Real.exp (-H z)) *
        (ENNReal.ofReal (min 1 (Real.exp (H z - H (F z)))) * g (F z)) +
        ENNReal.ofReal (c * Real.exp (-H z)) *
          (ENNReal.ofReal (1 - min 1 (Real.exp (H z - H (F z)))) * g z) by
    funext z; rw [mul_add]]
  have hm1 : Measurable fun z => ENNReal.ofReal (c * Real.exp (-H z)) *
      (ENNReal.ofReal (min 1 (Real.exp (H z - H (F z)))) * g (F z)) :=
    hρ.mul (hα.mul (hg.comp hFm))
  have hm2 : Measurable fun z => ENNReal.ofReal (c * Real.exp (-H z)) *
      (ENNReal.ofReal (min 1 (Real.exp (H z - H (F z)))) * g z) :=
    hρ.mul (hα.mul hg)
  rw [lintegral_add_left hm1, h1, ← lintegral_add_left hm2]
  congr 1
  funext z
  rw [← mul_add, ← add_mul, ← ENNReal.ofReal_add (le_min zero_le_one (Real.exp_pos _).le)
    (sub_nonneg.2 (min_le_left _ _)), add_sub_cancel, ENNReal.ofReal_one, one_mul]

private lemma leapfrog_fst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (τ : ℝ) (z : E × E) :
    (leapfrog f τ z).1 = z.1 + τ • z.2 - (τ ^ 2 / 2) • gradient f z.1 := by
  simp only [leapfrog]; module

private lemma leapfrog_snd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (τ : ℝ) (z : E × E) :
    (leapfrog f τ z).2 =
      z.2 - (τ / 2) • (gradient f z.1 + gradient f (leapfrog f τ z).1) := by
  simp only [leapfrog, smul_add]; abel

/-- **Leapfrog trajectory bound.** If `L τ ≤ t` and `M t² ≤ 1/4`, then after `k ≤ L` leapfrog steps
of size `τ` the position has moved by at most `k τ (2 ‖v₀‖ + 3 t ‖∇f(x₀)‖)` and the momentum by at
most `k τ (‖∇f(x₀)‖ + M t (2 ‖v₀‖ + 3 t ‖∇f(x₀)‖))`. -/
private lemma leapfrog_traj_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    {τ t : ℝ} (hτ : 0 ≤ τ) (hMt : M * t ^ 2 ≤ 1 / 4) (z₀ : E × E) (L : ℕ) (hLt : L * τ ≤ t) :
    ∀ k ≤ L, ‖((leapfrog f τ)^[k] z₀).1 - z₀.1‖ ≤
        k * τ * (2 * ‖z₀.2‖ + 3 * t * ‖gradient f z₀.1‖) ∧
      ‖((leapfrog f τ)^[k] z₀).2 - z₀.2‖ ≤
        k * τ * (‖gradient f z₀.1‖ + M * t * (2 * ‖z₀.2‖ + 3 * t * ‖gradient f z₀.1‖)) := by
  set A := 2 * ‖z₀.2‖ + 3 * t * ‖gradient f z₀.1‖ with hA
  set B := ‖gradient f z₀.1‖ + M * t * A with hB
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hkL : k ≤ L := Nat.le_of_succ_le hk
    obtain ⟨ihx, ihv⟩ := ih hkL
    have hk1 : ((k + 1 : ℕ) : ℝ) * τ ≤ t :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ) hLt
    have hk0 : (k : ℝ) * τ ≤ t := le_trans (by push_cast at hk1 ⊢; nlinarith) hk1
    have hτt : τ ≤ t := le_trans (by push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hk1
    have ht : 0 ≤ t := hτ.trans hτt
    have hgn : 0 ≤ ‖gradient f z₀.1‖ := norm_nonneg _
    have hvn : 0 ≤ ‖z₀.2‖ := norm_nonneg _
    have hA0 : 0 ≤ A := by positivity
    have hB0 : 0 ≤ B := by positivity
    have hkτ0 : 0 ≤ (k : ℝ) * τ := by positivity
    set z := (leapfrog f τ)^[k] z₀ with hz
    have hsucc : (leapfrog f τ)^[k + 1] z₀ = leapfrog f τ z := Function.iterate_succ_apply' _ _ _
    rw [hsucc]
    have hvk : ‖z.2‖ ≤ ‖z₀.2‖ + k * τ * B := by
      have := norm_le_insert' z.2 z₀.2; linarith
    have hgk : ‖gradient f z.1‖ ≤ ‖gradient f z₀.1‖ + M * (k * τ * A) := by
      have h1 := hsmooth z.1 z₀.1
      have h2 := norm_le_insert' (gradient f z.1) (gradient f z₀.1)
      have h3 : M * ‖z.1 - z₀.1‖ ≤ M * (k * τ * A) := mul_le_mul_of_nonneg_left ihx hM
      linarith
    have hx : ‖(leapfrog f τ z).1 - z₀.1‖ ≤ ((k + 1 : ℕ) : ℝ) * τ * A := by
      rw [leapfrog_fst]
      have e : z.1 + τ • z.2 - (τ ^ 2 / 2) • gradient f z.1 - z₀.1 =
          (z.1 - z₀.1) + τ • z.2 - (τ ^ 2 / 2) • gradient f z.1 := by abel
      rw [e]
      have n1 : ‖(z.1 - z₀.1) + τ • z.2 - (τ ^ 2 / 2) • gradient f z.1‖ ≤
          ‖z.1 - z₀.1‖ + τ * ‖z.2‖ + τ ^ 2 / 2 * ‖gradient f z.1‖ := by
        have hs1 : ‖τ • z.2‖ = τ * ‖z.2‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
        have hs2 : ‖(τ ^ 2 / 2) • gradient f z.1‖ = τ ^ 2 / 2 * ‖gradient f z.1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 := norm_sub_le ((z.1 - z₀.1) + τ • z.2) ((τ ^ 2 / 2) • gradient f z.1)
        have h2 := norm_add_le (z.1 - z₀.1) (τ • z.2)
        linarith
      have aux : ‖z₀.2‖ + k * τ * B + τ / 2 * (‖gradient f z₀.1‖ + M * (k * τ * A)) ≤ A := by
        have h1 : (k : ℝ) * τ * B ≤ t * B := mul_le_mul_of_nonneg_right hk0 hB0
        have h2 : τ / 2 * ‖gradient f z₀.1‖ ≤ t / 2 * ‖gradient f z₀.1‖ :=
          mul_le_mul_of_nonneg_right (by linarith) hgn
        have h3' : M * (k * τ * A) ≤ M * (t * A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk0 hA0) hM
        have h3 : τ / 2 * (M * (k * τ * A)) ≤ t / 2 * (M * (t * A)) :=
          mul_le_mul (by linarith) h3' (by positivity) (by positivity)
        have h4 : M * t ^ 2 * A ≤ 1 / 4 * A := mul_le_mul_of_nonneg_right hMt hA0
        have e1 : t * B = t * ‖gradient f z₀.1‖ + M * t ^ 2 * A := by rw [hB]; ring
        have e2 : t / 2 * (M * (t * A)) = (M * t ^ 2 * A) / 2 := by ring
        have e3 : A = 2 * ‖z₀.2‖ + 3 * t * ‖gradient f z₀.1‖ := hA
        linarith
      have p1 : τ * ‖z.2‖ ≤ τ * (‖z₀.2‖ + k * τ * B) := mul_le_mul_of_nonneg_left hvk hτ
      have p2 : τ ^ 2 / 2 * ‖gradient f z.1‖ ≤
          τ ^ 2 / 2 * (‖gradient f z₀.1‖ + M * (k * τ * A)) :=
        mul_le_mul_of_nonneg_left hgk (by positivity)
      have p3 := mul_le_mul_of_nonneg_left aux hτ
      push_cast
      have e4 : ((k : ℝ) + 1) * τ * A = k * τ * A + τ * A := by ring
      have e5 : τ * (‖z₀.2‖ + k * τ * B + τ / 2 * (‖gradient f z₀.1‖ + M * (k * τ * A))) =
          τ * (‖z₀.2‖ + k * τ * B) + τ ^ 2 / 2 * (‖gradient f z₀.1‖ + M * (k * τ * A)) := by ring
      linarith
    refine ⟨hx, ?_⟩
    have hgk1 : ‖gradient f (leapfrog f τ z).1‖ ≤
        ‖gradient f z₀.1‖ + M * (((k + 1 : ℕ) : ℝ) * τ * A) := by
      have h1 := hsmooth (leapfrog f τ z).1 z₀.1
      have h2 := norm_le_insert' (gradient f (leapfrog f τ z).1) (gradient f z₀.1)
      have h3 : M * ‖(leapfrog f τ z).1 - z₀.1‖ ≤ M * (((k + 1 : ℕ) : ℝ) * τ * A) :=
        mul_le_mul_of_nonneg_left hx hM
      linarith
    rw [leapfrog_snd]
    have e : z.2 - (τ / 2) • (gradient f z.1 + gradient f (leapfrog f τ z).1) - z₀.2 =
        (z.2 - z₀.2) - (τ / 2) • (gradient f z.1 + gradient f (leapfrog f τ z).1) := by abel
    rw [e]
    have n1 := norm_sub_le (z.2 - z₀.2)
      ((τ / 2) • (gradient f z.1 + gradient f (leapfrog f τ z).1))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at n1
    have n2 := norm_add_le (gradient f z.1) (gradient f (leapfrog f τ z).1)
    have hsum : ‖gradient f z.1‖ + ‖gradient f (leapfrog f τ z).1‖ ≤ 2 * B := by
      have h1 : M * (k * τ * A) ≤ M * (t * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk0 hA0) hM
      have h2 : M * (((k + 1 : ℕ) : ℝ) * τ * A) ≤ M * (t * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk1 hA0) hM
      have e1 : B = ‖gradient f z₀.1‖ + M * (t * A) := by rw [hB]; ring
      linarith
    have p1 := mul_le_mul_of_nonneg_left (n2.trans hsum) (by positivity : (0 : ℝ) ≤ τ / 2)
    push_cast
    have e4 : ((k : ℝ) + 1) * τ * B = k * τ * B + τ * B := by ring
    have e5 : τ / 2 * (2 * B) = τ * B := by ring
    linarith

/-- **Leapfrog versus one Langevin step.** After `L` leapfrog steps of total time `t = L τ`, the
position is within `(3/2) M t³ (2 ‖v₀‖ + 3 t ‖∇f(x₀)‖)` of `x₀ + t v₀ - (t² / 2) ∇f(x₀)`. -/
private lemma leapfrog_pos_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    {τ t : ℝ} (hτ : 0 ≤ τ) (hMt : M * t ^ 2 ≤ 1 / 4) (z₀ : E × E) (L : ℕ) (hLt : L * τ = t) :
    ‖((leapfrog f τ)^[L] z₀).1 - (z₀.1 + t • z₀.2 - (t ^ 2 / 2) • gradient f z₀.1)‖ ≤
      3 / 2 * M * t ^ 3 * (2 * ‖z₀.2‖ + 3 * t * ‖gradient f z₀.1‖) := by
  have htraj := leapfrog_traj_bound hM hsmooth hτ hMt z₀ L hLt.le
  set A := 2 * ‖z₀.2‖ + 3 * t * ‖gradient f z₀.1‖ with hA
  set g₀ := gradient f z₀.1 with hg₀
  have ht : 0 ≤ t := by rw [← hLt]; positivity
  have hA0 : 0 ≤ A := by positivity
  set C := M * t ^ 2 * A + τ / 2 * (M * t * A) with hC
  have key : ∀ k ≤ L,
      ‖((leapfrog f τ)^[k] z₀).1 - (z₀.1 + ((k : ℝ) * τ) • z₀.2 -
          (((k : ℝ) * τ) ^ 2 / 2) • g₀)‖ ≤ k * τ * C ∧
        ‖((leapfrog f τ)^[k] z₀).2 - (z₀.2 - ((k : ℝ) * τ) • g₀)‖ ≤ k * τ * (M * t * A) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkL : k ≤ L := Nat.le_of_succ_le hk
      obtain ⟨iha, ihb⟩ := ih hkL
      have hk1 : ((k + 1 : ℕ) : ℝ) * τ ≤ t := by
        rw [← hLt]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ
      have hk0 : (k : ℝ) * τ ≤ t := le_trans (by push_cast at hk1 ⊢; nlinarith) hk1
      have hτt : τ ≤ t := le_trans (by push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hk1
      have hkτ0 : 0 ≤ (k : ℝ) * τ := by positivity
      obtain ⟨hxk, -⟩ := htraj k hkL
      obtain ⟨hxk1, -⟩ := htraj (k + 1) hk
      set z := (leapfrog f τ)^[k] z₀ with hz
      have hsucc : (leapfrog f τ)^[k + 1] z₀ = leapfrog f τ z := Function.iterate_succ_apply' _ _ _
      rw [hsucc] at hxk1 ⊢
      set a := z.1 - (z₀.1 + ((k : ℝ) * τ) • z₀.2 - (((k : ℝ) * τ) ^ 2 / 2) • g₀) with ha
      set b := z.2 - (z₀.2 - ((k : ℝ) * τ) • g₀) with hb
      have hgk : ‖gradient f z.1 - g₀‖ ≤ M * (k * τ * A) :=
        (hsmooth _ _).trans (mul_le_mul_of_nonneg_left hxk hM)
      have hgk1 : ‖gradient f (leapfrog f τ z).1 - g₀‖ ≤ M * (((k + 1 : ℕ) : ℝ) * τ * A) :=
        (hsmooth _ _).trans (mul_le_mul_of_nonneg_left hxk1 hM)
      constructor
      · have e : (leapfrog f τ z).1 - (z₀.1 + (((k + 1 : ℕ) : ℝ) * τ) • z₀.2 -
            ((((k + 1 : ℕ) : ℝ) * τ) ^ 2 / 2) • g₀) =
            a + τ • b - (τ ^ 2 / 2) • (gradient f z.1 - g₀) := by
          rw [leapfrog_fst, ha, hb]; push_cast; module
        rw [e]
        have n1 : ‖a + τ • b - (τ ^ 2 / 2) • (gradient f z.1 - g₀)‖ ≤
            ‖a‖ + τ * ‖b‖ + τ ^ 2 / 2 * ‖gradient f z.1 - g₀‖ := by
          have hs1 : ‖τ • b‖ = τ * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
          have hs2 : ‖(τ ^ 2 / 2) • (gradient f z.1 - g₀)‖ =
              τ ^ 2 / 2 * ‖gradient f z.1 - g₀‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h1 := norm_sub_le (a + τ • b) ((τ ^ 2 / 2) • (gradient f z.1 - g₀))
          have h2 := norm_add_le a (τ • b)
          linarith
        have p1 : τ * ‖b‖ ≤ τ * (k * τ * (M * t * A)) := mul_le_mul_of_nonneg_left ihb hτ
        have p2 : τ ^ 2 / 2 * ‖gradient f z.1 - g₀‖ ≤ τ ^ 2 / 2 * (M * (k * τ * A)) :=
          mul_le_mul_of_nonneg_left hgk (by positivity)
        have p3 : τ * (k * τ * (M * t * A)) ≤ τ * (t * (M * t * A)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk0 (by positivity)) hτ
        have p4 : τ ^ 2 / 2 * (M * (k * τ * A)) ≤ τ ^ 2 / 2 * (M * (t * A)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hk0 hA0) hM) (by positivity)
        push_cast
        have e1 : ((k : ℝ) + 1) * τ * C = k * τ * C + τ * (t * (M * t * A)) +
            τ ^ 2 / 2 * (M * (t * A)) := by rw [hC]; ring
        linarith
      · have e : (leapfrog f τ z).2 - (z₀.2 - (((k + 1 : ℕ) : ℝ) * τ) • g₀) =
            b - (τ / 2) • (gradient f z.1 - g₀) -
              (τ / 2) • (gradient f (leapfrog f τ z).1 - g₀) := by
          rw [leapfrog_snd, hb]; push_cast; module
        rw [e]
        have hs : ∀ u : E, ‖(τ / 2) • u‖ = τ / 2 * ‖u‖ := fun u => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 := norm_sub_le (b - (τ / 2) • (gradient f z.1 - g₀))
          ((τ / 2) • (gradient f (leapfrog f τ z).1 - g₀))
        have h2 := norm_sub_le b ((τ / 2) • (gradient f z.1 - g₀))
        rw [hs] at h1 h2
        have p1 : τ / 2 * ‖gradient f z.1 - g₀‖ ≤ τ / 2 * (M * (t * A)) :=
          mul_le_mul_of_nonneg_left (hgk.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hk0 hA0) hM)) (by positivity)
        have p2 : τ / 2 * ‖gradient f (leapfrog f τ z).1 - g₀‖ ≤ τ / 2 * (M * (t * A)) :=
          mul_le_mul_of_nonneg_left (hgk1.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hk1 hA0) hM)) (by positivity)
        push_cast
        have e1 : ((k : ℝ) + 1) * τ * (M * t * A) = k * τ * (M * t * A) +
            τ / 2 * (M * (t * A)) + τ / 2 * (M * (t * A)) := by ring
        linarith
  obtain ⟨hL, -⟩ := key L le_rfl
  rw [hLt] at hL
  rcases Nat.eq_zero_or_pos L with hL0 | hL0
  · subst hL0
    have ht0 : t = 0 := by rw [← hLt]; simp
    subst ht0
    simp
  have hτt : τ ≤ t := by
    rw [← hLt]
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL0
    nlinarith
  refine hL.trans ?_
  have : t * C ≤ t * (M * t ^ 2 * A + t / 2 * (M * t * A)) := by
    rw [hC]
    exact mul_le_mul_of_nonneg_left (by
      have : τ / 2 * (M * t * A) ≤ t / 2 * (M * t * A) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith) ht
  calc t * C ≤ t * (M * t ^ 2 * A + t / 2 * (M * t * A)) := this
    _ = 3 / 2 * M * t ^ 3 * A := by ring

/-- **Energy change of one leapfrog step.** With `g = ∇f(x)`, the half-step momentum
`w = v - (τ / 2) g` and the new position `x'`, one leapfrog step changes `H = f x + ‖v‖² / 2` by
at most `(M / 4) τ² ‖w‖² + (τ² / 8) (‖g‖ + ‖∇f(x')‖) M τ ‖w‖`. -/
private lemma leapfrog_energy_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : E, m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    {τ : ℝ} (hτ : 0 ≤ τ) (z : E × E) :
    |(f (leapfrog f τ z).1 + ‖(leapfrog f τ z).2‖ ^ 2 / 2) - (f z.1 + ‖z.2‖ ^ 2 / 2)| ≤
      M / 4 * τ ^ 2 * ‖z.2 - (τ / 2) • gradient f z.1‖ ^ 2 +
        τ ^ 2 / 8 * (‖gradient f z.1‖ + ‖gradient f (leapfrog f τ z).1‖) *
          (M * (τ * ‖z.2 - (τ / 2) • gradient f z.1‖)) := by
  obtain ⟨x, v⟩ := z
  set g := gradient f x with hg
  set w := v - (τ / 2) • g with hw
  set x' := x + τ • w with hx'
  set g' := gradient f x' with hg'
  have hlf1 : (leapfrog f τ (x, v)).1 = x' := rfl
  have hlf2 : (leapfrog f τ (x, v)).2 = w - (τ / 2) • g' := rfl
  simp only [hlf1, hlf2]
  have hv : v = w + (τ / 2) • g := by rw [hw]; abel
  have hsq1 : ‖w - (τ / 2) • g'‖ ^ 2 = ‖w‖ ^ 2 - τ * inner ℝ w g' + τ ^ 2 / 4 * ‖g'‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hsq2 : ‖v‖ ^ 2 = ‖w‖ ^ 2 + τ * inner ℝ w g + τ ^ 2 / 4 * ‖g‖ ^ 2 := by
    rw [hv, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hd : x' - x = τ • w := by rw [hx']; abel
  have hD1 := hconv x' x
  have hD2 := hconv x x'
  have hU1 := bregman_le hM hdiff hsmooth x' x
  have hU2 := bregman_le hM hdiff hsmooth x x'
  have hdx : x - x' = -(τ • w) := by rw [← hd]; abel
  rw [hd] at hD1 hU1
  rw [hdx] at hD2 hU2
  simp only [inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hτ, mul_pow] at hD1 hD2 hU1 hU2
  have hm' : 0 ≤ m / 2 * (τ ^ 2 * ‖w‖ ^ 2) := by positivity
  have hgg : |‖g‖ ^ 2 - ‖g'‖ ^ 2| ≤ (‖g‖ + ‖g'‖) * (M * (τ * ‖w‖)) := by
    have h1 : |‖g‖ - ‖g'‖| ≤ ‖g - g'‖ := abs_norm_sub_norm_le g g'
    have h2 : ‖g - g'‖ ≤ M * ‖x - x'‖ := hsmooth x x'
    rw [hdx, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ] at h2
    rw [show ‖g‖ ^ 2 - ‖g'‖ ^ 2 = (‖g‖ + ‖g'‖) * (‖g‖ - ‖g'‖) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have key : (f x' + ‖w - (τ / 2) • g'‖ ^ 2 / 2) - (f x + ‖v‖ ^ 2 / 2) =
      (f x' - f x - τ / 2 * (inner ℝ g w + inner ℝ g' w)) +
        τ ^ 2 / 8 * (‖g'‖ ^ 2 - ‖g‖ ^ 2) := by
    rw [hsq1, hsq2, real_inner_comm w g', real_inner_comm w g]; ring
  rw [key]
  have hT : |f x' - f x - τ / 2 * (inner ℝ g w + inner ℝ g' w)| ≤ M / 4 * τ ^ 2 * ‖w‖ ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hS : |τ ^ 2 / 8 * (‖g'‖ ^ 2 - ‖g‖ ^ 2)| ≤
      τ ^ 2 / 8 * ((‖g‖ + ‖g'‖) * (M * (τ * ‖w‖))) := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hgg (by positivity)
  calc _ ≤ |f x' - f x - τ / 2 * (inner ℝ g w + inner ℝ g' w)| +
        |τ ^ 2 / 8 * (‖g'‖ ^ 2 - ‖g‖ ^ 2)| := abs_add_le _ _
    _ ≤ _ := by
        have := add_le_add hT hS
        linarith

/-- **Energy error of the leapfrog integrator.** For a fixed time `t` with `M t² ≤ 1/4` there is
`K₀` (depending on the initial point) such that `L` steps of size `τ` with `L τ ≤ t` change the
energy `f x + ‖v‖²/2` by at most `L τ² K₀`. -/
private lemma leapfrog_energy_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : E, m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    {t : ℝ} (hMt : M * t ^ 2 ≤ 1 / 4) (z₀ : E × E) :
    ∃ K₀ : ℝ, ∀ (τ : ℝ) (L : ℕ), 0 ≤ τ → L * τ ≤ t →
      |(f ((leapfrog f τ)^[L] z₀).1 + ‖((leapfrog f τ)^[L] z₀).2‖ ^ 2 / 2) -
        (f z₀.1 + ‖z₀.2‖ ^ 2 / 2)| ≤ L * τ ^ 2 * K₀ := by
  set A := 2 * ‖z₀.2‖ + 3 * t * ‖gradient f z₀.1‖ with hA
  set B := ‖gradient f z₀.1‖ + M * t * A with hB
  set V := ‖z₀.2‖ + t * B + t / 2 * B with hV
  refine ⟨M / 4 * V ^ 2 + t / 4 * M * B * V, fun τ L hτ hLt => ?_⟩
  set K₀ := M / 4 * V ^ 2 + t / 4 * M * B * V with hK₀
  have htraj := leapfrog_traj_bound hM hsmooth hτ hMt z₀ L hLt
  set Hf : E × E → ℝ := fun z => f z.1 + ‖z.2‖ ^ 2 / 2 with hHf
  set zs : ℕ → E × E := fun k => (leapfrog f τ)^[k] z₀ with hzs
  change |Hf (zs L) - Hf (zs 0)| ≤ L * τ ^ 2 * K₀
  rcases Nat.eq_zero_or_pos L with hL0 | hL0
  · subst hL0; simp
  have hτt : τ ≤ t := by
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
    exact le_trans (le_mul_of_one_le_left hτ h1) hLt
  have ht : 0 ≤ t := hτ.trans hτt
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have eB : B = ‖gradient f z₀.1‖ + M * (t * A) := by rw [hB]; ring
  have hstep : ∀ k < L, |Hf (zs (k + 1)) - Hf (zs k)| ≤ τ ^ 2 * K₀ := by
    intro k hk
    obtain ⟨hxk, hvk⟩ := htraj k hk.le
    obtain ⟨hxk1, -⟩ := htraj (k + 1) hk
    have hk1 : ((k + 1 : ℕ) : ℝ) * τ ≤ t :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ) hLt
    have hk0 : (k : ℝ) * τ ≤ t := by
      have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact le_trans (mul_le_mul_of_nonneg_right h1 hτ) hk1
    have hsucc : zs (k + 1) = leapfrog f τ (zs k) := Function.iterate_succ_apply' _ _ _
    have hsucc' : (leapfrog f τ)^[k + 1] z₀ = leapfrog f τ (zs k) :=
      Function.iterate_succ_apply' _ _ _
    rw [hsucc]
    rw [hsucc'] at hxk1
    have h := leapfrog_energy_step hm hM hdiff hconv hsmooth hτ (zs k)
    set z := zs k with hz
    have hgB : ‖gradient f z.1‖ ≤ B := by
      have h1 := hsmooth z.1 z₀.1
      have h2 := norm_le_insert' (gradient f z.1) (gradient f z₀.1)
      have h3 : M * ‖z.1 - z₀.1‖ ≤ M * (t * A) :=
        mul_le_mul_of_nonneg_left (hxk.trans (mul_le_mul_of_nonneg_right hk0 hA0)) hM
      linarith
    have hg1B : ‖gradient f (leapfrog f τ z).1‖ ≤ B := by
      have h1 := hsmooth (leapfrog f τ z).1 z₀.1
      have h2 := norm_le_insert' (gradient f (leapfrog f τ z).1) (gradient f z₀.1)
      have h3 : M * ‖(leapfrog f τ z).1 - z₀.1‖ ≤ M * (t * A) :=
        mul_le_mul_of_nonneg_left (hxk1.trans (mul_le_mul_of_nonneg_right hk1 hA0)) hM
      linarith
    have hwV : ‖z.2 - (τ / 2) • gradient f z.1‖ ≤ V := by
      have h1 := norm_sub_le z.2 ((τ / 2) • gradient f z.1)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      have h2 := norm_le_insert' z.2 z₀.2
      have h3 : (k : ℝ) * τ * B ≤ t * B := mul_le_mul_of_nonneg_right hk0 hB0
      have h4 : τ / 2 * ‖gradient f z.1‖ ≤ t / 2 * B :=
        mul_le_mul (by linarith) hgB (norm_nonneg _) (by linarith)
      have eV : V = ‖z₀.2‖ + t * B + t / 2 * B := hV
      linarith
    have hw0 : 0 ≤ ‖z.2 - (τ / 2) • gradient f z.1‖ := norm_nonneg _
    refine h.trans ?_
    have p1 : M / 4 * τ ^ 2 * ‖z.2 - (τ / 2) • gradient f z.1‖ ^ 2 ≤ M / 4 * τ ^ 2 * V ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hwV 2) (by positivity)
    have p2 : τ ^ 2 / 8 * (‖gradient f z.1‖ + ‖gradient f (leapfrog f τ z).1‖) *
        (M * (τ * ‖z.2 - (τ / 2) • gradient f z.1‖)) ≤
        τ ^ 2 / 8 * (2 * B) * (M * (t * V)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul hτt hwV hw0 ht) hM) (by positivity)
        (by positivity)
    have e : τ ^ 2 * K₀ = M / 4 * τ ^ 2 * V ^ 2 + τ ^ 2 / 8 * (2 * B) * (M * (t * V)) := by
      rw [hK₀]; ring
    linarith
  have htel : Hf (zs L) - Hf (zs 0) = ∑ k ∈ Finset.range L, (Hf (zs (k + 1)) - Hf (zs k)) :=
    (Finset.sum_range_sub (fun k => Hf (zs k)) L).symm
  rw [htel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.1 hk)).trans ?_
  simp [mul_assoc]

/-- The energy error of `L` leapfrog steps over a fixed time `t` tends to zero as `L → ∞`. -/
private lemma tendsto_leapfrog_energy_error {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : E, m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    {t : ℝ} (ht : 0 ≤ t) (hMt : M * t ^ 2 ≤ 1 / 4) (z₀ : E × E) :
    Tendsto (fun L : ℕ => |(f ((leapfrog f (t / L))^[L] z₀).1 +
        ‖((leapfrog f (t / L))^[L] z₀).2‖ ^ 2 / 2) - (f z₀.1 + ‖z₀.2‖ ^ 2 / 2)|)
      atTop (𝓝 0) := by
  obtain ⟨K₀, hK₀⟩ := leapfrog_energy_error hm hM hdiff hconv hsmooth hMt z₀
  have hlim : Tendsto (fun L : ℕ => t ^ 2 * K₀ * (1 / (L : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat).const_mul (t ^ 2 * K₀)
  refine squeeze_zero' (Eventually.of_forall fun L => abs_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hτ : 0 ≤ t / L := div_nonneg ht hL'.le
  have hLt : (L : ℝ) * (t / L) ≤ t := by rw [mul_div_cancel₀ _ hL'.ne']
  refine (hK₀ (t / L) L hτ hLt).trans (le_of_eq ?_)
  field_simp

private lemma integrable_exp_neg_mul_sq_norm (p : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : EuclideanSpace ℝ (Fin p) => Real.exp (-b * ‖v‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace (ι := Fin p)
      (b := (b : ℂ)) (by simpa using hb) 0 0).norm
  refine h.congr (ae_of_all _ fun v => ?_)
  have e : (-(b : ℂ) * (‖v‖ : ℂ) ^ 2 +
      0 * ((inner ℝ (0 : EuclideanSpace ℝ (Fin p)) v : ℝ) : ℂ)) = ((-b * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  simp only [e, Complex.norm_exp_ofReal]

private lemma enorm_sq_eq_ofReal {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- A density proportional to `e^{-f}` with `f` strongly convex has a finite second moment. -/
private lemma lintegral_enorm_sq_lt_top_of_density {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : ℝ}
    (hm : 0 < m) (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    {μ₀ : Measure (EuclideanSpace ℝ (Fin p))}
    (hμ₀ : μ₀ = volume.withDensity
      (fun θ => ENNReal.ofReal (Real.exp (-f θ) / ∫ u, Real.exp (-f u)))) :
    ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ₀ < ∞ := by
  set Z := ∫ u, Real.exp (-f u) with hZ
  have hZ0 : 0 ≤ Z := integral_nonneg fun u => (Real.exp_pos _).le
  set g0 := gradient f 0 with hg0
  set K := -f 0 + ‖g0‖ ^ 2 / m with hK
  have hfm : Measurable f := hdiff.continuous.measurable
  have hdm : Measurable fun θ => ENNReal.ofReal (Real.exp (-f θ) / Z) := by fun_prop
  rw [hμ₀, lintegral_withDensity_eq_lintegral_mul _ hdm (by fun_prop)]
  have hbound : ∀ x : EuclideanSpace ℝ (Fin p), Real.exp (-f x) / Z * ‖x‖ ^ 2 ≤
      Z⁻¹ * Real.exp K * (8 / m) * Real.exp (-(m / 8) * ‖x‖ ^ 2) := by
    intro x
    have h1 := hconv x 0
    simp only [sub_zero] at h1
    have h2 : -inner ℝ g0 x ≤ ‖g0‖ * ‖x‖ := by
      have := abs_real_inner_le_norm g0 x
      linarith [neg_abs_le (inner ℝ g0 x)]
    have h3 : ‖g0‖ * ‖x‖ ≤ ‖g0‖ ^ 2 / m + m / 4 * ‖x‖ ^ 2 := by
      rw [div_add' _ _ _ hm.ne', le_div_iff₀ hm]
      nlinarith [sq_nonneg (‖g0‖ - m / 2 * ‖x‖)]
    have h4 : -f x ≤ K - m / 4 * ‖x‖ ^ 2 := by rw [hK]; linarith
    have h5 : ‖x‖ ^ 2 ≤ 8 / m * Real.exp (m / 8 * ‖x‖ ^ 2) := by
      have := Real.add_one_le_exp (m / 8 * ‖x‖ ^ 2)
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      nlinarith [sq_nonneg ‖x‖]
    have hZinv : 0 ≤ Z⁻¹ := inv_nonneg.2 hZ0
    calc Real.exp (-f x) / Z * ‖x‖ ^ 2 = Z⁻¹ * Real.exp (-f x) * ‖x‖ ^ 2 := by ring
      _ ≤ Z⁻¹ * Real.exp (K - m / 4 * ‖x‖ ^ 2) * (8 / m * Real.exp (m / 8 * ‖x‖ ^ 2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) hZinv) h5
            (sq_nonneg _) (by positivity)
      _ = Z⁻¹ * Real.exp K * (8 / m) * Real.exp (-(m / 8) * ‖x‖ ^ 2) := by
          rw [show Z⁻¹ * Real.exp (K - m / 4 * ‖x‖ ^ 2) * (8 / m * Real.exp (m / 8 * ‖x‖ ^ 2)) =
            Z⁻¹ * (8 / m) * (Real.exp (K - m / 4 * ‖x‖ ^ 2) * Real.exp (m / 8 * ‖x‖ ^ 2)) by ring,
            ← Real.exp_add]
          rw [show K - m / 4 * ‖x‖ ^ 2 + m / 8 * ‖x‖ ^ 2 = K + -(m / 8) * ‖x‖ ^ 2 by ring,
            Real.exp_add]
          ring
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (-f x) / Z) * ‖x‖ₑ ^ 2
      ≤ ∫⁻ x, ENNReal.ofReal (Z⁻¹ * Real.exp K * (8 / m) * Real.exp (-(m / 8) * ‖x‖ ^ 2)) := by
        refine lintegral_mono fun x => ?_
        rw [enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ0)]
        exact ENNReal.ofReal_le_ofReal (hbound x)
    _ < ∞ := ((integrable_exp_neg_mul_sq_norm p (by positivity)).const_mul _).lintegral_lt_top

/-- The gradient of an `M`-smooth function has a finite second moment under a probability
measure with finite second moment. -/
private lemma lintegral_enorm_gradient_sq_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {M : ℝ}
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (h2 : ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ₀ < ∞) :
    ∫⁻ x, ‖gradient f x‖ₑ ^ 2 ∂μ₀ < ∞ := by
  have hb : ∀ x, ‖gradient f x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * ‖gradient f 0‖ ^ 2) + ENNReal.ofReal (2 * M ^ 2) * ‖x‖ₑ ^ 2 := by
    intro x
    rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hsmooth x 0
    rw [sub_zero] at h1
    have h3 := norm_le_insert' (gradient f x) (gradient f 0)
    have h4 : ‖gradient f x‖ ≤ ‖gradient f 0‖ + M * ‖x‖ := by linarith
    have h5 : 0 ≤ ‖gradient f x‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖gradient f 0‖ - M * ‖x‖)]
  calc ∫⁻ x, ‖gradient f x‖ₑ ^ 2 ∂μ₀
      ≤ ∫⁻ x, (ENNReal.ofReal (2 * ‖gradient f 0‖ ^ 2) +
          ENNReal.ofReal (2 * M ^ 2) * ‖x‖ₑ ^ 2) ∂μ₀ := lintegral_mono hb
    _ = ENNReal.ofReal (2 * ‖gradient f 0‖ ^ 2) + ENNReal.ofReal (2 * M ^ 2) *
          ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ₀ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (by fun_prop)]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2⟩

/-- `∫ ‖ξ‖² d𝒩(0, I) = p`, as a lower Lebesgue integral. -/
private lemma lintegral_enorm_sq_stdGaussian (p : ℕ) :
    ∫⁻ v, ‖v‖ₑ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) = p := by
  have hint : Integrable (fun v : EuclideanSpace ℝ (Fin p) => ‖v‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin p)))).integrable_norm_pow
      two_ne_zero
  simp_rw [enorm_sq_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _),
    integral_norm_sq_stdGaussian]
  simp

/-- **The Metropolis–Hastings coupling.** Let `μ̃` have density `c e^{-H}` with respect to `vol`
and let `F` be a `vol`-preserving involution. Accept the proposal `F z` with probability
`min 1 (e^{H z - H (F z)})`, otherwise stay at `z`; the position of the result has the law
`μ̃.map Prod.fst`. Coupling it with `Y z` gives a transport plan from `μ̃.map Y` to
`μ̃.map Prod.fst` whose cost is bounded by the displacement under acceptance plus the
rejection-weighted displacement. -/
private lemma transportCost_le_mh {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E]
    [SecondCountableTopology E] {vol : Measure (E × E)} {F : E × E → E × E}
    (hF : MeasurePreserving F vol vol) (hFF : ∀ z, F (F z) = z)
    {H : E × E → ℝ} (hH : Measurable H) (c : ℝ)
    (μ : Measure (E × E)) [IsProbabilityMeasure μ]
    (hμ : μ = vol.withDensity (fun z => ENNReal.ofReal (c * Real.exp (-H z))))
    {Y : E × E → E} (hY : Measurable Y) :
    transportCost 2 (⟨μ.map Y, inferInstance⟩ : ProbabilityMeasure E)
        ⟨μ.map Prod.fst, inferInstance⟩ ≤
      ∫⁻ z, edist (Y z) (F z).1 ^ (2 : ℝ) ∂μ +
        ∫⁻ z, ENNReal.ofReal (1 - min 1 (Real.exp (H z - H (F z)))) *
          edist (Y z) z.1 ^ (2 : ℝ) ∂μ := by
  have hFm := hF.measurable
  set a : E × E → ℝ≥0∞ := fun z => ENNReal.ofReal (min 1 (Real.exp (H z - H (F z)))) with ha
  set b : E × E → ℝ≥0∞ := fun z => ENNReal.ofReal (1 - min 1 (Real.exp (H z - H (F z))))
    with hb
  have hdiff : Measurable fun z => H z - H (F z) := hH.sub (hH.comp hFm)
  have hαm : Measurable fun z => min 1 (Real.exp (H z - H (F z))) :=
    measurable_const.min (Real.measurable_exp.comp hdiff)
  have ham : Measurable a := ENNReal.measurable_ofReal.comp hαm
  have hbm : Measurable b := ENNReal.measurable_ofReal.comp (measurable_const.sub hαm)
  have hab : ∀ z, a z + b z = 1 := by
    intro z
    simp only [ha, hb]
    rw [← ENNReal.ofReal_add (le_min zero_le_one (Real.exp_pos _).le)
      (sub_nonneg.2 (min_le_left _ _)), add_sub_cancel, ENNReal.ofReal_one]
  have ha1 : ∀ z, a z ≤ 1 := fun z => by
    simp only [ha]; exact ENNReal.ofReal_le_one.2 (min_le_left _ _)
  have hρ : Measurable fun z => ENNReal.ofReal (c * Real.exp (-H z)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp hH.neg))
  have hMH : ∀ g : E × E → ℝ≥0∞, Measurable g →
      ∫⁻ z, (a z * g (F z) + b z * g z) ∂μ = ∫⁻ z, g z ∂μ := by
    intro g hg
    have h := lintegral_mh_eq hF hFF hH c hg
    have hG1 : Measurable fun z => a z * g (F z) + b z * g z :=
      (ham.mul (hg.comp hFm)).add (hbm.mul hg)
    rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hρ hG1,
      lintegral_withDensity_eq_lintegral_mul _ hρ hg]
    simpa only [Pi.mul_apply] using h
  have hT1 : Measurable fun z : E × E => (Y z, (F z).1) := hY.prodMk (measurable_fst.comp hFm)
  have hT2 : Measurable fun z : E × E => (Y z, z.1) := hY.prodMk measurable_fst
  set C : Measure (E × E) := (μ.withDensity a).map (fun z => (Y z, (F z).1)) +
    (μ.withDensity b).map (fun z => (Y z, z.1)) with hC
  have hfst : C.map Prod.fst = μ.map Y := by
    rw [hC, Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hT1,
      Measure.map_map measurable_fst hT2]
    change (μ.withDensity a).map Y + (μ.withDensity b).map Y = μ.map Y
    rw [← Measure.map_add _ _ hY, ← withDensity_add_left ham]
    have : a + b = 1 := funext hab
    rw [this, withDensity_one]
  have hsnd : C.map Prod.snd = μ.map Prod.fst := by
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    have hφ2 : Measurable fun w : E × E => φ w.2 := hφ.comp measurable_snd
    have hφ1 : Measurable fun w : E × E => φ w.1 := hφ.comp measurable_fst
    have hφF : Measurable fun z : E × E => φ (F z).1 := hφ.comp (measurable_fst.comp hFm)
    rw [lintegral_map hφ measurable_snd, lintegral_map hφ measurable_fst, hC,
      lintegral_add_measure, lintegral_map hφ2 hT1, lintegral_map hφ2 hT2]
    dsimp only
    rw [lintegral_withDensity_eq_lintegral_mul _ ham hφF,
      lintegral_withDensity_eq_lintegral_mul _ hbm hφ1]
    simp only [Pi.mul_apply]
    have hm1 : Measurable fun z => a z * φ (F z).1 := ham.mul hφF
    rw [← lintegral_add_left hm1]
    exact hMH (fun z => φ z.1) hφ1
  have hCprob : IsProbabilityMeasure C := by
    constructor
    have h : (C.map Prod.fst) Set.univ = (μ.map Y) Set.univ := by rw [hfst]
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
    rw [h]
    exact measure_univ
  let Γ : ProbabilityMeasure (E × E) := ⟨C, hCprob⟩
  have hcoup : IsCoupling (⟨μ.map Y, inferInstance⟩ : ProbabilityMeasure E)
      ⟨μ.map Prod.fst, inferInstance⟩ Γ := ⟨hfst.symm, hsnd.symm⟩
  have hc : Measurable fun w : E × E => edist w.1 w.2 ^ (2 : ℝ) :=
    measurable_edist.pow_const _
  refine (transportCost_le_of_isCoupling hcoup).trans ?_
  change ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂C ≤ _
  have hc1 : Measurable fun z : E × E => edist (Y z) (F z).1 ^ (2 : ℝ) := hc.comp hT1
  have hc2 : Measurable fun z : E × E => edist (Y z) z.1 ^ (2 : ℝ) := hc.comp hT2
  rw [hC, lintegral_add_measure, lintegral_map hc hT1, lintegral_map hc hT2]
  dsimp only
  rw [lintegral_withDensity_eq_lintegral_mul _ ham hc1,
    lintegral_withDensity_eq_lintegral_mul _ hbm hc2]
  simp only [Pi.mul_apply]
  refine add_le_add (lintegral_mono fun z => ?_) le_rfl
  calc a z * edist (Y z) (F z).1 ^ (2 : ℝ) ≤ 1 * edist (Y z) (F z).1 ^ (2 : ℝ) := by
        gcongr; exact ha1 z
    _ = _ := one_mul _

/-- The product of the target with the standard Gaussian has density proportional to
`e^{-(f x + ‖v‖² / 2)}`. -/
private lemma prod_stdGaussian_eq_withDensity {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hdiff : Differentiable ℝ f) (μ₀ : Measure (EuclideanSpace ℝ (Fin p)))
    (hμ₀ : μ₀ = volume.withDensity
      (fun θ => ENNReal.ofReal (Real.exp (-f θ) / ∫ u, Real.exp (-f u)))) :
    μ₀.prod (stdGaussian (EuclideanSpace ℝ (Fin p))) =
      ((volume : Measure (EuclideanSpace ℝ (Fin p))).prod volume).withDensity
        (fun z => ENNReal.ofReal (((∫ u, Real.exp (-f u))⁻¹ * ((√(2 * Real.pi)) ^ p)⁻¹) *
          Real.exp (-(f z.1 + ‖z.2‖ ^ 2 / 2)))) := by
  have hfm : Measurable f := hdiff.continuous.measurable
  rw [hμ₀, MetaMathlibExt.stdGaussian_eq_withDensity, prod_withDensity (by fun_prop)
    MetaMathlibExt.measurable_stdGaussianPDFReal.ennreal_ofReal]
  congr 1
  funext z
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le
    (integral_nonneg fun u => (Real.exp_pos _).le)), MetaMathlibExt.stdGaussianPDFReal,
    Fintype.card_fin]
  congr 1
  rw [show -(f z.1 + ‖z.2‖ ^ 2 / 2) = -f z.1 + -‖z.2‖ ^ 2 / 2 by ring, Real.exp_add]
  ring

private lemma ofReal_one_sub_min_one_exp_le_one (u : ℝ) :
    ENNReal.ofReal (1 - min 1 (Real.exp u)) ≤ 1 := by
  refine ENNReal.ofReal_le_one.2 ?_
  have h := le_min zero_le_one (Real.exp_pos u).le
  linarith

private lemma one_sub_min_one_exp_le (u : ℝ) : 1 - min 1 (Real.exp u) ≤ |u| := by
  have h1 := Real.add_one_le_exp u
  have h2 := neg_abs_le u
  have h3 : 1 - |u| ≤ min 1 (Real.exp u) := le_min (by linarith [abs_nonneg u]) (by linarith)
  linarith

/-- **A-priori bound for one Langevin step at the target**, via Metropolis-adjusted Hamiltonian
Monte Carlo: `W₂(P_δ π, π)² ≤ ∫ ((3/2) M t³ (2 ‖v‖ + 3 t ‖∇f(x)‖))² dπ(x) d𝒩(0, I)(v)` with
`t = √(2δ)`, for `8 M δ ≤ 1`. -/
private lemma transportCost_lmcStep_target_le {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    (hsmooth : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (π : ProbabilityMeasure (EuclideanSpace ℝ (Fin p)))
    (hπ : (π : Measure (EuclideanSpace ℝ (Fin p))) = volume.withDensity
      (fun θ => ENNReal.ofReal (Real.exp (-f θ) / ∫ u, Real.exp (-f u))))
    {δ : ℝ} (hδ : 0 < δ) (hδM : 8 * M * δ ≤ 1) :
    transportCost 2 (⟨lmcStep f δ π, inferInstance⟩ : ProbabilityMeasure _) π ≤
      ∫⁻ z, ENNReal.ofReal ((3 / 2 * M * Real.sqrt (2 * δ) ^ 3 *
        (2 * ‖z.2‖ + 3 * Real.sqrt (2 * δ) * ‖gradient f z.1‖)) ^ 2)
        ∂((π : Measure (EuclideanSpace ℝ (Fin p))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin p)))) := by
  set μ₀ : Measure (EuclideanSpace ℝ (Fin p)) := (π : Measure (EuclideanSpace ℝ (Fin p))) with hμ₀
  set μt : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) :=
    μ₀.prod (stdGaussian (EuclideanSpace ℝ (Fin p))) with hμt
  set t := Real.sqrt (2 * δ) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 2 * δ := Real.sq_sqrt (by positivity)
  have hMt : M * t ^ 2 ≤ 1 / 4 := by rw [ht2]; linarith
  set Hf : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → ℝ :=
    fun z => f z.1 + ‖z.2‖ ^ 2 / 2 with hHf
  have hfm : Measurable f := hdiff.continuous.measurable
  have hHm : Measurable Hf := by fun_prop
  set Y : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun q => q.1 - δ • gradient f q.1 + Real.sqrt (2 * δ) • q.2 with hYdef
  have hYm : Measurable Y := measurable_lmcUpdate f δ
  have hmapfst : μt.map Prod.fst = μ₀ := by rw [hμt, Measure.map_fst_prod]; simp
  set c := (∫ u, Real.exp (-f u))⁻¹ * ((√(2 * Real.pi)) ^ p)⁻¹ with hc
  have hdens : μt = ((volume : Measure (EuclideanSpace ℝ (Fin p))).prod volume).withDensity
      (fun z => ENNReal.ofReal (c * Real.exp (-Hf z))) :=
    prod_stdGaussian_eq_withDensity hdiff μ₀ hπ
  have hTC : transportCost 2
      (⟨lmcStep f δ μ₀, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) π =
      transportCost 2 (⟨μt.map Y, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p)))
        ⟨μt.map Prod.fst, inferInstance⟩ := by
    congr 1
    exact Subtype.ext hmapfst.symm
  rw [hTC]
  set X := ∫⁻ z, ENNReal.ofReal ((3 / 2 * M * t ^ 3 *
        (2 * ‖z.2‖ + 3 * t * ‖gradient f z.1‖)) ^ 2) ∂μt with hX
  set I₂ : ℕ → ℝ≥0∞ := fun L => ∫⁻ z, ENNReal.ofReal
      (1 - min 1 (Real.exp (Hf z - Hf (hmcProposal f (t / L) L z)))) *
        edist (Y z) z.1 ^ (2 : ℝ) ∂μt with hI₂
  have hYz : ∀ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
      Y z = z.1 + t • z.2 - (t ^ 2 / 2) • gradient f z.1 := by
    intro z
    rw [ht2]
    simp only [hYdef, ← ht]
    module
  have hbound : ∀ L : ℕ, 1 ≤ L →
      transportCost 2 (⟨μt.map Y, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p)))
        ⟨μt.map Prod.fst, inferInstance⟩ ≤ X + I₂ L := by
    intro L hL
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have hτ : 0 ≤ t / L := div_nonneg ht0 hL'.le
    have hLt : (L : ℝ) * (t / L) = t := by rw [mul_div_cancel₀ _ hL'.ne']
    refine (transportCost_le_mh (measurePreserving_hmcProposal volume f (t / L) L)
      (hmcProposal_hmcProposal f (t / L) L) hHm c μt hdens hYm).trans ?_
    refine add_le_add (lintegral_mono fun z => ?_) le_rfl
    have hpos := leapfrog_pos_error hM.le hsmooth hτ hMt z L hLt
    have e1 : (hmcProposal f (t / L) L z).1 = ((leapfrog f (t / L))^[L] z).1 := rfl
    rw [e1, edist_dist, dist_eq_norm, norm_sub_rev, hYz]
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) hpos 2
  have hF : ∀ L : ℕ, Measurable fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) =>
      ENNReal.ofReal
      (1 - min 1 (Real.exp (Hf z - Hf (hmcProposal f (t / L) L z)))) *
        edist (Y z) z.1 ^ (2 : ℝ) := by
    intro L
    have hPm := (measurePreserving_hmcProposal (volume : Measure (EuclideanSpace ℝ (Fin p))) f
      (t / L) L).measurable
    have h1 : Measurable fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) =>
        Hf z - Hf (hmcProposal f (t / L) L z) :=
      hHm.sub (hHm.comp hPm)
    have h2 : Measurable fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) =>
        edist (Y z) z.1 ^ (2 : ℝ) :=
      (hYm.edist measurable_fst).pow_const _
    exact (ENNReal.measurable_ofReal.comp
      (measurable_const.sub (measurable_const.min (Real.measurable_exp.comp h1)))).mul h2
  have hfin : ∫⁻ z, edist (Y z) z.1 ^ (2 : ℝ) ∂μt ≠ ∞ := by
    have hpt : ∀ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
        edist (Y z) z.1 ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * δ ^ 2) * ‖gradient f z.1‖ₑ ^ 2 +
          ENNReal.ofReal (4 * δ) * ‖z.2‖ₑ ^ 2 := by
      intro z
      rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), edist_dist, dist_eq_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two]
      have e : Y z - z.1 = -(δ • gradient f z.1) + Real.sqrt (2 * δ) • z.2 := by
        simp only [hYdef]; abel
      rw [e]
      have h1 := norm_add_le (-(δ • gradient f z.1)) (Real.sqrt (2 * δ) • z.2)
      rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hδ, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
      have h2 : (δ * ‖gradient f z.1‖ + Real.sqrt (2 * δ) * ‖z.2‖) ^ 2 ≤
          2 * (δ * ‖gradient f z.1‖) ^ 2 + 2 * (Real.sqrt (2 * δ) * ‖z.2‖) ^ 2 := by
        nlinarith [sq_nonneg (δ * ‖gradient f z.1‖ - Real.sqrt (2 * δ) * ‖z.2‖)]
      have h3 : (Real.sqrt (2 * δ) * ‖z.2‖) ^ 2 = 2 * δ * ‖z.2‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc ‖-(δ • gradient f z.1) + Real.sqrt (2 * δ) • z.2‖ ^ 2
          ≤ (δ * ‖gradient f z.1‖ + Real.sqrt (2 * δ) * ‖z.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ _ := by rw [h3] at h2; nlinarith
    have hπ2 := lintegral_enorm_sq_lt_top_of_density hm hdiff hconv hπ
    have hg2 := lintegral_enorm_gradient_sq_lt_top hsmooth μ₀ hπ2
    refine (lt_of_le_of_lt (lintegral_mono hpt) ?_).ne
    have hmg : Measurable fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) =>
        ‖gradient f z.1‖ₑ ^ 2 := ((measurable_gradient f).comp measurable_fst).eNorm.pow_const 2
    have hmv : Measurable fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) =>
        ‖z.2‖ₑ ^ 2 := measurable_snd.eNorm.pow_const 2
    have hmg' : Measurable fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) =>
        ENNReal.ofReal (2 * δ ^ 2) * ‖gradient f z.1‖ₑ ^ 2 := measurable_const.mul hmg
    rw [lintegral_add_left hmg', lintegral_const_mul _ hmg, lintegral_const_mul _ hmv]
    have e1 : ∫⁻ z, ‖gradient f z.1‖ₑ ^ 2 ∂μt = ∫⁻ x, ‖gradient f x‖ₑ ^ 2 ∂μ₀ :=
      (measurePreserving_fst (μ := μ₀) (ν := stdGaussian (EuclideanSpace ℝ (Fin p)))).lintegral_comp
        ((measurable_gradient f).eNorm.pow_const 2)
    have e2 : ∫⁻ z, ‖z.2‖ₑ ^ 2 ∂μt = ∫⁻ v, ‖v‖ₑ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) :=
      (measurePreserving_snd (μ := μ₀) (ν := stdGaussian (EuclideanSpace ℝ (Fin p)))).lintegral_comp
        (measurable_id.eNorm.pow_const 2)
    rw [e1, e2, lintegral_enorm_sq_stdGaussian]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top p)⟩
  have hlim : Tendsto I₂ atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := μt)
      (fun z => edist (Y z) z.1 ^ (2 : ℝ)) hF
      (fun L => ae_of_all _ fun z => by
        simp only
        calc ENNReal.ofReal (1 - min 1 (Real.exp (Hf z - Hf (hmcProposal f (t / L) L z)))) *
              edist (Y z) z.1 ^ (2 : ℝ) ≤ 1 * edist (Y z) z.1 ^ (2 : ℝ) := by
              gcongr
              exact ofReal_one_sub_min_one_exp_le_one _
          _ = _ := one_mul _)
      hfin (f := fun _ => 0) (ae_of_all _ fun z => ?_)
    · rw [hI₂]; simpa using h
    have hE := tendsto_leapfrog_energy_error hm.le hM.le hdiff hconv hsmooth ht0 hMt z
    have hr : Tendsto (fun L : ℕ =>
        1 - min 1 (Real.exp (Hf z - Hf (hmcProposal f (t / L) L z)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun L => sub_nonneg.2 (min_le_left _ _)) (fun L => ?_) hE
      refine (one_sub_min_one_exp_le _).trans (le_of_eq ?_)
      rw [abs_sub_comm]
      simp only [hHf, hmcProposal, momFlip, norm_neg]
    have hr' := ENNReal.Tendsto.mul_const (b := edist (Y z) z.1 ^ (2 : ℝ))
      (ENNReal.tendsto_ofReal hr)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (edist_ne_top _ _)))
    simpa using hr'
  have hlim' : Tendsto (fun L => X + I₂ L) atTop (𝓝 (X + 0)) := tendsto_const_nhds.add hlim
  rw [add_zero] at hlim'
  exact ge_of_tendsto hlim' ((eventually_ge_atTop 1).mono fun L hL => hbound L hL)

/-- **A-priori bias bound.** There is `K` with `W₂(P_δ π, π) ≤ K δ^{3/2}` for `0 < δ ≤ 1/(8M)`. -/
private lemma exists_wasserstein_lmcStep_target_le {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    (hsmooth : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (π : ProbabilityMeasure (EuclideanSpace ℝ (Fin p)))
    (hπ : (π : Measure (EuclideanSpace ℝ (Fin p))) = volume.withDensity
      (fun θ => ENNReal.ofReal (Real.exp (-f θ) / ∫ u, Real.exp (-f u)))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → 8 * M * δ ≤ 1 →
      wasserstein 2 (⟨lmcStep f δ π, inferInstance⟩ : ProbabilityMeasure _) π ≤
        ENNReal.ofReal (K * δ * Real.sqrt δ) := by
  set μ₀ : Measure (EuclideanSpace ℝ (Fin p)) := (π : Measure (EuclideanSpace ℝ (Fin p)))
    with hμ₀
  have hπ2 := lintegral_enorm_sq_lt_top_of_density hm hdiff hconv hπ
  have hg2 := lintegral_enorm_gradient_sq_lt_top hsmooth μ₀ hπ2
  set G := ∫⁻ x, ‖gradient f x‖ₑ ^ 2 ∂μ₀ with hG
  set D := 144 * M ^ 2 * p + 81 * M * G.toReal with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨Real.sqrt D, Real.sqrt_nonneg _, fun δ hδ hδM => ?_⟩
  have hTC := transportCost_lmcStep_target_le hm hM hdiff hconv hsmooth π hπ hδ hδM
  set t := Real.sqrt (2 * δ) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 2 * δ := Real.sq_sqrt (by positivity)
  have hpt : ∀ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
      ENNReal.ofReal ((3 / 2 * M * t ^ 3 * (2 * ‖z.2‖ + 3 * t * ‖gradient f z.1‖)) ^ 2) ≤
        ENNReal.ofReal (18 * M ^ 2 * t ^ 6) * ‖z.2‖ₑ ^ 2 +
          ENNReal.ofReal (81 / 2 * M ^ 2 * t ^ 8) * ‖gradient f z.1‖ₑ ^ 2 := by
    intro z
    rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := sq_nonneg (2 * ‖z.2‖ - 3 * t * ‖gradient f z.1‖)
    have hM2 : 0 ≤ M ^ 2 * t ^ 6 := by positivity
    have : (2 * ‖z.2‖ + 3 * t * ‖gradient f z.1‖) ^ 2 ≤
        8 * ‖z.2‖ ^ 2 + 18 * t ^ 2 * ‖gradient f z.1‖ ^ 2 := by nlinarith
    calc (3 / 2 * M * t ^ 3 * (2 * ‖z.2‖ + 3 * t * ‖gradient f z.1‖)) ^ 2
        = 9 / 4 * (M ^ 2 * t ^ 6) * (2 * ‖z.2‖ + 3 * t * ‖gradient f z.1‖) ^ 2 := by ring
      _ ≤ 9 / 4 * (M ^ 2 * t ^ 6) * (8 * ‖z.2‖ ^ 2 + 18 * t ^ 2 * ‖gradient f z.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hmv : Measurable fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) =>
      ‖z.2‖ₑ ^ 2 := measurable_snd.eNorm.pow_const 2
  have hmg : Measurable fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) =>
      ‖gradient f z.1‖ₑ ^ 2 := ((measurable_gradient f).comp measurable_fst).eNorm.pow_const 2
  have hint : ∫⁻ z, ENNReal.ofReal ((3 / 2 * M * t ^ 3 *
        (2 * ‖z.2‖ + 3 * t * ‖gradient f z.1‖)) ^ 2)
        ∂(μ₀.prod (stdGaussian (EuclideanSpace ℝ (Fin p)))) ≤
      ENNReal.ofReal (18 * M ^ 2 * t ^ 6) * p +
        ENNReal.ofReal (81 / 2 * M ^ 2 * t ^ 8) * G := by
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    have hmv' : Measurable fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) =>
        ENNReal.ofReal (18 * M ^ 2 * t ^ 6) * ‖z.2‖ₑ ^ 2 := measurable_const.mul hmv
    rw [lintegral_add_left hmv', lintegral_const_mul _ hmv,
      lintegral_const_mul _ hmg]
    have e1 : ∫⁻ z, ‖gradient f z.1‖ₑ ^ 2 ∂(μ₀.prod (stdGaussian (EuclideanSpace ℝ (Fin p)))) =
        G := (measurePreserving_fst (μ := μ₀)
          (ν := stdGaussian (EuclideanSpace ℝ (Fin p)))).lintegral_comp
          ((measurable_gradient f).eNorm.pow_const 2)
    have e2 : ∫⁻ z, ‖z.2‖ₑ ^ 2 ∂(μ₀.prod (stdGaussian (EuclideanSpace ℝ (Fin p)))) =
        ∫⁻ v, ‖v‖ₑ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) :=
      (measurePreserving_snd (μ := μ₀)
        (ν := stdGaussian (EuclideanSpace ℝ (Fin p)))).lintegral_comp
        (measurable_id.eNorm.pow_const 2)
    rw [e1, e2, lintegral_enorm_sq_stdGaussian]
  have hfinal : ENNReal.ofReal (18 * M ^ 2 * t ^ 6) * p +
      ENNReal.ofReal (81 / 2 * M ^ 2 * t ^ 8) * G ≤ ENNReal.ofReal (D * δ ^ 3) := by
    have hGr : G = ENNReal.ofReal G.toReal := (ENNReal.ofReal_toReal hg2.ne).symm
    rw [hGr, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 : t ^ 6 = 8 * δ ^ 3 := by
      rw [show t ^ 6 = (t ^ 2) ^ 3 by ring, ht2]; ring
    have h8 : t ^ 8 = 16 * δ ^ 4 := by
      rw [show t ^ 8 = (t ^ 2) ^ 4 by ring, ht2]; ring
    rw [h6, h8, hD]
    have hG0 : 0 ≤ G.toReal := ENNReal.toReal_nonneg
    have : 648 * M ^ 2 * δ ^ 4 * G.toReal ≤ 81 * M * G.toReal * δ ^ 3 := by
      have h1 : 0 ≤ 81 * M * G.toReal * δ ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hδM h1]
    nlinarith
  have hTC' := (hTC.trans hint).trans hfinal
  calc wasserstein 2 (⟨lmcStep f δ π, inferInstance⟩ : ProbabilityMeasure _) π
      = transportCost 2 (⟨lmcStep f δ π, inferInstance⟩ : ProbabilityMeasure _) π ^
          (1 / (2 : ℝ)) := rfl
    _ ≤ ENNReal.ofReal (D * δ ^ 3) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hTC' (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt D * δ * Real.sqrt δ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_mul hD0, show δ ^ 3 = δ ^ 2 * δ by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hδ.le, mul_assoc]

/-- The iterates `μ, P_δ μ, P_δ² μ, …` of the Langevin Monte Carlo step. -/
private noncomputable def lmcIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (δ : ℝ) (μ : ProbabilityMeasure E) : ℕ → ProbabilityMeasure E
  | 0 => μ
  | k + 1 => ⟨lmcStep f δ (lmcIter f δ μ k), inferInstance⟩

/-- One step of the fine chain on (initial point, current point, accumulated noise). -/
private noncomputable def fineStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (δ : ℝ) (q : (E × E × E) × E) : E × E × E :=
  (q.1.1, q.1.2.1 - δ • gradient f q.1.2.1 + Real.sqrt (2 * δ) • q.2,
    q.1.2.2 + Real.sqrt δ • q.2)

/-- The synchronous coupling of the fine chain with its initial point and its Gaussian noise. -/
private noncomputable def fineCoupling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (δ : ℝ) (μ : ProbabilityMeasure E) : ℕ → ProbabilityMeasure (E × E × E)
  | 0 => ⟨(μ : Measure E).map (fun x => (x, x, 0)), inferInstance⟩
  | k + 1 => ⟨((fineCoupling f δ μ k : Measure (E × E × E)).prod (stdGaussian E)).map
      (fineStep f δ), inferInstance⟩

private lemma measurable_fineStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) (δ : ℝ) :
    Measurable (fineStep f δ) := by
  have hg := measurable_gradient f
  unfold fineStep
  fun_prop

/-- The current point of the fine chain has the law of the iterates. -/
private lemma map_fineCoupling_current {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) (δ : ℝ)
    (μ : ProbabilityMeasure E) (k : ℕ) :
    (fineCoupling f δ μ k : Measure (E × E × E)).map (fun s => s.2.1) =
      (lmcIter f δ μ k : Measure E) := by
  induction k with
  | zero =>
    change ((μ : Measure E).map (fun x => (x, x, (0 : E)))).map (fun s => s.2.1) = μ
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  | succ k ih =>
    change (((fineCoupling f δ μ k : Measure (E × E × E)).prod (stdGaussian E)).map
      (fineStep f δ)).map (fun s => s.2.1) = lmcStep f δ (lmcIter f δ μ k)
    have hφm := measurable_lmcUpdate f δ
    rw [Measure.map_map (by fun_prop) (measurable_fineStep f δ)]
    have e : (fun s : E × E × E => s.2.1) ∘ fineStep f δ =
        (fun q : E × E => q.1 - δ • gradient f q.1 + Real.sqrt (2 * δ) • q.2) ∘
          Prod.map (fun s : E × E × E => s.2.1) id := rfl
    rw [e, ← Measure.map_map hφm ((by fun_prop : Measurable fun s : E × E × E => s.2.1).prodMap
      measurable_id), ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
      ih]
    rfl

/-- The initial point and the accumulated noise of the fine chain are independent, the noise
being `𝒩(0, k δ I)`. -/
private lemma map_fineCoupling_noise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (μ : ProbabilityMeasure E) (k : ℕ) :
    (fineCoupling f δ μ k : Measure (E × E × E)).map (fun s => (s.1, s.2.2)) =
      (μ : Measure E).prod ((stdGaussian E).map (fun v => Real.sqrt (k * δ) • v)) := by
  induction k with
  | zero =>
    change ((μ : Measure E).map (fun x => (x, x, (0 : E)))).map (fun s => (s.1, s.2.2)) = _
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [CharP.cast_eq_zero, zero_mul, Real.sqrt_zero, zero_smul]
    rw [Measure.map_const, measure_univ, one_smul, Measure.prod_dirac]
    rfl
  | succ k ih =>
    change (((fineCoupling f δ μ k : Measure (E × E × E)).prod (stdGaussian E)).map
      (fineStep f δ)).map (fun s => (s.1, s.2.2)) = _
    rw [Measure.map_map (by fun_prop) (measurable_fineStep f δ)]
    have hsm : Measurable fun v : E => Real.sqrt δ • v := by fun_prop
    have e : (fun s : E × E × E => (s.1, s.2.2)) ∘ fineStep f δ =
        ((fun q : E × (E × E) => (q.1, q.2.1 + Real.sqrt δ • q.2.2)) ∘
          MeasurableEquiv.prodAssoc) ∘ Prod.map (fun s : E × E × E => (s.1, s.2.2)) id := rfl
    rw [e, ← Measure.map_map (by fun_prop) ((by fun_prop : Measurable fun s : E × E × E =>
        (s.1, s.2.2)).prodMap measurable_id),
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id, ih,
      ← Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable,
      Measure.prodAssoc_prod]
    have e2 : (fun q : E × (E × E) => (q.1, q.2.1 + Real.sqrt δ • q.2.2)) =
        Prod.map id (fun q : E × E => q.1 + Real.sqrt δ • q.2) := rfl
    rw [e2, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
      map_add_smul_stdGaussian (by positivity) hδ,
      show (k : ℝ) * δ + δ = ((k + 1 : ℕ) : ℝ) * δ by push_cast; ring]

private lemma eLpNorm_fineCoupling_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) (δ : ℝ)
    (μ : ProbabilityMeasure E) (k : ℕ) {G : E × E × E → E} (hG : Measurable G)
    {G' : E × E × E → E} (hG' : Measurable G')
    (h : ∀ q : (E × E × E) × E, G (fineStep f δ q) = G' q.1) :
    eLpNorm G 2 (fineCoupling f δ μ (k + 1) : Measure (E × E × E)) =
      eLpNorm G' 2 (fineCoupling f δ μ k : Measure (E × E × E)) := by
  change eLpNorm G 2 (((fineCoupling f δ μ k : Measure (E × E × E)).prod
    (stdGaussian E)).map (fineStep f δ)) = _
  rw [eLpNorm_map_measure hG.aestronglyMeasurable (measurable_fineStep f δ).aemeasurable]
  have e : G ∘ fineStep f δ = G' ∘ Prod.fst := funext h
  rw [e, eLpNorm_comp_measurePreserving hG'.aestronglyMeasurable measurePreserving_fst]

private lemma eLpNorm_fineCoupling_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) (δ : ℝ)
    (μ : ProbabilityMeasure E) {G : E × E × E → E} (hG : Measurable G)
    (h : ∀ x : E, G (x, x, 0) = 0) :
    eLpNorm G 2 (fineCoupling f δ μ 0 : Measure (E × E × E)) = 0 := by
  change eLpNorm G 2 ((μ : Measure E).map (fun x => (x, x, (0 : E)))) = 0
  rw [eLpNorm_map_measure hG.aestronglyMeasurable (by fun_prop)]
  have e : G ∘ (fun x : E => (x, x, (0 : E))) = 0 := funext h
  rw [e, eLpNorm_zero]

/-- Drift part of the fine chain: `‖X_k - X_0 - √2 W_k‖_{L²} ≤ ∑_{j < k} δ ‖∇f‖_{L²(P_δ^j μ)}`, as
`X_k - X_0 - √2 W_k` is a sum of `k` gradient steps. -/
private lemma eLpNorm_fine_drift_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (μ : ProbabilityMeasure E) (k : ℕ) :
    eLpNorm (fun s : E × E × E => s.2.1 - s.1 - Real.sqrt 2 • s.2.2) 2
        (fineCoupling f δ μ k : Measure (E × E × E)) ≤
      ∑ j ∈ Finset.range k, ENNReal.ofReal δ * eLpNorm (gradient f) 2 (lmcIter f δ μ j) := by
  have hg := measurable_gradient f
  have hC : Measurable fun s : E × E × E => s.2.1 - s.1 - Real.sqrt 2 • s.2.2 := by fun_prop
  induction k with
  | zero =>
    rw [eLpNorm_fineCoupling_zero f δ μ hC (fun x => by simp)]
    simp
  | succ k ih =>
    rw [eLpNorm_fineCoupling_succ f δ μ k hC
      (G' := fun s => (s.2.1 - s.1 - Real.sqrt 2 • s.2.2) - δ • gradient f s.2.1)
      (by fun_prop) (fun q => ?_), Finset.sum_range_succ]
    · refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add ih (le_of_eq ?_))
      have e1 : eLpNorm (fun s : E × E × E => δ • gradient f s.2.1) 2
          (fineCoupling f δ μ k : Measure (E × E × E)) =
          ‖δ‖ₑ * eLpNorm (fun s : E × E × E => gradient f s.2.1) 2
            (fineCoupling f δ μ k : Measure (E × E × E)) :=
        eLpNorm_const_smul δ (fun s : E × E × E => gradient f s.2.1) 2 _
      rw [e1, Real.eNorm_of_nonneg hδ, ← map_fineCoupling_current f δ μ k,
        eLpNorm_map_measure hg.aestronglyMeasurable (by fun_prop)]
      rfl
    · simp only [fineStep]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) δ, smul_add, smul_smul]
      abel

/-- The accumulated noise of the fine chain has `L²` norm `√(k δ) ‖ξ‖_{L²}`. -/
private lemma eLpNorm_fine_noise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (μ : ProbabilityMeasure E) (k : ℕ) :
    eLpNorm (fun s : E × E × E => s.2.2) 2 (fineCoupling f δ μ k : Measure (E × E × E)) =
      ENNReal.ofReal (Real.sqrt (k * δ)) * eLpNorm id 2 (stdGaussian E) := by
  have e : (fun s : E × E × E => s.2.2) = Prod.snd ∘ (fun s : E × E × E => (s.1, s.2.2)) := rfl
  rw [e, ← eLpNorm_map_measure measurable_snd.aestronglyMeasurable (by fun_prop),
    map_fineCoupling_noise f hδ μ k]
  have h1 : eLpNorm (Prod.snd : E × E → E) 2 ((μ : Measure E).prod
      ((stdGaussian E).map (fun v => Real.sqrt (k * δ) • v))) =
      eLpNorm id 2 ((stdGaussian E).map (fun v => Real.sqrt (k * δ) • v)) :=
    eLpNorm_comp_measurePreserving measurable_id.aestronglyMeasurable measurePreserving_snd
  rw [h1, eLpNorm_map_measure measurable_id.aestronglyMeasurable (by fun_prop)]
  have e2 : (id ∘ fun v : E => Real.sqrt (k * δ) • v) = Real.sqrt (k * δ) • (id : E → E) := rfl
  rw [e2, eLpNorm_const_smul, Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]

/-- The accumulated discretization error `A_k = X_0 - k δ ∇f(X_0) + √2 W_k - X_k` satisfies
`‖A_k‖_{L²} ≤ ∑_{j < k} δ M ‖X_j - X_0‖_{L²}`. -/
private lemma eLpNorm_fine_error_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {M : ℝ}
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    {δ : ℝ} (hδ : 0 ≤ δ) (μ : ProbabilityMeasure E) (k : ℕ) :
    eLpNorm (fun s : E × E × E =>
        s.1 - ((k : ℝ) * δ) • gradient f s.1 + Real.sqrt 2 • s.2.2 - s.2.1) 2
        (fineCoupling f δ μ k : Measure (E × E × E)) ≤
      ∑ j ∈ Finset.range k, ENNReal.ofReal (δ * M) *
        eLpNorm (fun s : E × E × E => s.2.1 - s.1) 2
          (fineCoupling f δ μ j : Measure (E × E × E)) := by
  have hg := measurable_gradient f
  induction k with
  | zero =>
    rw [eLpNorm_fineCoupling_zero f δ μ (by fun_prop) (fun x => by simp)]
    simp
  | succ k ih =>
    rw [eLpNorm_fineCoupling_succ f δ μ k (by fun_prop)
      (G' := fun s => (s.1 - ((k : ℝ) * δ) • gradient f s.1 + Real.sqrt 2 • s.2.2 - s.2.1) +
        δ • (gradient f s.2.1 - gradient f s.1))
      (by fun_prop) (fun q => ?_), Finset.sum_range_succ]
    · refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ih ?_)
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (by fun_prop) (ae_of_all _ fun s => ?_) 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsmooth _ _) hδ
    · simp only [fineStep]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) δ, smul_add, smul_smul]
      push_cast
      module

/-- **One big step versus `n` small steps.** For `h = n δ`, the synchronous coupling bounds
`W₂(P_h μ, P_δⁿ μ)` by the `L²` norm of the accumulated discretization error. -/
private lemma wasserstein_lmcStep_lmcIter_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (μ : ProbabilityMeasure E) (n : ℕ) :
    wasserstein 2 (⟨lmcStep f (n * δ) μ, inferInstance⟩ : ProbabilityMeasure E)
        (lmcIter f δ μ n) ≤
      eLpNorm (fun s : E × E × E =>
        s.1 - ((n : ℝ) * δ) • gradient f s.1 + Real.sqrt 2 • s.2.2 - s.2.1) 2
        (fineCoupling f δ μ n : Measure (E × E × E)) := by
  have hg := measurable_gradient f
  set ν : Measure (E × E × E) := (fineCoupling f δ μ n : Measure (E × E × E)) with hν
  set T : E × E × E → E × E := fun s =>
    (s.1 - ((n : ℝ) * δ) • gradient f s.1 + Real.sqrt 2 • s.2.2, s.2.1) with hT
  have hTm : Measurable T := by fun_prop
  let Γ : ProbabilityMeasure (E × E) := ⟨ν.map T, inferInstance⟩
  have hφm := measurable_lmcUpdate f ((n : ℝ) * δ)
  have hcoup : IsCoupling (⟨lmcStep f (n * δ) μ, inferInstance⟩ : ProbabilityMeasure E)
      (lmcIter f δ μ n) Γ := by
    refine ⟨?_, ?_⟩
    · change lmcStep f (n * δ) μ = (ν.map T).map Prod.fst
      rw [Measure.map_map measurable_fst hTm]
      have e : Prod.fst ∘ T = (fun q : E × E => q.1 - ((n : ℝ) * δ) • gradient f q.1 +
          Real.sqrt 2 • q.2) ∘ (fun s : E × E × E => (s.1, s.2.2)) := rfl
      rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), hν,
        map_fineCoupling_noise f hδ μ n]
      have e3 : (μ : Measure E).prod ((stdGaussian E).map (fun v => Real.sqrt (n * δ) • v)) =
          ((μ : Measure E).prod (stdGaussian E)).map
            (Prod.map id (fun v : E => Real.sqrt (n * δ) • v)) := by
        rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
      rw [e3, Measure.map_map (by fun_prop) (by fun_prop)]
      unfold lmcStep
      congr 1
      funext q
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, smul_smul]
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    · change (lmcIter f δ μ n : Measure E) = (ν.map T).map Prod.snd
      rw [Measure.map_map measurable_snd hTm]
      exact (map_fineCoupling_current f δ μ n).symm
  refine (wasserstein_le_of_isCoupling (by norm_num) hcoup).trans (le_of_eq ?_)
  change (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(ν.map T)) ^ (1 / (2 : ℝ)) = _
  rw [lintegral_map (measurable_edist.pow_const _) hTm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (by fun_prop)]
  simp only [ENNReal.toReal_ofNat, hT, eDist_eq_eNorm_sub]

/-- The `L²` norm of an `M`-Lipschitz gradient moves by at most `M W₂`. -/
private lemma eLpNorm_gradient_le_add_wasserstein {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {M : ℝ}
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (ν μ : ProbabilityMeasure E) :
    eLpNorm (gradient f) 2 (ν : Measure E) ≤
      eLpNorm (gradient f) 2 (μ : Measure E) + ENNReal.ofReal M * wasserstein 2 ν μ := by
  have hg := measurable_gradient f
  obtain ⟨κ, ⟨h1, h2⟩, hcost⟩ :=
    MathlibExt.MeasureTheory.OptimalTransport.Existence.exists_isCoupling_lintegral_eq_transportCost
      2 ν μ
  have hν : eLpNorm (gradient f) 2 (ν : Measure E) =
      eLpNorm (fun z : E × E => gradient f z.1) 2 (κ : Measure (E × E)) := by
    rw [h1, eLpNorm_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable]; rfl
  have hμ : eLpNorm (gradient f) 2 (μ : Measure E) =
      eLpNorm (fun z : E × E => gradient f z.2) 2 (κ : Measure (E × E)) := by
    rw [h2, eLpNorm_map_measure hg.aestronglyMeasurable measurable_snd.aemeasurable]; rfl
  have hW : eLpNorm (fun z : E × E => z.1 - z.2) 2 (κ : Measure (E × E)) = wasserstein 2 ν μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (by fun_prop),
      wasserstein, ← hcost]
    simp only [ENNReal.toReal_ofNat, eDist_eq_eNorm_sub]
  rw [hν, hμ, ← hW]
  have e : (fun z : E × E => gradient f z.1) =
      (fun z : E × E => gradient f z.2) + (fun z : E × E => gradient f z.1 - gradient f z.2) := by
    funext z; simp
  rw [e]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl ?_)
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (by fun_prop) (ae_of_all _ fun z => hsmooth _ _) 2

/-- If one step does not expand `W₂`, then `W₂(P_δ^j μ, μ) ≤ j W₂(P_δ μ, μ)`. -/
private lemma wasserstein_lmcIter_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) (δ : ℝ)
    (hcontr : ∀ ν₁ ν₂ : ProbabilityMeasure E,
      wasserstein 2 (⟨lmcStep f δ ν₁, inferInstance⟩ : ProbabilityMeasure E)
        ⟨lmcStep f δ ν₂, inferInstance⟩ ≤ wasserstein 2 ν₁ ν₂)
    (μ : ProbabilityMeasure E) (j : ℕ) :
    wasserstein 2 (lmcIter f δ μ j) μ ≤
      j * wasserstein 2 (⟨lmcStep f δ μ, inferInstance⟩ : ProbabilityMeasure E) μ := by
  induction j with
  | zero => simp [lmcIter, wasserstein_self (by norm_num : (0 : ℝ) < 2)]
  | succ j ih =>
    calc wasserstein 2 (lmcIter f δ μ (j + 1)) μ
        ≤ wasserstein 2 (lmcIter f δ μ (j + 1))
            (⟨lmcStep f δ μ, inferInstance⟩ : ProbabilityMeasure E) +
          wasserstein 2 (⟨lmcStep f δ μ, inferInstance⟩ : ProbabilityMeasure E) μ :=
          wasserstein_triangle (by norm_num) _ _ _
      _ ≤ wasserstein 2 (lmcIter f δ μ j) μ +
          wasserstein 2 (⟨lmcStep f δ μ, inferInstance⟩ : ProbabilityMeasure E) μ :=
          add_le_add (hcontr _ _) le_rfl
      _ ≤ _ := by
          refine (add_le_add ih le_rfl).trans (le_of_eq ?_)
          push_cast
          ring

private lemma sum_range_sqrt_le (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.sqrt k ≤ 2 / 3 * n * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    set a := Real.sqrt n with ha
    set b := Real.sqrt ((n + 1 : ℕ) : ℝ) with hb
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have ha2 : a ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
    have hb2 : b ^ 2 = n + 1 := by rw [hb, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
    have key : 2 / 3 * n * a + a ≤ 2 / 3 * ((n + 1 : ℕ) : ℝ) * b := by
      push_cast
      rw [← ha2, show (a ^ 2 + 1 : ℝ) = b ^ 2 by linarith]
      nlinarith [mul_nonneg (sub_nonneg.2 hab) (add_nonneg ha0 (add_nonneg ha0 ha0)),
        mul_nonneg ha0 (sub_nonneg.2 hab), mul_nonneg (mul_nonneg ha0 ha0) (sub_nonneg.2 hab)]
    linarith

private lemma sum_range_natCast_le (n : ℕ) : ∑ k ∈ Finset.range n, (k : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

/-- **Fine-chain bound for `n` steps.** Comparing one step of size `n δ` with `n` steps of size
`δ`, all driven by the same Gaussian noise, gives
`W₂(P_{nδ} μ, μ) ≤ M γ₁ (nδ)²/2 + (2√2/3) M s (nδ)^{3/2} + n K δ^{3/2}` with
`γ₁ = G + M n K δ^{3/2}`, where `K δ^{3/2}` bounds the one-step bias at step `δ`. -/
private lemma wasserstein_lmcStep_target_le_fine_n {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (μ : ProbabilityMeasure E) {δ K Gr s : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hGr : 0 ≤ Gr) (hs : 0 ≤ s)
    (hcontr : ∀ ν₁ ν₂ : ProbabilityMeasure E,
      wasserstein 2 (⟨lmcStep f δ ν₁, inferInstance⟩ : ProbabilityMeasure E)
        ⟨lmcStep f δ ν₂, inferInstance⟩ ≤ wasserstein 2 ν₁ ν₂)
    (hB : wasserstein 2 (⟨lmcStep f δ μ, inferInstance⟩ : ProbabilityMeasure E) μ ≤
        ENNReal.ofReal (K * δ * Real.sqrt δ))
    (hG : eLpNorm (gradient f) 2 (μ : Measure E) ≤ ENNReal.ofReal Gr)
    (hσ : eLpNorm id 2 (stdGaussian E) ≤ ENNReal.ofReal s) (n : ℕ) :
    wasserstein 2 (⟨lmcStep f (n * δ) μ, inferInstance⟩ : ProbabilityMeasure E) μ ≤
      ENNReal.ofReal (M * (Gr + M * (n * (K * δ * Real.sqrt δ))) * (n * δ) ^ 2 / 2 +
        2 * Real.sqrt 2 / 3 * M * s * ((n * δ) * Real.sqrt (n * δ)) +
          n * (K * δ * Real.sqrt δ)) := by
  set b := K * δ * Real.sqrt δ with hb
  have hb0 : 0 ≤ b := by positivity
  set γ₁ := Gr + M * (n * b) with hγ₁
  have hγ₁0 : 0 ≤ γ₁ := by positivity
  -- gradient moments along the iterates
  have hgj : ∀ j ≤ n, eLpNorm (gradient f) 2 (lmcIter f δ μ j : Measure E) ≤
      ENNReal.ofReal γ₁ := by
    intro j hj
    refine (eLpNorm_gradient_le_add_wasserstein hsmooth (lmcIter f δ μ j) μ).trans ?_
    have hW := (wasserstein_lmcIter_le f δ hcontr μ j).trans
      (mul_le_mul_right hB (j : ℝ≥0∞))
    have hjn : (j : ℝ≥0∞) * ENNReal.ofReal b ≤ ENNReal.ofReal (n * b) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hb0)
    calc eLpNorm (gradient f) 2 (μ : Measure E) + ENNReal.ofReal M *
          wasserstein 2 (lmcIter f δ μ j) μ
        ≤ ENNReal.ofReal Gr + ENNReal.ofReal M * ENNReal.ofReal (n * b) :=
          add_le_add hG (mul_le_mul_right (hW.trans hjn) _)
      _ = ENNReal.ofReal γ₁ := by
          rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_add hGr (by positivity)]
  -- displacement of the fine chain
  have hek : ∀ k ≤ n, eLpNorm (fun z : E × E × E => z.2.1 - z.1) 2
      (fineCoupling f δ μ k : Measure (E × E × E)) ≤
      ENNReal.ofReal (k * δ * γ₁ + Real.sqrt 2 * Real.sqrt (k * δ) * s) := by
    intro k hk
    have hc : eLpNorm (fun z : E × E × E => z.2.1 - z.1 - Real.sqrt 2 • z.2.2) 2
        (fineCoupling f δ μ k : Measure (E × E × E)) ≤ ENNReal.ofReal (k * δ * γ₁) := by
      refine (eLpNorm_fine_drift_le f hδ.le μ k).trans ?_
      calc ∑ j ∈ Finset.range k, ENNReal.ofReal δ * eLpNorm (gradient f) 2
            (lmcIter f δ μ j : Measure E)
          ≤ ∑ j ∈ Finset.range k, ENNReal.ofReal δ * ENNReal.ofReal γ₁ :=
            Finset.sum_le_sum fun j hj =>
              mul_le_mul_right (hgj j ((Finset.mem_range.1 hj).le.trans hk)) _
        _ = ENNReal.ofReal (k * δ * γ₁) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_mul hδ.le,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
    have e : (fun z : E × E × E => z.2.1 - z.1) =
        (fun z : E × E × E => z.2.1 - z.1 - Real.sqrt 2 • z.2.2) +
          Real.sqrt 2 • (fun z : E × E × E => z.2.2) := by
      funext z; simp
    rw [e]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_fine_noise f hδ.le μ k,
      Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]
    calc eLpNorm (fun z : E × E × E => z.2.1 - z.1 - Real.sqrt 2 • z.2.2) 2
          (fineCoupling f δ μ k : Measure (E × E × E)) +
          ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal (Real.sqrt (k * δ)) *
            eLpNorm id 2 (stdGaussian E))
        ≤ ENNReal.ofReal (k * δ * γ₁) + ENNReal.ofReal (Real.sqrt 2) *
            (ENNReal.ofReal (Real.sqrt (k * δ)) * ENNReal.ofReal s) :=
          add_le_add hc (mul_le_mul_right (mul_le_mul_right hσ _) _)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul
            (Real.sqrt_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  -- the comparison of one big step with `n` small steps
  have hbig : wasserstein 2 (⟨lmcStep f (n * δ) μ, inferInstance⟩ : ProbabilityMeasure E)
      (lmcIter f δ μ n) ≤ ENNReal.ofReal (∑ k ∈ Finset.range n,
        δ * M * (k * δ * γ₁ + Real.sqrt 2 * Real.sqrt (k * δ) * s)) := by
    refine (wasserstein_lmcStep_lmcIter_le f hδ.le μ n).trans
      ((eLpNorm_fine_error_le hsmooth hδ.le μ n).trans ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ δ * M)]
    exact mul_le_mul_right (hek k (Finset.mem_range.1 hk).le) _
  have hsum : ∑ k ∈ Finset.range n, δ * M * (k * δ * γ₁ + Real.sqrt 2 * Real.sqrt (k * δ) * s) ≤
      M * γ₁ * (n * δ) ^ 2 / 2 + 2 * Real.sqrt 2 / 3 * M * s * ((n * δ) * Real.sqrt (n * δ)) := by
    have h1 := sum_range_natCast_le n
    have h4 := sum_range_sqrt_le n
    have hsq : ∀ k : ℕ, Real.sqrt (k * δ) = Real.sqrt k * Real.sqrt δ := fun k =>
      Real.sqrt_mul (Nat.cast_nonneg _) δ
    simp_rw [hsq]
    have e : ∑ k ∈ Finset.range n, δ * M * (k * δ * γ₁ + Real.sqrt 2 *
        (Real.sqrt k * Real.sqrt δ) * s) =
        δ ^ 2 * M * γ₁ * ∑ k ∈ Finset.range n, (k : ℝ) +
          δ * Real.sqrt δ * M * Real.sqrt 2 * s * ∑ k ∈ Finset.range n, Real.sqrt k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e]
    have hA : δ ^ 2 * M * γ₁ * ∑ k ∈ Finset.range n, (k : ℝ) ≤ δ ^ 2 * M * γ₁ * ((n : ℝ) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hB' : δ * Real.sqrt δ * M * Real.sqrt 2 * s * ∑ k ∈ Finset.range n, Real.sqrt k ≤
        δ * Real.sqrt δ * M * Real.sqrt 2 * s * (2 / 3 * n * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    calc _ ≤ δ ^ 2 * M * γ₁ * ((n : ℝ) ^ 2 / 2) +
          δ * Real.sqrt δ * M * Real.sqrt 2 * s * (2 / 3 * n * Real.sqrt n) := add_le_add hA hB'
      _ = _ := by ring
  calc wasserstein 2 (⟨lmcStep f (n * δ) μ, inferInstance⟩ : ProbabilityMeasure E) μ
      ≤ wasserstein 2 (⟨lmcStep f (n * δ) μ, inferInstance⟩ : ProbabilityMeasure E)
          (lmcIter f δ μ n) + wasserstein 2 (lmcIter f δ μ n) μ :=
        wasserstein_triangle (by norm_num) _ _ _
    _ ≤ ENNReal.ofReal (M * γ₁ * (n * δ) ^ 2 / 2 +
          2 * Real.sqrt 2 / 3 * M * s * ((n * δ) * Real.sqrt (n * δ))) +
          ENNReal.ofReal (n * b) := by
        refine add_le_add (hbig.trans (ENNReal.ofReal_le_ofReal hsum)) ?_
        refine (wasserstein_lmcIter_le f δ hcontr μ n).trans ?_
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        exact mul_le_mul_right hB _
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Discretization bias from approximate invariance at small steps.** If one step of size
`δ ≤ δ₀` does not expand `W₂` and moves `μ` by at most `K δ^{3/2}`, then for every `h > 0`,
`W₂(P_h μ, μ) ≤ M G h² / 2 + (2√2/3) M s h^{3/2}`, where `G` bounds `‖∇f‖_{L²(μ)}` and `s` bounds
`‖ξ‖_{L²}` for a standard Gaussian `ξ`. -/
private lemma wasserstein_lmcStep_target_le_fine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (μ : ProbabilityMeasure E) {h δ₀ K Gr s : ℝ} (hh : 0 < h) (hδ₀ : 0 < δ₀) (hK : 0 ≤ K)
    (hGr : 0 ≤ Gr) (hs : 0 ≤ s)
    (hcontr : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ ν₁ ν₂ : ProbabilityMeasure E,
      wasserstein 2 (⟨lmcStep f δ ν₁, inferInstance⟩ : ProbabilityMeasure E)
        ⟨lmcStep f δ ν₂, inferInstance⟩ ≤ wasserstein 2 ν₁ ν₂)
    (hB : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      wasserstein 2 (⟨lmcStep f δ μ, inferInstance⟩ : ProbabilityMeasure E) μ ≤
        ENNReal.ofReal (K * δ * Real.sqrt δ))
    (hG : eLpNorm (gradient f) 2 (μ : Measure E) ≤ ENNReal.ofReal Gr)
    (hσ : eLpNorm id 2 (stdGaussian E) ≤ ENNReal.ofReal s) :
    wasserstein 2 (⟨lmcStep f h μ, inferInstance⟩ : ProbabilityMeasure E) μ ≤
      ENNReal.ofReal (M * Gr * h ^ 2 / 2 + 2 * Real.sqrt 2 / 3 * M * s * (h * Real.sqrt h)) := by
  set u : ℕ → ℝ := fun n => K * h * Real.sqrt (h / n) with hu
  set X : ℕ → ℝ := fun n => M * (Gr + M * u n) * h ^ 2 / 2 +
    2 * Real.sqrt 2 / 3 * M * s * (h * Real.sqrt h) + u n with hX
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => h / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat h
    have h2 : Tendsto (fun n : ℕ => Real.sqrt (h / n)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at this
      exact this
    simpa [hu] using h2.const_mul (K * h)
  have hXlim : Tendsto X atTop (𝓝 (M * Gr * h ^ 2 / 2 +
      2 * Real.sqrt 2 / 3 * M * s * (h * Real.sqrt h))) := by
    have : Tendsto X atTop (𝓝 (M * (Gr + M * 0) * h ^ 2 / 2 +
        2 * Real.sqrt 2 / 3 * M * s * (h * Real.sqrt h) + 0)) := by
      simp only [hX]
      exact ((((tendsto_const_nhds.add (hu0.const_mul M)).const_mul M).mul_const _).div_const
        _ |>.add tendsto_const_nhds).add hu0
    simpa using this
  have hev : ∀ᶠ n : ℕ in atTop,
      wasserstein 2 (⟨lmcStep f h μ, inferInstance⟩ : ProbabilityMeasure E) μ ≤
        ENNReal.ofReal (X n) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (h / δ₀)
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    have hn0 : (0 : ℝ) < n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.le_add_left 1 N).trans hn
      linarith
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast (Nat.le_succ N).trans hn
    set δ := h / n with hδ
    have hδ0 : 0 < δ := div_pos hh hn0
    have hδδ₀ : δ ≤ δ₀ := by
      rw [hδ, div_le_iff₀ hn0]
      have := (div_lt_iff₀ hδ₀).1 hN
      nlinarith
    have hnδ : (n : ℝ) * δ = h := by rw [hδ]; field_simp
    have key := wasserstein_lmcStep_target_le_fine_n hM hsmooth μ hδ0 hK hGr hs
      (hcontr δ hδ0 hδδ₀) (hB δ hδ0 hδδ₀) hG hσ n
    rw [hnδ] at key
    refine key.trans (le_of_eq ?_)
    congr 1
    have hun : (n : ℝ) * (K * δ * Real.sqrt δ) = u n := by
      simp only [hu, ← hδ]
      rw [← hnδ]
      ring
    simp only [hX, hun]
  exact ge_of_tendsto (ENNReal.tendsto_ofReal hXlim) hev

/-- A strongly convex differentiable function on `ℝ^p` has a critical point (its minimizer). -/
private lemma exists_gradient_eq_zero {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ} {m : ℝ}
    (hm : 0 < m)
    (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ')) :
    ∃ a, gradient f a = 0 := by
  set g0 := gradient f 0 with hg0
  have hlow : ∀ x, f 0 - ‖g0‖ ^ 2 / m + m / 4 * ‖x‖ ^ 2 ≤ f x := by
    intro x
    have h1 := hconv x 0
    simp only [sub_zero] at h1
    have h2 : -inner ℝ g0 x ≤ ‖g0‖ * ‖x‖ := by
      have := abs_real_inner_le_norm g0 x
      linarith [neg_abs_le (inner ℝ g0 x)]
    have h3 : ‖g0‖ * ‖x‖ ≤ ‖g0‖ ^ 2 / m + m / 4 * ‖x‖ ^ 2 := by
      rw [div_add' _ _ _ hm.ne', le_div_iff₀ hm]
      nlinarith [sq_nonneg (‖g0‖ - m / 2 * ‖x‖)]
    linarith
  have htend : Tendsto f (cocompact (EuclideanSpace ℝ (Fin p))) atTop := by
    refine tendsto_atTop_mono hlow ?_
    have h1 : Tendsto (fun x : EuclideanSpace ℝ (Fin p) => m / 4 * ‖x‖ ^ 2)
        (cocompact (EuclideanSpace ℝ (Fin p))) atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).const_mul_atTop
        (by positivity)
    exact tendsto_atTop_add_const_left _ _ h1
  obtain ⟨a, ha⟩ := hdiff.continuous.exists_forall_le htend
  refine ⟨a, ?_⟩
  have hmin : IsLocalMin f a := Eventually.of_forall ha
  simp [gradient, hmin.fderiv_eq_zero]

/-- Co-coercivity at a critical point: `‖∇f(x)‖² ≤ M ⟪∇f(x), x - a⟫`. -/
private lemma norm_gradient_sq_le_of_gradient_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : E, m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    (hsmooth : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖) {a : E}
    (ha : gradient f a = 0) (x : E) :
    ‖gradient f x‖ ^ 2 ≤ M * inner ℝ (gradient f x) (x - a) := by
  have hconv0 : ∀ θ θ' : E, (0 : ℝ) / 2 * ‖θ - θ'‖ ^ 2 ≤
      f θ - f θ' - inner ℝ (gradient f θ') (θ - θ') := fun θ θ' => by
    have := hconv θ θ'
    have : 0 ≤ m / 2 * ‖θ - θ'‖ ^ 2 := by positivity
    simp only [zero_div, zero_mul]
    linarith
  have h := cocoercive_aux hM.le hdiff hconv0 hsmooth x a (1 / M)
  simp only [ha, sub_zero, zero_smul] at h
  have e : (2 * (1 / M) - M * (1 / M) ^ 2) = 1 / M := by field_simp; ring
  rw [e] at h
  have := mul_le_mul_of_nonneg_left h hM.le
  rwa [← mul_assoc, mul_one_div_cancel hM.ne', one_mul] at this

/-- Second moment of one Gaussian-perturbed point: `∫ ‖w + s ξ‖² d𝒩(0, I) = ‖w‖² + s² p`. -/
private lemma lintegral_enorm_add_smul_sq_stdGaussian (p : ℕ) (w : EuclideanSpace ℝ (Fin p))
    (s : ℝ) :
    ∫⁻ v, ‖w + s • v‖ₑ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) =
      ENNReal.ofReal (‖w‖ ^ 2 + s ^ 2 * p) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin p))
  have hid : Integrable (fun v : EuclideanSpace ℝ (Fin p) => v) γ :=
    IsGaussian.memLp_two_id.integrable (by norm_num)
  have hsq : Integrable (fun v : EuclideanSpace ℝ (Fin p) => ‖v‖ ^ 2) γ :=
    (IsGaussian.memLp_two_id (μ := γ)).integrable_norm_pow two_ne_zero
  have hin : Integrable (fun v : EuclideanSpace ℝ (Fin p) => inner ℝ w v) γ := hid.const_inner w
  have hexp : ∀ v : EuclideanSpace ℝ (Fin p),
      ‖w + s • v‖ ^ 2 = ‖w‖ ^ 2 + 2 * s * inner ℝ w v + s ^ 2 * ‖v‖ ^ 2 := by
    intro v
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hint : Integrable (fun v : EuclideanSpace ℝ (Fin p) => ‖w + s • v‖ ^ 2) γ := by
    simp_rw [hexp]
    exact ((integrable_const _).add (hin.const_mul _)).add (hsq.const_mul _)
  simp_rw [enorm_sq_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
  congr 1
  simp_rw [hexp]
  have hI3 : Integrable (fun v : EuclideanSpace ℝ (Fin p) => 2 * s * inner ℝ w v) γ :=
    hin.const_mul _
  have hI1 : Integrable (fun v : EuclideanSpace ℝ (Fin p) => ‖w‖ ^ 2 + 2 * s * inner ℝ w v) γ :=
    (integrable_const _).add hI3
  have hI2 : Integrable (fun v : EuclideanSpace ℝ (Fin p) => s ^ 2 * ‖v‖ ^ 2) γ :=
    hsq.const_mul _
  rw [integral_add hI1 hI2, integral_add (integrable_const _) hI3, integral_const,
    integral_const_mul, integral_const_mul, integral_inner hid, integral_id_stdGaussian,
    inner_zero_right, integral_norm_sq_stdGaussian]
  simp

/-- **Second moment after one Langevin step.** For a center `a` with `⟪∇f(x), x - a⟫ ≥ 0`,
`E‖Y - a‖² + 2δ E⟪∇f(X), X - a⟫ = E‖X - a‖² + δ² E‖∇f(X)‖² + 2δ p` for `Y ∼ P_δ μ`, `X ∼ μ`. -/
private lemma lintegral_lmcStep_sq_add {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (μ : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure μ]
    (a : EuclideanSpace ℝ (Fin p)) (hpos : ∀ x, 0 ≤ inner ℝ (gradient f x) (x - a)) :
    ∫⁻ y, ‖y - a‖ₑ ^ 2 ∂(lmcStep f δ μ) +
        ENNReal.ofReal (2 * δ) * ∫⁻ x, ENNReal.ofReal (inner ℝ (gradient f x) (x - a)) ∂μ =
      ∫⁻ x, ‖x - a‖ₑ ^ 2 ∂μ + ENNReal.ofReal (δ ^ 2) * ∫⁻ x, ‖gradient f x‖ₑ ^ 2 ∂μ +
        ENNReal.ofReal (2 * δ) * p := by
  have hg := measurable_gradient f
  have hφm := measurable_lmcUpdate f δ
  have hmeas : Measurable fun y : EuclideanSpace ℝ (Fin p) => ‖y - a‖ₑ ^ 2 := by fun_prop
  have hin : Measurable fun x : EuclideanSpace ℝ (Fin p) =>
      ENNReal.ofReal (inner ℝ (gradient f x) (x - a)) := by fun_prop
  rw [lmcStep, lintegral_map hmeas hφm, lintegral_prod _ (by fun_prop)]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin p),
      ∫⁻ v, ‖x - δ • gradient f x + Real.sqrt (2 * δ) • v - a‖ₑ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) =
      ENNReal.ofReal (‖(x - a) - δ • gradient f x‖ ^ 2 + 2 * δ * p) := by
    intro x
    have e : ∀ v : EuclideanSpace ℝ (Fin p), x - δ • gradient f x + Real.sqrt (2 * δ) • v - a =
        ((x - a) - δ • gradient f x) + Real.sqrt (2 * δ) • v := fun v => by abel
    simp_rw [e]
    rw [lintegral_enorm_add_smul_sq_stdGaussian, Real.sq_sqrt (by positivity)]
  simp_rw [hinner]
  rw [← lintegral_const_mul _ hin, ← lintegral_add_left (by fun_prop)]
  rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left hmeas,
    show ENNReal.ofReal (2 * δ) * (p : ℝ≥0∞) = ∫⁻ _ : EuclideanSpace ℝ (Fin p),
      ENNReal.ofReal (2 * δ) * p ∂μ by rw [lintegral_const, measure_univ, mul_one],
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun x => ?_
  simp only [enorm_sq_eq_ofReal]
  have hl : ENNReal.ofReal (‖(x - a) - δ • gradient f x‖ ^ 2 + 2 * δ * p) +
      ENNReal.ofReal (2 * δ) * ENNReal.ofReal (inner ℝ (gradient f x) (x - a)) =
      ENNReal.ofReal (‖(x - a) - δ • gradient f x‖ ^ 2 + 2 * δ * p +
        2 * δ * inner ℝ (gradient f x) (x - a)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by positivity) (hpos x))]
  have hr : ENNReal.ofReal (‖x - a‖ ^ 2) + ENNReal.ofReal (δ ^ 2) *
      ENNReal.ofReal (‖gradient f x‖ ^ 2) + ENNReal.ofReal (2 * δ) * (p : ℝ≥0∞) =
      ENNReal.ofReal (‖x - a‖ ^ 2 + δ ^ 2 * ‖gradient f x‖ ^ 2 + 2 * δ * p) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hl, hr]
  congr 1
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm]
  ring

/-- Minkowski's inequality through an optimal coupling: `‖X - a‖_{L²(ν)}` is at most
`‖Y - a‖_{L²(μ)} + W₂(μ, ν)`. -/
private lemma eLpNorm_sub_const_le_add_wasserstein {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : ProbabilityMeasure E) (a : E) :
    eLpNorm (fun x => x - a) 2 (ν : Measure E) ≤
      eLpNorm (fun x => x - a) 2 (μ : Measure E) + wasserstein 2 μ ν := by
  obtain ⟨κ, ⟨h1, h2⟩, hcost⟩ :=
    MathlibExt.MeasureTheory.OptimalTransport.Existence.exists_isCoupling_lintegral_eq_transportCost
      2 μ ν
  have hν : eLpNorm (fun x => x - a) 2 (ν : Measure E) =
      eLpNorm (fun z : E × E => z.2 - a) 2 (κ : Measure (E × E)) := by
    rw [h2, eLpNorm_map_measure (by fun_prop) measurable_snd.aemeasurable]; rfl
  have hμ : eLpNorm (fun x => x - a) 2 (μ : Measure E) =
      eLpNorm (fun z : E × E => z.1 - a) 2 (κ : Measure (E × E)) := by
    rw [h1, eLpNorm_map_measure (by fun_prop) measurable_fst.aemeasurable]; rfl
  have hW : eLpNorm (fun z : E × E => z.2 - z.1) 2 (κ : Measure (E × E)) = wasserstein 2 μ ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (by fun_prop),
      wasserstein, ← hcost]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [edist_comm, eDist_eq_eNorm_sub]
  rw [hν, hμ, ← hW]
  have e : (fun z : E × E => z.2 - a) =
      (fun z : E × E => z.1 - a) + (fun z : E × E => z.2 - z.1) := by
    funext z; simp
  rw [e]
  exact eLpNorm_add_le (by norm_num)

private lemma eLpNorm_two_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {F : α → E}
    {μ : Measure α} (hF : AEStronglyMeasurable F μ) :
    eLpNorm F 2 μ ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

/-- **Virial bound** at a critical point `a` of `f`: `E_π ⟪∇f(X), X - a⟫ ≤ p`. It follows from the
a-priori bias bound `W₂(P_δ π, π) = O(δ^{3/2})` by comparing second moments before and after
one Langevin step of size `δ → 0`. -/
private lemma lintegral_inner_gradient_le {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    (hsmooth : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (π : ProbabilityMeasure (EuclideanSpace ℝ (Fin p)))
    (hπ : (π : Measure (EuclideanSpace ℝ (Fin p))) = volume.withDensity
      (fun θ => ENNReal.ofReal (Real.exp (-f θ) / ∫ u, Real.exp (-f u))))
    {a : EuclideanSpace ℝ (Fin p)} (ha : gradient f a = 0) :
    ∫⁻ x, ENNReal.ofReal (inner ℝ (gradient f x) (x - a)) ∂(π : Measure _) ≤ p := by
  set μ₀ : Measure (EuclideanSpace ℝ (Fin p)) := (π : Measure (EuclideanSpace ℝ (Fin p)))
    with hμ₀
  have hpos : ∀ x, 0 ≤ inner ℝ (gradient f x) (x - a) := fun x => by
    have := norm_gradient_sq_le_of_gradient_eq_zero hm hM hdiff hconv hsmooth ha x
    have h0 : 0 ≤ ‖gradient f x‖ ^ 2 := sq_nonneg _
    by_contra hneg
    push Not at hneg
    nlinarith
  obtain ⟨K, hK, hKb⟩ := exists_wasserstein_lmcStep_target_le hm hM hdiff hconv hsmooth π hπ
  have hπ2 := lintegral_enorm_sq_lt_top_of_density hm hdiff hconv hπ
  have hG := lintegral_enorm_gradient_sq_lt_top hsmooth μ₀ hπ2
  set Φ := ∫⁻ x, ‖x - a‖ₑ ^ 2 ∂μ₀ with hΦ
  have hΦ : Φ < ∞ := by
    have hb : ∀ x : EuclideanSpace ℝ (Fin p), ‖x - a‖ₑ ^ 2 ≤
        ENNReal.ofReal 2 * ‖x‖ₑ ^ 2 + ENNReal.ofReal (2 * ‖a‖ ^ 2) := by
      intro x
      rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := norm_sub_le x a
      nlinarith [sq_nonneg (‖x‖ - ‖a‖), norm_nonneg (x - a), norm_nonneg x, norm_nonneg a]
    refine (lintegral_mono hb).trans_lt ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop),
      lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hπ2,
      ENNReal.ofReal_lt_top⟩
  set G := ∫⁻ x, ‖gradient f x‖ₑ ^ 2 ∂μ₀ with hGdef
  set V := ∫⁻ x, ENNReal.ofReal (inner ℝ (gradient f x) (x - a)) ∂μ₀ with hV
  -- the key inequality for each small `δ`
  have hstep : ∀ δ : ℝ, 0 < δ → 8 * M * δ ≤ 1 → δ ≤ 1 →
      V.toReal ≤ p + δ * G.toReal / 2 +
        Real.sqrt (Φ.toReal + G.toReal + 2 * p) * K * Real.sqrt δ + K ^ 2 * δ ^ 2 / 2 ∧
      V < ∞ := by
    intro δ hδ hδM hδ1
    set Pπ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) := ⟨lmcStep f δ μ₀, inferInstance⟩
    have hid := lintegral_lmcStep_sq_add f hδ.le μ₀ a hpos
    set Φ' := ∫⁻ y, ‖y - a‖ₑ ^ 2 ∂(lmcStep f δ μ₀) with hΦ'
    have hmin := eLpNorm_sub_const_le_add_wasserstein Pπ π a
    have hB := hKb δ hδ hδM
    set B := wasserstein 2 Pπ π with hBdef
    set e' := eLpNorm (fun x => x - a) 2 (lmcStep f δ μ₀) with he'
    have he2 : e' ^ 2 = Φ' := eLpNorm_two_sq (by fun_prop)
    have he2' : eLpNorm (fun x => x - a) 2 μ₀ ^ 2 = Φ := eLpNorm_two_sq (by fun_prop)
    have hRfin : Φ + ENNReal.ofReal (δ ^ 2) * G + ENNReal.ofReal (2 * δ) * p < ∞ :=
      ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hΦ, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        hG⟩, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top p)⟩
    have hΦ'fin : Φ' < ∞ := lt_of_le_of_lt (le_self_add.trans_eq hid) hRfin
    have hVfin : ENNReal.ofReal (2 * δ) * V < ∞ :=
      lt_of_le_of_lt (le_add_self.trans_eq hid) hRfin
    have hVfin' : V < ∞ := by
      have h2δ : ENNReal.ofReal (2 * δ) ≠ 0 := by simp [hδ]
      by_contra hc
      rw [not_lt, top_le_iff] at hc
      rw [hc, ENNReal.mul_top h2δ] at hVfin
      exact lt_irrefl _ hVfin
    have hBfin : B < ∞ := lt_of_le_of_lt hB ENNReal.ofReal_lt_top
    -- `Φ ≤ (e' + B)² = Φ' + 2 e' B + B²`
    have hsq : Φ ≤ Φ' + 2 * e' * B + B ^ 2 := by
      rw [← he2', ← he2]
      calc eLpNorm (fun x => x - a) 2 μ₀ ^ 2 ≤ (e' + B) ^ 2 := by gcongr; exact hmin
        _ = e' ^ 2 + 2 * e' * B + B ^ 2 := by ring
    have he'fin : e' < ∞ := by
      have : e' ^ 2 < ∞ := he2 ▸ hΦ'fin
      exact (ENNReal.pow_lt_top_iff.1 this).resolve_right (by norm_num)
    have hid' := congrArg ENNReal.toReal hid
    rw [ENNReal.toReal_add hΦ'fin.ne hVfin.ne, ENNReal.toReal_add (ENNReal.add_lt_top.2
      ⟨hΦ, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG⟩).ne (ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top p)).ne, ENNReal.toReal_add hΦ.ne
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG).ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal
        (by positivity), ENNReal.toReal_natCast] at hid'
    have hsq' := (ENNReal.toReal_le_toReal hΦ.ne (by
      exact (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hΦ'fin, ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (by norm_num) he'fin) hBfin⟩, ENNReal.pow_lt_top hBfin⟩).ne)).2 hsq
    rw [ENNReal.toReal_add (ENNReal.add_lt_top.2 ⟨hΦ'fin, ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (by norm_num) he'fin) hBfin⟩).ne (ENNReal.pow_lt_top hBfin).ne,
      ENNReal.toReal_add hΦ'fin.ne (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) he'fin)
        hBfin).ne, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow] at hsq'
    have hBr : B.toReal ≤ K * δ * Real.sqrt δ :=
      (ENNReal.toReal_le_toReal hBfin.ne ENNReal.ofReal_ne_top).2 hB |>.trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hBr0 : 0 ≤ B.toReal := ENNReal.toReal_nonneg
    have he2r : e'.toReal ^ 2 = Φ'.toReal := by rw [← ENNReal.toReal_pow, he2]
    have hVr0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
    have hGr0 : 0 ≤ G.toReal := ENNReal.toReal_nonneg
    have hΦr0 : 0 ≤ Φ.toReal := ENNReal.toReal_nonneg
    have her0 : 0 ≤ e'.toReal := ENNReal.toReal_nonneg
    -- bound on `e'`
    have he'b : e'.toReal ≤ Real.sqrt (Φ.toReal + G.toReal + 2 * p) := by
      rw [← Real.sqrt_sq her0]
      refine Real.sqrt_le_sqrt ?_
      rw [he2r]
      have h1 : δ ^ 2 * G.toReal ≤ G.toReal := by
        have : δ ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have h2 : 2 * δ * (p : ℝ) ≤ 2 * p := by
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
        nlinarith
      have : 0 ≤ 2 * δ * V.toReal := by positivity
      simp only [ENNReal.toReal_ofNat] at hsq'
      linarith
    set C₀ := Real.sqrt (Φ.toReal + G.toReal + 2 * p) with hC₀
    have hC₀0 : 0 ≤ C₀ := Real.sqrt_nonneg _
    refine ⟨?_, hVfin'⟩
    -- `2 δ V ≤ 2 e' B + B² + δ² G + 2 δ p`
    simp only [ENNReal.toReal_ofNat] at hsq'
    have hmain : 2 * δ * V.toReal ≤ 2 * C₀ * (K * δ * Real.sqrt δ) + (K * δ * Real.sqrt δ) ^ 2 +
        δ ^ 2 * G.toReal + 2 * δ * p := by
      have h1 : e'.toReal * B.toReal ≤ C₀ * (K * δ * Real.sqrt δ) :=
        mul_le_mul he'b hBr hBr0 hC₀0
      have h2 : B.toReal ^ 2 ≤ (K * δ * Real.sqrt δ) ^ 2 := pow_le_pow_left₀ hBr0 hBr 2
      nlinarith
    have hsδ : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
    have e1 : (K * δ * Real.sqrt δ) ^ 2 = K ^ 2 * δ ^ 3 := by
      rw [mul_pow, mul_pow, hsδ]; ring
    rw [e1] at hmain
    have h2δ : 0 < 2 * δ := by positivity
    rw [← mul_le_mul_iff_of_pos_left h2δ]
    have : 2 * δ * (p + δ * G.toReal / 2 + C₀ * K * Real.sqrt δ + K ^ 2 * δ ^ 2 / 2) =
        2 * C₀ * (K * δ * Real.sqrt δ) + K ^ 2 * δ ^ 3 + δ ^ 2 * G.toReal + 2 * δ * p := by ring
    rw [this]
    exact hmain
  -- pass to the limit `δ → 0`
  set δ₁ := min (1 / (8 * M)) 1 with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (by positivity) one_pos
  have hVfin : V < ∞ := (hstep δ₁ hδ₁0 (by
    have := min_le_left (1 / (8 * M)) 1
    rw [le_div_iff₀ (by positivity)] at this; linarith) (min_le_right _ _)).2
  set C₀ := Real.sqrt (Φ.toReal + G.toReal + 2 * p)
  have hlim : Tendsto (fun δ : ℝ => (p : ℝ) + δ * G.toReal / 2 + C₀ * K * Real.sqrt δ +
      K ^ 2 * δ ^ 2 / 2) (𝓝[>] 0) (𝓝 (p + 0 * G.toReal / 2 + C₀ * K * Real.sqrt 0 +
        K ^ 2 * 0 ^ 2 / 2)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ((((continuous_const.add ((continuous_id.mul continuous_const).div_const _)).add
      (continuous_const.mul Real.continuous_sqrt)).add
        ((continuous_const.mul (continuous_id.pow 2)).div_const _)).tendsto 0)
  simp only [zero_mul, zero_div, add_zero, Real.sqrt_zero, mul_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hlim
  have hVr : V.toReal ≤ p := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₁0] with δ hδ
    have h8 : 8 * M * δ ≤ 1 := by
      have := hδ.2.le.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at this; linarith
    exact (hstep δ hδ.1 h8 (hδ.2.le.trans (min_le_right _ _))).1
  rw [← ENNReal.ofReal_toReal hVfin.ne, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hVr

/-- **`E_π ‖∇f‖² ≤ M p`**, from co-coercivity at the minimizer and the virial bound. -/
private lemma eLpNorm_gradient_target_le {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    (hsmooth : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (π : ProbabilityMeasure (EuclideanSpace ℝ (Fin p)))
    (hπ : (π : Measure (EuclideanSpace ℝ (Fin p))) = volume.withDensity
      (fun θ => ENNReal.ofReal (Real.exp (-f θ) / ∫ u, Real.exp (-f u)))) :
    eLpNorm (gradient f) 2 (π : Measure (EuclideanSpace ℝ (Fin p))) ≤
      ENNReal.ofReal (Real.sqrt (M * p)) := by
  obtain ⟨a, ha⟩ := exists_gradient_eq_zero hm hdiff hconv
  have hV := lintegral_inner_gradient_le hm hM hdiff hconv hsmooth π hπ ha
  have hG : ∫⁻ x, ‖gradient f x‖ₑ ^ 2 ∂(π : Measure (EuclideanSpace ℝ (Fin p))) ≤
      ENNReal.ofReal (M * p) := by
    calc ∫⁻ x, ‖gradient f x‖ₑ ^ 2 ∂(π : Measure (EuclideanSpace ℝ (Fin p)))
        ≤ ∫⁻ x, ENNReal.ofReal M * ENNReal.ofReal (inner ℝ (gradient f x) (x - a))
            ∂(π : Measure (EuclideanSpace ℝ (Fin p))) := by
          refine lintegral_mono fun x => ?_
          rw [enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul hM.le]
          exact ENNReal.ofReal_le_ofReal
            (norm_gradient_sq_le_of_gradient_eq_zero hm hM hdiff hconv hsmooth ha x)
      _ = ENNReal.ofReal M * ∫⁻ x, ENNReal.ofReal (inner ℝ (gradient f x) (x - a))
            ∂(π : Measure (EuclideanSpace ℝ (Fin p))) := by
          have hg := measurable_gradient f
          exact lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal M * p := by gcongr
      _ = ENNReal.ofReal (M * p) := by
          rw [ENNReal.ofReal_mul hM.le, ENNReal.ofReal_natCast]
  have hg := measurable_gradient f
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  calc (∫⁻ x, ‖gradient f x‖ₑ ^ 2 ∂(π : Measure (EuclideanSpace ℝ (Fin p)))) ^ (1 / (2 : ℝ))
      ≤ ENNReal.ofReal (M * p) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hG (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (M * p)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]

private lemma eLpNorm_id_stdGaussian (p : ℕ) :
    eLpNorm id 2 (stdGaussian (EuclideanSpace ℝ (Fin p))) = ENNReal.ofReal (Real.sqrt p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    measurable_id.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, id_eq, ENNReal.rpow_two]
  rw [lintegral_enorm_sq_stdGaussian, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow]

/-- **One-step bias of Langevin Monte Carlo at the target**: `W₂(P_h π, π) ≤ 1.82 M h (h p)^{1/2}`
for `0 < h ≤ 2 / (m + M)`. Summed geometrically against the contraction factor `1 - m h`, it gives
the second term of Dalalyan's bound. -/
private lemma bias_le {p : ℕ} (hp : 0 < p) {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {m M h : ℝ} (hm : 0 < m) (hM : 0 < M) (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    (hsmooth : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (hh : 0 < h) (hh2 : h ≤ 2 / (m + M))
    (π : ProbabilityMeasure (EuclideanSpace ℝ (Fin p)))
    (hπ : (π : Measure (EuclideanSpace ℝ (Fin p))) = volume.withDensity
      (fun θ => ENNReal.ofReal (Real.exp (-f θ) / ∫ u, Real.exp (-f u)))) :
    wasserstein 2 (⟨lmcStep f h π, inferInstance⟩ : ProbabilityMeasure _) π ≤
      ENNReal.ofReal (182 / 100 * M * h * Real.sqrt (h * p)) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hmM : m ≤ M := le_of_conv_smooth hM.le hdiff hconv hsmooth
  obtain ⟨K, hK, hKb⟩ := exists_wasserstein_lmcStep_target_le hm hM hdiff hconv hsmooth π hπ
  set δ₀ := min (1 / (8 * M)) (2 / (m + M)) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hcontr : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ ν₁ ν₂ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p)),
        wasserstein 2 (⟨lmcStep f δ ν₁, inferInstance⟩ : ProbabilityMeasure _)
          ⟨lmcStep f δ ν₂, inferInstance⟩ ≤ wasserstein 2 ν₁ ν₂ := by
    intro δ hδ hδδ₀ ν₁ ν₂
    have hδ2 : δ ≤ 2 / (m + M) := hδδ₀.trans (min_le_right _ _)
    have hD := norm_gradStep_sub_le hm hM.le hmM hdiff hconv hsmooth hδ hδ2
    have hρ : 0 ≤ 1 - m * δ := by
      have := mul_le_mul_of_nonneg_left hδ2 hm.le
      have h2 : m * (2 / (m + M)) ≤ 1 := by
        rw [mul_div_assoc', div_le_one (by linarith)]; linarith
      linarith
    refine (wasserstein_lmcStep_le hρ hD ν₁ ν₂).trans ?_
    calc ENNReal.ofReal (1 - m * δ) * wasserstein 2 ν₁ ν₂ ≤ 1 * wasserstein 2 ν₁ ν₂ := by
          gcongr
          exact ENNReal.ofReal_le_one.2 (by nlinarith)
      _ = _ := one_mul _
  have hB : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      wasserstein 2 (⟨lmcStep f δ π, inferInstance⟩ : ProbabilityMeasure _) π ≤
        ENNReal.ofReal (K * δ * Real.sqrt δ) := by
    intro δ hδ hδδ₀
    refine hKb δ hδ ?_
    have := hδδ₀.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hG := eLpNorm_gradient_target_le hm hM hdiff hconv hsmooth π hπ
  have hσ := (eLpNorm_id_stdGaussian p).le
  have key := wasserstein_lmcStep_target_le_fine hM.le hsmooth π hh hδ₀0 hK
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hcontr hB hG hσ
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the constant: `√(Mh)/2 + 2√2/3 ≤ 1.82` since `M h ≤ 2`
  have hMh : M * h ≤ 2 := by
    have h1 : h * (m + M) ≤ 2 := by
      rw [le_div_iff₀ (by linarith)] at hh2; linarith
    nlinarith
  set a := Real.sqrt h with ha
  set q := Real.sqrt p with hq
  set r := Real.sqrt M with hr
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hha : h = a ^ 2 := (Real.sq_sqrt hh.le).symm
  have hMr : M = r ^ 2 := (Real.sq_sqrt hM.le).symm
  have hMp : Real.sqrt (M * p) = r * q := Real.sqrt_mul hM.le _
  have hhp : Real.sqrt (h * p) = a * q := Real.sqrt_mul hh.le _
  have hra : r * a ≤ Real.sqrt 2 := by
    rw [hr, ha, ← Real.sqrt_mul hM.le]; exact Real.sqrt_le_sqrt hMh
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  rw [hMp, hhp]
  have hfac : M * (r * q) * h ^ 2 / 2 + 2 * Real.sqrt 2 / 3 * M * q * (h * a) =
      M * q * a ^ 3 * (r * a / 2 + 2 * Real.sqrt 2 / 3) := by
    rw [hha]; ring
  have hfac2 : 182 / 100 * M * h * (a * q) = M * q * a ^ 3 * (182 / 100) := by
    rw [hha]; ring
  rw [hfac, hfac2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

/-- **Wasserstein convergence of Langevin Monte Carlo from any initial law.** Let `p ≥ 1` and
`f : ℝ^p → ℝ` be differentiable, `m`-strongly convex and with `M`-Lipschitz gradient, in the form
`f θ - f θ' - ⟪∇f θ', θ - θ'⟫ ≥ (m / 2) ‖θ - θ'‖²` and `‖∇f θ - ∇f θ'‖ ≤ M ‖θ - θ'‖`
(`m, M > 0`), and let `π` be the probability measure with density `e^{-f} / ∫ e^{-f}`. Let
`0 < h ≤ 2 / (m + M)` and let `ν k` be the law of the `k`-th Langevin Monte Carlo iterate
`ϑ (k + 1) = ϑ k - h ∇f(ϑ k) + √(2h) ξ (k + 1)`, started from any law `ν 0`. Then for every `K`,
`W₂(ν K, π) ≤ (1 - m h)^K W₂(ν 0, π) + 1.82 (M / m) (h p)^{1/2}`. The product is that of `[0, ∞]`,
where `0 · ∞ = 0`: the first term vanishes when `(1 - m h)^K = 0`, even if `W₂(ν 0, π) = ∞`.

Source: [A. S. Dalalyan, *Further and stronger analogy between sampling and optimization: Langevin
Monte Carlo and gradient descent* (Theorem 1(a), under condition (1) and the update rule
(2))][dalalyan2017further]. The case of an initial law at infinite `W₂`-distance from `π`, where
the right-hand side is finite only when `(1 - m h)^K = 0`, is derived here. -/
theorem wasserstein_lmc_le' {p : ℕ} (hp : 0 < p) {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {m M h : ℝ} (hm : 0 < m) (hM : 0 < M) (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    (hsmooth : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (hh : 0 < h) (hh2 : h ≤ 2 / (m + M))
    (π : ProbabilityMeasure (EuclideanSpace ℝ (Fin p)))
    (hπ : (π : Measure (EuclideanSpace ℝ (Fin p))) = volume.withDensity
      (fun θ => ENNReal.ofReal (Real.exp (-f θ) / ∫ u, Real.exp (-f u))))
    (ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ k, (ν (k + 1) : Measure (EuclideanSpace ℝ (Fin p))) = lmcStep f h (ν k))
    (K : ℕ) :
    wasserstein 2 (ν K) π ≤
      ENNReal.ofReal ((1 - m * h) ^ K) * wasserstein 2 (ν 0) π +
        ENNReal.ofReal (182 / 100 * (M / m) * Real.sqrt (h * p)) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hmM : m ≤ M := le_of_conv_smooth hM.le hdiff hconv hsmooth
  have hmh : h * (m + M) ≤ 2 := by
    rw [le_div_iff₀ (by linarith)] at hh2; linarith
  have hρ0 : 0 ≤ 1 - m * h := by nlinarith
  have hmh0 : 0 < m * h := mul_pos hm hh
  have hcontr := norm_gradStep_sub_le hm hM.le hmM hdiff hconv hsmooth hh hh2
  set Pπ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) := ⟨lmcStep f h π, inferInstance⟩
  have hbias := bias_le hp hm hM hdiff hconv hsmooth hh hh2 π hπ
  set ρ := 1 - m * h with hρ
  set b := 182 / 100 * M * h * Real.sqrt (h * p) with hb
  have hb0 : 0 ≤ b := by positivity
  have hstep : ∀ k, wasserstein 2 (ν (k + 1)) π ≤
      ENNReal.ofReal ρ * wasserstein 2 (ν k) π + ENNReal.ofReal b := by
    intro k
    have hνk : ν (k + 1) = ⟨lmcStep f h (ν k), inferInstance⟩ := Subtype.ext (hν k)
    calc wasserstein 2 (ν (k + 1)) π ≤ wasserstein 2 (ν (k + 1)) Pπ + wasserstein 2 Pπ π :=
          wasserstein_triangle (by norm_num) _ _ _
      _ ≤ ENNReal.ofReal ρ * wasserstein 2 (ν k) π + ENNReal.ofReal b := by
          gcongr
          rw [hνk]
          exact wasserstein_lmcStep_le hρ0 hcontr (ν k) π
  have hiter : ∀ K : ℕ, wasserstein 2 (ν K) π ≤
      ENNReal.ofReal (ρ ^ K) * wasserstein 2 (ν 0) π +
        ENNReal.ofReal (b * ∑ j ∈ Finset.range K, ρ ^ j) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      calc wasserstein 2 (ν (K + 1)) π
          ≤ ENNReal.ofReal ρ * wasserstein 2 (ν K) π + ENNReal.ofReal b := hstep K
        _ ≤ ENNReal.ofReal ρ * (ENNReal.ofReal (ρ ^ K) * wasserstein 2 (ν 0) π +
              ENNReal.ofReal (b * ∑ j ∈ Finset.range K, ρ ^ j)) + ENNReal.ofReal b := by
            gcongr
        _ = ENNReal.ofReal (ρ ^ (K + 1)) * wasserstein 2 (ν 0) π +
              ENNReal.ofReal (b * ∑ j ∈ Finset.range (K + 1), ρ ^ j) := by
            have hS : 0 ≤ ∑ j ∈ Finset.range K, ρ ^ j :=
              Finset.sum_nonneg fun j _ => pow_nonneg hρ0 j
            rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hρ0, ← pow_succ', add_assoc,
              ← ENNReal.ofReal_mul hρ0, ← ENNReal.ofReal_add (by positivity) hb0, geom_sum_succ]
            congr 2
            ring
  refine (hiter K).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have hgeom := geom_sum_mul_neg ρ K
  have hρK : 0 ≤ ρ ^ K := pow_nonneg hρ0 K
  have h1ρ : 1 - ρ = m * h := by rw [hρ]; ring
  rw [h1ρ] at hgeom
  have hsq : 0 ≤ Real.sqrt (h * p) := Real.sqrt_nonneg _
  have key : b * ∑ j ∈ Finset.range K, ρ ^ j =
      182 / 100 * (M / m) * Real.sqrt (h * p) * ((∑ j ∈ Finset.range K, ρ ^ j) * (m * h)) := by
    rw [hb]; field_simp
  rw [key, hgeom]
  have : 0 ≤ 182 / 100 * (M / m) * Real.sqrt (h * p) := by positivity
  nlinarith

-- `hν0` keeps the source's statement; `wasserstein_lmc_le'` above does without it.
set_option linter.unusedVariables false in
/-- **Wasserstein convergence of Langevin Monte Carlo (Dalalyan).** Let `p ≥ 1` and
`f : ℝ^p → ℝ` be differentiable, `m`-strongly convex and with `M`-Lipschitz gradient, in the form
`f θ - f θ' - ⟪∇f θ', θ - θ'⟫ ≥ (m / 2) ‖θ - θ'‖²` and `‖∇f θ - ∇f θ'‖ ≤ M ‖θ - θ'‖`
(`m, M > 0`), and let `π` be the probability measure with density `e^{-f} / ∫ e^{-f}`. Let
`0 < h ≤ 2 / (m + M)` and let `ν k` be the law of the `k`-th Langevin Monte Carlo iterate
`ϑ (k + 1) = ϑ k - h ∇f(ϑ k) + √(2h) ξ (k + 1)` started from a law `ν 0` with finite second
moment. Then for every `K`,
`W₂(ν K, π) ≤ (1 - m h)^K W₂(ν 0, π) + 1.82 (M / m) (h p)^{1/2}`.

Source: A. S. Dalalyan, *Further and stronger analogy between sampling and optimization: Langevin
Monte Carlo and gradient descent*, arXiv:1704.04752v2 (corrected arXiv version of the COLT 2017
paper), Theorem 1(a), under condition (1) and the update rule (2). The finite second moment of
`ν 0` (implicit in the source, where `W₂(ν₀, π)` is finite) excludes the indeterminate `0 · ∞` of
extended arithmetic when `m h = 1`. -/
@[nolint unusedArguments]
theorem wasserstein_lmc_le {p : ℕ} (hp : 0 < p) {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {m M h : ℝ} (hm : 0 < m) (hM : 0 < M) (hdiff : Differentiable ℝ f)
    (hconv : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      m / 2 * ‖θ - θ'‖ ^ 2 ≤ f θ - f θ' - inner ℝ (gradient f θ') (θ - θ'))
    (hsmooth : ∀ θ θ' : EuclideanSpace ℝ (Fin p),
      ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (hh : 0 < h) (hh2 : h ≤ 2 / (m + M))
    (π : ProbabilityMeasure (EuclideanSpace ℝ (Fin p)))
    (hπ : (π : Measure (EuclideanSpace ℝ (Fin p))) = volume.withDensity
      (fun θ => ENNReal.ofReal (Real.exp (-f θ) / ∫ u, Real.exp (-f u))))
    (ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin p)))
    (hν0 : ∫⁻ θ, ‖θ‖ₑ ^ 2 ∂(ν 0 : Measure (EuclideanSpace ℝ (Fin p))) < ∞)
    (hν : ∀ k, (ν (k + 1) : Measure (EuclideanSpace ℝ (Fin p))) = lmcStep f h (ν k))
    (K : ℕ) :
    wasserstein 2 (ν K) π ≤
      ENNReal.ofReal ((1 - m * h) ^ K) * wasserstein 2 (ν 0) π +
        ENNReal.ofReal (182 / 100 * (M / m) * Real.sqrt (h * p)) :=
  wasserstein_lmc_le' hp hm hM hdiff hconv hsmooth hh hh2 π hπ ν hν K

end MathlibExt.Probability.LangevinMonteCarloWanted
