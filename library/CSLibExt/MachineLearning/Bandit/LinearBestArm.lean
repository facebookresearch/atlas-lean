/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.StoppedChangeOfMeasure
public import MathlibExt.LinearAlgebra.Matrix.KieferWolfowitz
public import MathlibExt.InformationTheory.ScalarGaussianKL
public import Mathlib.Probability.Moments.SubGaussian
import MathlibExt.InformationTheory.BinaryTestingSeparation
import MathlibExt.LinearAlgebra.Matrix.MatchedSNRQuotient

/-!
# Best-arm identification in linear bandits

Each arm $b$ of a linear bandit has a known vector $x_b \in \mathbb{R}^d$, and its samples have
mean $x_b \cdot \theta$ for an unknown parameter $\theta \in \mathbb{R}^d$. To find the arm of
largest mean with probability $1 - \delta$, every method needs, for Gaussian samples, an expected
number of samples of order $\log(1/\delta)$ times the complexity $\min_w \max_a
(x_{a^*} - x_a)^\top M(w)^{-1} (x_{a^*} - x_a) / \Delta_a^2$, where $M(w) = \sum_b w_b x_b x_b^\top$
and $\Delta_a$ is the gap of arm $a$. Conversely, sampling the arms in fixed proportions whose
prediction variances $x_a^\top M(w)^{-1} x_a$ are at most $g$, of order
$g \log(K/\delta)/\Delta^2$ times in all, lets the least-squares estimate find the best arm.

## Main statements

* `ofReal_le_lintegral_of_correct`: the lower bound for every method that finds the best arm with
  probability $1 - \delta$ on every parameter with a unique best arm.
* `one_sub_le_measureReal_of_design`: the probability that sampling according to a fixed design
  and taking the arm of largest estimated mean finds the best arm.

## References

* [T. Fiez, L. Jain, K. Jamieson and L. Ratliff, *Sequential experimental design for transductive
  linear bandits* (Theorem 1, p. 3, and Appendix C, pp. 17–18)][fiez2019sequential] (read)
* [M. Soare, A. Lazaric and R. Munos, *Best-arm identification in linear bandits* (Sections 3
  and 4, pp. 3–5, and Appendix B, pp. 10–12)][soare2014best] (read)
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Cslib.MachineLearning.Bandit.LinearBestArm

variable {K d : ℕ}

/-! ### Weighted sums of outer products -/

-- The matrix `Σ c_a x_a x_aᵀ` applied to a vector.
private theorem sum_outer_mulVec (x : Fin K → Fin d → ℝ) (c : Fin K → ℝ) (u : Fin d → ℝ) :
    (∑ a, c a • vecMulVec (x a) (x a)) *ᵥ u = ∑ a, (c a * (x a ⬝ᵥ u)) • x a := by
  rw [sum_mulVec]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_mulVec, vecMulVec_mulVec]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

-- The bilinear form of `Σ c_a x_a x_aᵀ`.
private theorem dotProduct_sum_outer_mulVec (x : Fin K → Fin d → ℝ) (c : Fin K → ℝ)
    (u v : Fin d → ℝ) :
    u ⬝ᵥ (∑ a, c a • vecMulVec (x a) (x a)) *ᵥ v = ∑ a, c a * (x a ⬝ᵥ u) * (x a ⬝ᵥ v) := by
  rw [sum_outer_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm u]
  ring

-- The matrix `Σ c_a x_a x_aᵀ` is symmetric.
private theorem sum_outer_transpose (x : Fin K → Fin d → ℝ) (c : Fin K → ℝ) :
    (∑ a, c a • vecMulVec (x a) (x a))ᵀ = ∑ a, c a • vecMulVec (x a) (x a) := by
  rw [transpose_sum]
  simp [transpose_smul, transpose_vecMulVec]

/-! ### Comparison of inverses -/

-- An invertible `Σ w_a x_a x_aᵀ` with `w ≥ 0` is positive definite.
private theorem posDef_sum_outer (x : Fin K → Fin d → ℝ) {w : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hM : IsUnit (∑ a, w a • vecMulVec (x a) (x a))) :
    (∑ a, w a • vecMulVec (x a) (x a)).PosDef := by
  set M := ∑ a, w a • vecMulVec (x a) (x a) with hMdef
  have hQM : ∀ v, v ⬝ᵥ M *ᵥ v = ∑ a, w a * (x a ⬝ᵥ v) ^ 2 := fun v ↦ by
    rw [hMdef, dotProduct_sum_outer_mulVec]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun v hv ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact sum_outer_transpose x w
  rw [star_trivial]
  have hle : 0 ≤ v ⬝ᵥ M *ᵥ v := by
    rw [hQM]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw a) (sq_nonneg _)
  refine lt_of_le_of_ne hle fun h0 ↦ hv ?_
  -- `vᵀ M v = 0` forces `M v = 0`
  have hterm : ∀ a, w a * (x a ⬝ᵥ v) = 0 := fun a ↦ by
    rw [hQM] at h0
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ mul_nonneg (hw a)
      (sq_nonneg (x a ⬝ᵥ v)))).1 h0.symm a (Finset.mem_univ a)
    rcases mul_eq_zero.1 h with h | h
    · rw [h, zero_mul]
    · rw [pow_eq_zero_iff two_ne_zero] at h
      rw [h, mul_zero]
  have hMv0 : M *ᵥ v = 0 := by
    rw [hMdef, sum_outer_mulVec]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hterm a, zero_smul]
  exact (mulVec_injective_iff_isUnit.2 hM) (hMv0.trans (mulVec_zero M).symm)

-- If `w ≥ 0`, `M = Σ w_a x_a x_aᵀ` is invertible, `N > 0` and `N w_a ≤ c_a` for every `a`, then
-- `A = Σ c_a x_a x_aᵀ` is positive definite and `yᵀ A⁻¹ y ≤ yᵀ M⁻¹ y / N`.
private theorem inv_quad_le (x : Fin K → Fin d → ℝ) {w c : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hM : IsUnit (∑ a, w a • vecMulVec (x a) (x a))) {N : ℝ} (hN : 0 < N)
    (hc : ∀ a, N * w a ≤ c a) (y : Fin d → ℝ) :
    (∑ a, c a • vecMulVec (x a) (x a)).PosDef ∧
    y ⬝ᵥ (∑ a, c a • vecMulVec (x a) (x a))⁻¹ *ᵥ y ≤
      y ⬝ᵥ (∑ a, w a • vecMulVec (x a) (x a))⁻¹ *ᵥ y / N := by
  have hMpd := posDef_sum_outer x hw hM
  set M := ∑ a, w a • vecMulVec (x a) (x a) with hMdef
  set A := ∑ a, c a • vecMulVec (x a) (x a) with hAdef
  have hQAM : ∀ v, N * (v ⬝ᵥ M *ᵥ v) ≤ v ⬝ᵥ A *ᵥ v := fun v ↦ by
    rw [hMdef, hAdef, dotProduct_sum_outer_mulVec, dotProduct_sum_outer_mulVec, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ by
      rw [show N * (w a * (x a ⬝ᵥ v) * (x a ⬝ᵥ v)) = N * w a * (x a ⬝ᵥ v) ^ 2 by ring,
        show c a * (x a ⬝ᵥ v) * (x a ⬝ᵥ v) = c a * (x a ⬝ᵥ v) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (hc a) (sq_nonneg _)
  have hApd : A.PosDef := by
    refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun v hv ↦ ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact sum_outer_transpose x c
    rw [star_trivial]
    have := hMpd.dotProduct_mulVec_pos hv
    rw [star_trivial] at this
    exact lt_of_lt_of_le (mul_pos hN this) (hQAM v)
  refine ⟨hApd, ?_⟩
  set u := A⁻¹ *ᵥ y with hudef
  have hy : A *ᵥ u = y := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hApd.isUnit), one_mulVec]
  have e1 : y ⬝ᵥ u = u ⬝ᵥ A *ᵥ u := by rw [hy, dotProduct_comm]
  have hcs :=
    MathlibExt.LinearAlgebra.Matrix.MatchedSNRQuotient.sq_dotProduct_le_inv_quadForm_mul_quadForm
      M hMpd y u
  rw [dotProduct_comm u y] at hcs
  set q := y ⬝ᵥ u with hq
  have hMu : u ⬝ᵥ M *ᵥ u ≤ q / N := by
    rw [le_div_iff₀ hN, e1, mul_comm]
    exact hQAM u
  have hzz : 0 ≤ y ⬝ᵥ M⁻¹ *ᵥ y := by
    have := hMpd.inv.posSemidef.dotProduct_mulVec_nonneg y
    rwa [star_trivial] at this
  rw [le_div_iff₀ hN]
  rcases (show 0 ≤ q from e1 ▸ (hApd.posSemidef.dotProduct_mulVec_nonneg u).trans_eq
    (by rw [star_trivial])).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact hzz
  · have h2 : q ^ 2 ≤ (y ⬝ᵥ M⁻¹ *ᵥ y) * (q / N) :=
      hcs.trans (mul_le_mul_of_nonneg_left hMu hzz)
    rw [mul_div_assoc', le_div_iff₀ hN, sq] at h2
    nlinarith

-- For a matrix `B` with `vᵀ B v ≥ 0` for every `v` and `Bᵀ = B`,
-- `(x - x')ᵀ B (x - x') ≤ 2 xᵀ B x + 2 x'ᵀ B x'`.
private theorem quad_sub_le {B : Matrix (Fin d) (Fin d) ℝ} (hB : Bᵀ = B)
    (hpos : ∀ v, 0 ≤ v ⬝ᵥ B *ᵥ v) (u v : Fin d → ℝ) :
    (u - v) ⬝ᵥ B *ᵥ (u - v) ≤ 2 * (u ⬝ᵥ B *ᵥ u) + 2 * (v ⬝ᵥ B *ᵥ v) := by
  have h := hpos (u + v)
  have hc : u ⬝ᵥ B *ᵥ v = v ⬝ᵥ B *ᵥ u := IsSymm.dotProduct_mulVec_comm hB
  simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct] at h ⊢
  linarith

/-! ### The lower bound -/

-- The relative entropy of the Bernoulli law of mean `δ` to that of mean `1 - δ`.
private theorem binaryRelativeEntropy_symm_eq {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    MathlibExt.InformationTheory.binaryRelativeEntropy (⟨δ, hδ.le, by linarith⟩ : unitInterval)
      (unitInterval.symm ⟨δ, hδ.le, by linarith⟩) =
      ENNReal.ofReal ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) := by
  rw [MathlibExt.InformationTheory.binaryRelativeEntropy_eq_ofReal]
  · congr 1
    change δ * Real.log (δ / (1 - δ)) + (1 - δ) * Real.log ((1 - δ) / (1 - (1 - δ))) = _
    rw [sub_sub_cancel, Real.log_div hδ.ne' (by linarith), Real.log_div (by linarith) hδ.ne']
    ring
  · intro h
    have := congrArg Subtype.val h
    simp at this
    linarith
  · intro h
    have := congrArg Subtype.val h
    simp at this
    linarith

-- The change of measure between two parameters with different unique best arms.
private theorem ofReal_le_sum_sq [NeZero K] {x : Fin K → Fin d → ℝ}
    (ν : (Fin d → ℝ) → StochasticBandit K) (hν : ∀ θ b, (ν θ).law b = gaussianReal (x b ⬝ᵥ θ) 1)
    (π : Policy K) {τ : Trajectory K → WithTop ℕ}
    (hτ : IsStoppingTime (observationFiltration K) τ) {rec : Trajectory K → Fin K}
    (hrec : Measurable[hτ.measurableSpace] rec) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hcorrect : ∀ θ a, (∀ b ≠ a, x b ⬝ᵥ θ < x a ⬝ᵥ θ) →
      (∀ᵐ ω ∂trajectoryLaw (ν θ) π, τ ω ≠ ⊤) ∧
        (trajectoryLaw (ν θ) π).real {ω | rec ω ≠ a} ≤ δ)
    {θ θ' : Fin d → ℝ} {a₀ a' : Fin K} (ha₀ : ∀ b ≠ a₀, x b ⬝ᵥ θ < x a₀ ⬝ᵥ θ)
    (ha' : ∀ b ≠ a', x b ⬝ᵥ θ' < x a' ⬝ᵥ θ') (hne : a' ≠ a₀) :
    ENNReal.ofReal ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) ≤
      ∑ b, (∫⁻ ω, stoppedPullCount τ b ω ∂trajectoryLaw (ν θ) π) *
        ENNReal.ofReal ((x b ⬝ᵥ (θ - θ')) ^ 2 / 2) := by
  set P := trajectoryLaw (ν θ) π
  set Q := trajectoryLaw (ν θ') π
  set E := {ω | rec ω ≠ a₀}
  have mE : MeasurableSet[hτ.measurableSpace] E := (hrec (measurableSet_singleton a₀)).compl
  have hP : P.real E ≤ δ := (hcorrect θ a₀ ha₀).2
  have hQ : 1 - δ ≤ Q.real E := by
    have me : MeasurableSet {ω | rec ω = a'} :=
      hτ.measurableSpace_le _ (hrec (measurableSet_singleton a'))
    have e : Q.real {ω | rec ω = a'}ᶜ ≤ δ := (hcorrect θ' a' ha').2
    rw [measureReal_compl me, probReal_univ] at e
    have sub : {ω | rec ω = a'} ⊆ E := fun ω hω h ↦ hne (hω.symm.trans h)
    have := measureReal_mono (μ := Q) sub
    linarith
  set δu : unitInterval := ⟨δ, hδ.le, by linarith⟩
  have hsep := MathlibExt.InformationTheory.binaryRelativeEntropy_le_of_separated (δ := δu) hδ
    (by simpa using hδ2) (p := ⟨P.real E, by simp⟩) (q := ⟨Q.real E, by simp⟩) hP
    (by change 1 - δ ≤ Q.real E; exact hQ)
  have hcm := binaryRelativeEntropy_le_stoppedPullCount (ν θ) (ν θ') π hτ (hcorrect θ a₀ ha₀).1
    (hcorrect θ' a' ha').1 mE
  rw [← binaryRelativeEntropy_symm_eq hδ hδ2]
  refine hsep.trans (hcm.trans (le_of_eq (Finset.sum_congr rfl fun b _ ↦ ?_)))
  rw [hν, hν, MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal_same_variance _ _ _
    one_pos, dotProduct_sub]
  norm_num
  rfl

-- Moving a parameter along the arm of largest norm among its best arms makes that arm the unique
-- best arm, when the arm vectors are distinct.
private theorem exists_eventually_unique_best [NeZero K] {x : Fin K → Fin d → ℝ}
    (hx : Function.Injective x) (θ : Fin d → ℝ) :
    ∃ b', (∀ c, x c ⬝ᵥ θ ≤ x b' ⬝ᵥ θ) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c, c ≠ b' → x c ⬝ᵥ (θ + t • x b') < x b' ⬝ᵥ (θ + t • x b') := by
  classical
  obtain ⟨m₀, -, hm₀⟩ := Finset.exists_max_image univ (fun c ↦ x c ⬝ᵥ θ) univ_nonempty
  set B := univ.filter fun c ↦ x c ⬝ᵥ θ = x m₀ ⬝ᵥ θ with hBdef
  have hB : B.Nonempty := ⟨m₀, by simp [B]⟩
  obtain ⟨b', hb'B, hb'max⟩ := Finset.exists_max_image B (fun c ↦ x c ⬝ᵥ x c) hB
  have hb'eq : x b' ⬝ᵥ θ = x m₀ ⬝ᵥ θ := (Finset.mem_filter.1 hb'B).2
  refine ⟨b', fun c ↦ hb'eq ▸ hm₀ c (mem_univ c), ?_⟩
  have hlin : ∀ e : Fin K, ∀ t : ℝ,
      x e ⬝ᵥ (θ + t • x b') = x e ⬝ᵥ θ + t * (x e ⬝ᵥ x b') := fun e t ↦ by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [Filter.eventually_all]
  intro c
  by_cases hcb : c = b'
  · exact Filter.Eventually.of_forall fun t h ↦ absurd hcb h
  by_cases hc : c ∈ B
  · have hcb' : x c - x b' ≠ 0 := fun h ↦ hcb (hx (sub_eq_zero.1 h))
    have hpos : 0 < (x c - x b') ⬝ᵥ (x c - x b') := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) fun h ↦ hcb' ?_
      exact dotProduct_self_eq_zero.1 h.symm
    have hnorm : x c ⬝ᵥ x c ≤ x b' ⬝ᵥ x b' := hb'max c hc
    have hexp : (x c - x b') ⬝ᵥ (x c - x b') =
        x c ⬝ᵥ x c - 2 * (x c ⬝ᵥ x b') + x b' ⬝ᵥ x b' := by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (x b') (x c)]
      ring
    have hlt : x c ⬝ᵥ x b' < x b' ⬝ᵥ x b' := by linarith
    have hceq : x c ⬝ᵥ θ = x m₀ ⬝ᵥ θ := (Finset.mem_filter.1 hc).2
    filter_upwards [self_mem_nhdsWithin] with t ht _
    rw [hlin, hlin, hceq, hb'eq]
    have ht' : (0 : ℝ) < t := ht
    nlinarith
  · have hlt : x c ⬝ᵥ θ < x b' ⬝ᵥ θ := by
      rw [hb'eq]
      exact lt_of_le_of_ne (hm₀ c (mem_univ c)) fun h ↦ hc (Finset.mem_filter.2 ⟨mem_univ c, h⟩)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), x c ⬝ᵥ (θ + t • x b') < x b' ⬝ᵥ (θ + t • x b') := by
      simp only [hlin]
      refine ContinuousAt.eventually_lt ?_ ?_ (by simpa using hlt)
      · exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
      · exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    exact (hev.filter_mono nhdsWithin_le_nhds).mono fun t ht _ ↦ ht

/-- **Finding the best of several linear Gaussian arms needs many samples.** Let
$x_1, \dots, x_K \in \mathbb{R}^d$ be arm vectors. For a parameter $\theta \in \mathbb{R}^d$, a
sample of arm $b$ is Gaussian with mean $x_b \cdot \theta$ and variance $1$, independent of
everything else. A method chooses an arm in each round, possibly at random, from the earlier choices
and observations; it stops at a stopping time $\tau$ of the observations and recommends an arm, a
function of the observations up to $\tau$. Let $T_b$ be the number of samples of arm $b$ before
$\tau$, let $0 < \delta < 1/2$, and let
$\mathrm{kl}(\delta, 1 - \delta) = (1 - 2\delta)\log((1 - \delta)/\delta)$, the relative entropy of
the Bernoulli law of mean $\delta$ to that of mean $1 - \delta$. Suppose that for every parameter
with a unique arm of largest mean, the method stops almost surely and recommends another arm with
probability at most $\delta$. Fix such a parameter $\theta$ with best arm $a^*$, and for $a \ne a^*$
put $y_a = x_{a^*} - x_a$ and $\Delta_a = y_a \cdot \theta > 0$.

1. For every parameter $\theta'$ with a unique best arm other than $a^*$,
   $\mathrm{kl}(\delta, 1 - \delta) \le \frac{1}{2} \sum_b \mathbb{E}_\theta[T_b]
   (x_b \cdot (\theta - \theta'))^2$.
2. If the arm vectors are distinct and every $\mathbb{E}_\theta[T_b]$ is finite, then for every
   $a \ne a^*$ and every $v \in \mathbb{R}^d$,
   $2\,\mathrm{kl}(\delta, 1 - \delta) (y_a \cdot v)^2 \le
   \Delta_a^2 \sum_b \mathbb{E}_\theta[T_b] (x_b \cdot v)^2$.
3. Under the same assumptions, let $w_b = \mathbb{E}_\theta[T_b] / \mathbb{E}_\theta[\tau]$ (and
   $w = 0$ if $\mathbb{E}_\theta[\tau] = 0$) and $M(w) = \sum_b w_b x_b x_b^\top$, whose
   inverse is taken to be $0$ if $M(w)$ is singular. Then for every $a \ne a^*$,
   $\mathbb{E}_\theta[\tau] \ge 2\,\mathrm{kl}(\delta, 1 - \delta)\,
   y_a^\top M(w)^{-1} y_a / \Delta_a^2$.

Source: [T. Fiez, L. Jain, K. Jamieson and L. Ratliff, *Sequential experimental design for
transductive linear bandits* (Theorem 1, p. 3, and Appendix C, pp. 17–18)][fiez2019sequential]
(read: Section 2 and Appendix C of arXiv:1906.08399v1), for arms to be sampled and arms to be
compared in two sets, which are the same here, with sub-Gaussian noise in the model and Gaussian
noise in the bound, the factor $\log(1/(2.4\delta))$ in place of
$2\,\mathrm{kl}(\delta, 1 - \delta)$ and correctness required at every parameter. There the
comparison is made at parameters whose best arm need not be unique (p. 18); here such parameters are
reached as limits of parameters with a unique best arm, which needs distinct arm vectors. The
minimum over the proportions $w$ of $\max_{a \ne a^*} y_a^\top M(w)^{-1} y_a / \Delta_a^2$ is the
complexity of [M. Soare, A. Lazaric and R. Munos, *Best-arm identification in linear bandits*
(Section 3, equation (6), p. 4)][soare2014best] (read: arXiv:1409.6110v2). Derived here: the three
items, by a change of measure at the stopping time. -/
theorem ofReal_le_lintegral_of_correct [NeZero K] {x : Fin K → Fin d → ℝ}
    (ν : (Fin d → ℝ) → StochasticBandit K) (hν : ∀ θ b, (ν θ).law b = gaussianReal (x b ⬝ᵥ θ) 1)
    (π : Policy K) {τ : Trajectory K → WithTop ℕ}
    (hτ : IsStoppingTime (observationFiltration K) τ) {rec : Trajectory K → Fin K}
    (hrec : Measurable[hτ.measurableSpace] rec) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hcorrect : ∀ θ a, (∀ b ≠ a, x b ⬝ᵥ θ < x a ⬝ᵥ θ) →
      (∀ᵐ ω ∂trajectoryLaw (ν θ) π, τ ω ≠ ⊤) ∧
        (trajectoryLaw (ν θ) π).real {ω | rec ω ≠ a} ≤ δ)
    {θ : Fin d → ℝ} {a₀ : Fin K} (ha₀ : ∀ b ≠ a₀, x b ⬝ᵥ θ < x a₀ ⬝ᵥ θ) :
    (∀ θ' a', a' ≠ a₀ → (∀ b ≠ a', x b ⬝ᵥ θ' < x a' ⬝ᵥ θ') →
      ENNReal.ofReal ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) ≤
        ∑ b, (∫⁻ ω, stoppedPullCount τ b ω ∂trajectoryLaw (ν θ) π) *
          ENNReal.ofReal ((x b ⬝ᵥ (θ - θ')) ^ 2 / 2)) ∧
    (Function.Injective x → (∀ b, ∫⁻ ω, stoppedPullCount τ b ω ∂trajectoryLaw (ν θ) π ≠ ∞) →
      ∀ a ≠ a₀, ∀ v, 2 * ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) * ((x a₀ - x a) ⬝ᵥ v) ^ 2 ≤
        ((x a₀ - x a) ⬝ᵥ θ) ^ 2 * ∑ b,
          (∫⁻ ω, stoppedPullCount τ b ω ∂trajectoryLaw (ν θ) π).toReal * (x b ⬝ᵥ v) ^ 2) ∧
    (Function.Injective x → (∀ b, ∫⁻ ω, stoppedPullCount τ b ω ∂trajectoryLaw (ν θ) π ≠ ∞) →
      ∀ a ≠ a₀, ENNReal.ofReal (2 * ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) *
        ((x a₀ - x a) ⬝ᵥ (OptimalDesign.informationMatrix x fun b ↦
          (∫⁻ ω, stoppedPullCount τ b ω ∂trajectoryLaw (ν θ) π).toReal /
            (∫⁻ ω, ENat.toENNReal (τ ω) ∂trajectoryLaw (ν θ) π).toReal)⁻¹ *ᵥ (x a₀ - x a)) /
        ((x a₀ - x a) ⬝ᵥ θ) ^ 2) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂trajectoryLaw (ν θ) π) := by
  set kl := (1 - 2 * δ) * Real.log ((1 - δ) / δ) with hkl
  have hkl0 : 0 ≤ kl := mul_nonneg (by linarith) (Real.log_nonneg (by
    rw [le_div_iff₀ hδ]; linarith))
  have h1 : ∀ θ' a', a' ≠ a₀ → (∀ b ≠ a', x b ⬝ᵥ θ' < x a' ⬝ᵥ θ') →
      ENNReal.ofReal kl ≤ ∑ b, (∫⁻ ω, stoppedPullCount τ b ω ∂trajectoryLaw (ν θ) π) *
        ENNReal.ofReal ((x b ⬝ᵥ (θ - θ')) ^ 2 / 2) := fun θ' a' hne ha' ↦
    ofReal_le_sum_sq ν hν π hτ hrec hδ hδ2 hcorrect ha₀ ha' hne
  have h2 : Function.Injective x →
      (∀ b, ∫⁻ ω, stoppedPullCount τ b ω ∂trajectoryLaw (ν θ) π ≠ ∞) →
      ∀ a ≠ a₀, ∀ v, 2 * kl * ((x a₀ - x a) ⬝ᵥ v) ^ 2 ≤ ((x a₀ - x a) ⬝ᵥ θ) ^ 2 *
        ∑ b, (∫⁻ ω, stoppedPullCount τ b ω ∂trajectoryLaw (ν θ) π).toReal * (x b ⬝ᵥ v) ^ 2 := by
    intro hinj hfinT a ha
    set E : Fin K → ℝ := fun b ↦ (∫⁻ ω, stoppedPullCount τ b ω ∂trajectoryLaw (ν θ) π).toReal
      with hEdef
    have hE0 : ∀ b, 0 ≤ E b := fun b ↦ ENNReal.toReal_nonneg
    set y := x a₀ - x a with hy
    have hΔ : 0 < y ⬝ᵥ θ := by rw [hy, sub_dotProduct]; linarith [ha₀ a ha]
    -- the change of measure in real numbers
    have h1r : ∀ θ' a', a' ≠ a₀ → (∀ b ≠ a', x b ⬝ᵥ θ' < x a' ⬝ᵥ θ') →
        kl ≤ ∑ b, E b * ((x b ⬝ᵥ (θ - θ')) ^ 2 / 2) := by
      intro θ' a' hne ha'
      have h := h1 θ' a' hne ha'
      have e : ∑ b, (∫⁻ ω, stoppedPullCount τ b ω ∂trajectoryLaw (ν θ) π) *
          ENNReal.ofReal ((x b ⬝ᵥ (θ - θ')) ^ 2 / 2) =
          ENNReal.ofReal (∑ b, E b * ((x b ⬝ᵥ (θ - θ')) ^ 2 / 2)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦ mul_nonneg (hE0 b) (by positivity)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [ENNReal.ofReal_mul (hE0 b), hEdef, ENNReal.ofReal_toReal (hfinT b)]
      rw [e] at h
      exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun b _ ↦
        mul_nonneg (hE0 b) (by positivity))).1 h
    intro v
    -- reduce to `y ⬝ v > 0`
    wlog hv : 0 < y ⬝ᵥ v generalizing v
    · rcases (not_lt.1 hv).lt_or_eq with h | h
      · have := this (-v) (by rw [dotProduct_neg]; linarith)
        simpa only [dotProduct_neg, neg_sq] using this
      · rw [h, sq, mul_zero, mul_zero]
        exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun b _ ↦
          mul_nonneg (hE0 b) (sq_nonneg _))
    set c := y ⬝ᵥ v with hc
    set Q := ∑ b, E b * (x b ⬝ᵥ v) ^ 2 with hQ
    -- every point of the ray beyond the boundary gives a bound
    have hs : ∀ s, y ⬝ᵥ θ / c < s → kl ≤ s ^ 2 * Q / 2 := by
      intro s hs
      set θs := θ - s • v with hθs
      have hyθs : y ⬝ᵥ θs < 0 := by
        rw [hθs, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have : y ⬝ᵥ θ < s * c := by rwa [div_lt_iff₀ hv] at hs
        linarith
      obtain ⟨b', hb'best, hev⟩ := exists_eventually_unique_best hinj θs
      have hb'ne : b' ≠ a₀ := by
        intro h
        have := hb'best a
        rw [h] at this
        rw [hy, sub_dotProduct] at hyθs
        linarith
      have hcont : Continuous fun t : ℝ ↦ ∑ b, E b * ((x b ⬝ᵥ (θ - (θs + t • x b'))) ^ 2 / 2) := by
        have e : (fun t : ℝ ↦ ∑ b, E b * ((x b ⬝ᵥ (θ - (θs + t • x b'))) ^ 2 / 2)) =
            fun t ↦ ∑ b, E b * ((x b ⬝ᵥ (θ - θs) - t * (x b ⬝ᵥ x b')) ^ 2 / 2) := by
          funext t
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [sub_add_eq_sub_sub, dotProduct_sub (x b) (θ - θs), dotProduct_smul, smul_eq_mul]
        rw [e]
        fun_prop
      have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hle := ge_of_tendsto hlim (hev.mono fun t ht ↦ h1r _ b' hb'ne ht)
      calc kl ≤ _ := hle
        _ = s ^ 2 * Q / 2 := by
          simp only [zero_smul, add_zero, hθs, sub_sub_cancel, dotProduct_smul, smul_eq_mul, hQ,
            Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
    have hlim2 : Filter.Tendsto (fun s : ℝ ↦ s ^ 2 * Q / 2) (𝓝[>] (y ⬝ᵥ θ / c))
        (𝓝 ((y ⬝ᵥ θ / c) ^ 2 * Q / 2)) :=
      (((continuous_pow 2).mul continuous_const).div_const 2).tendsto _ |>.mono_left
        nhdsWithin_le_nhds
    have h0 := ge_of_tendsto hlim2 (eventually_nhdsWithin_of_forall fun s h ↦ hs s h)
    have e : (y ⬝ᵥ θ / c) ^ 2 * Q / 2 * (2 * c ^ 2) = (y ⬝ᵥ θ) ^ 2 * Q := by
      field_simp
    calc 2 * kl * c ^ 2 = kl * (2 * c ^ 2) := by ring
      _ ≤ (y ⬝ᵥ θ / c) ^ 2 * Q / 2 * (2 * c ^ 2) :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
      _ = (y ⬝ᵥ θ) ^ 2 * Q := e
  refine ⟨h1, h2, ?_⟩
  intro hinj hfinT a ha
  set T := ∫⁻ ω, ENat.toENNReal (τ ω) ∂trajectoryLaw (ν θ) π with hT
  set E : Fin K → ℝ := fun b ↦ (∫⁻ ω, stoppedPullCount τ b ω ∂trajectoryLaw (ν θ) π).toReal
    with hEdef
  set w : Fin K → ℝ := fun b ↦ E b / T.toReal with hw
  set M := OptimalDesign.informationMatrix x w with hM
  set y := x a₀ - x a with hy
  have hΔ : 0 < y ⬝ᵥ θ := by rw [hy, sub_dotProduct]; linarith [ha₀ a ha]
  by_cases hTtop : T = ∞
  · rw [hTtop]
    exact le_top
  by_cases hMu : IsUnit M
  swap
  · rw [nonsing_inv_apply_not_isUnit _ (fun h ↦ hMu ((isUnit_iff_isUnit_det M).2 h)),
      zero_mulVec, dotProduct_zero, mul_zero, zero_div, ENNReal.ofReal_zero]
    exact bot_le
  set u := M⁻¹ *ᵥ y with hu
  have hMu' : M *ᵥ u = y := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det M).1 hMu), one_mulVec]
  have hT0 : 0 < T.toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h ↦ ?_
    have hM0 : M = 0 := by
      rw [hM, OptimalDesign.informationMatrix]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [hw]; simp [← h]
    rw [hM0, zero_mulVec] at hMu'
    rw [← hMu', zero_dotProduct] at hΔ
    exact lt_irrefl _ hΔ
  -- the form of `A = Σ E_b x_b x_bᵀ` at `u` is `T` times that of `M`
  have hQ : ∑ b, E b * (x b ⬝ᵥ u) ^ 2 = T.toReal * (y ⬝ᵥ u) := by
    have h := dotProduct_sum_outer_mulVec x w u u
    rw [show (∑ a, w a • vecMulVec (x a) (x a)) = M from rfl, hMu', dotProduct_comm] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hw]
    field_simp
  have h2u := h2 hinj hfinT a ha u
  rw [hQ] at h2u
  set q := y ⬝ᵥ u with hq
  rw [ENNReal.ofReal_le_iff_le_toReal hTtop]
  rcases le_or_gt q 0 with hq0 | hq0
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) hq0) (sq_nonneg _)) hT0.le
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-! ### The fixed design -/

/-- **Sampling the arms according to a design with small prediction variances finds the best arm.**
Let $x_1, \dots, x_K \in \mathbb{R}^d$ be arm vectors and $\theta \in \mathbb{R}^d$, and let arm
$a^*$ satisfy $(x_{a^*} - x_a) \cdot \theta \ge \Delta > 0$ for every $a \ne a^*$. Let
$w_1, \dots, w_K \ge 0$ be weights such that $M(w) = \sum_a w_a x_a x_a^\top$ is invertible and
$x_a^\top M(w)^{-1} x_a \le g$ for every $a$. Let $0 < \delta < 1$,
$N = 8 g \log(K/\delta) / \Delta^2$, and sample each arm $a$ exactly $n_a = \lceil N w_a \rceil$
times: the $i$-th sample of arm $a$ is $r_{a,i} = x_a \cdot \theta + \eta_{a,i}$, where the noises
$\eta_{a,i}$ are independent and $1$-sub-Gaussian (each has moment generating function at most
$t \mapsto e^{t^2/2}$). Let $A = \sum_a n_a x_a x_a^\top$ and let
$\hat\theta = A^{-1} \sum_a \sum_{i < n_a} r_{a,i} x_a$ be the least-squares estimate. Then
$x_a \cdot \hat\theta < x_{a^*} \cdot \hat\theta$ for every $a \ne a^*$ with probability at least
$1 - \delta (K - 1)/K$, and the total number of samples is at most $N \sum_a w_a$ plus the number of
arms with $w_a > 0$.

If the arm vectors span $\mathbb{R}^d$, some weights with sum $1$ have $g = d$ by the theorem of
Kiefer and Wolfowitz, and the method then uses at most $8 d \log(K/\delta)/\Delta^2$ samples plus
the number of arms in the support of the weights (a consequence that is not part of this statement).

Source: [T. Fiez, L. Jain, K. Jamieson and L. Ratliff, *Sequential experimental design for
transductive linear bandits* (Section 2.2, (2) and (3), pp. 4–5)][fiez2019sequential] (read: Section
2 and Appendix C of arXiv:1906.08399v1), by the argument there: least squares for a fixed
allocation, the tail of a sub-Gaussian variable and a union bound over the arms, for the allocation
that is optimal for $\theta$; and [M. Soare, A. Lazaric and R. Munos, *Best-arm identification in
linear bandits* (Section 4, equation (12) and Theorem 1, p. 5, and the proof of the upper bound of
Lemma 2, p. 10)][soare2014best] (read: arXiv:1409.6110v2), where the design has small prediction
variances, for noise bounded in $[-\sigma, \sigma]$, a design computed incrementally and a stopping
rule that uses the observations; the bound $(x_{a^*} - x_a)^\top M(w)^{-1} (x_{a^*} - x_a) \le 4 g$
is a step of the proof of their Lemma 2. Derived here: the statement for a fixed design with
prediction variances at most $g$ and a known $\Delta$, with the numbers of samples rounded up, and
its constants. -/
theorem one_sub_le_measureReal_of_design {x : Fin K → Fin d → ℝ} {θ : Fin d → ℝ} {a₀ : Fin K}
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ a ≠ a₀, Δ ≤ (x a₀ - x a) ⬝ᵥ θ) {w : Fin K → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hM : IsUnit (OptimalDesign.informationMatrix x w)) {g : ℝ}
    (hg : ∀ a, OptimalDesign.sensitivity x w a ≤ g) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (η : Fin K → ℕ → Ω → ℝ)
    (hind : iIndepFun (fun p : Fin K × ℕ ↦ η p.1 p.2) P)
    (hsub : ∀ a i, HasSubgaussianMGF (η a i) 1 P) :
    1 - δ * (K - 1) / K ≤ P.real {ω | ∀ a ≠ a₀,
      x a ⬝ᵥ ((∑ b, (⌈8 * g * Real.log (K / δ) / Δ ^ 2 * w b⌉₊ : ℝ) • vecMulVec (x b) (x b))⁻¹ *ᵥ
        ∑ b, ∑ i ∈ range ⌈8 * g * Real.log (K / δ) / Δ ^ 2 * w b⌉₊,
          (x b ⬝ᵥ θ + η b i ω) • x b) <
      x a₀ ⬝ᵥ ((∑ b, (⌈8 * g * Real.log (K / δ) / Δ ^ 2 * w b⌉₊ : ℝ) • vecMulVec (x b) (x b))⁻¹ *ᵥ
        ∑ b, ∑ i ∈ range ⌈8 * g * Real.log (K / δ) / Δ ^ 2 * w b⌉₊,
          (x b ⬝ᵥ θ + η b i ω) • x b)} ∧
    ((∑ b, ⌈8 * g * Real.log (K / δ) / Δ ^ 2 * w b⌉₊ : ℕ) : ℝ) ≤
      8 * g * Real.log (K / δ) / Δ ^ 2 * ∑ b, w b + (univ.filter fun b ↦ 0 < w b).card := by
  classical
  have hP := hind.isProbabilityMeasure
  set N := 8 * g * Real.log (K / δ) / Δ ^ 2 with hNdef
  set n : Fin K → ℕ := fun b ↦ ⌈N * w b⌉₊ with hndef
  set M := OptimalDesign.informationMatrix x w with hMdef
  have hM' : M = ∑ a, w a • vecMulVec (x a) (x a) := rfl
  have hMpd : M.PosDef := hM' ▸ posDef_sum_outer x hw (hM' ▸ hM)
  have hMs : M⁻¹ᵀ = M⁻¹ := by
    have := hMpd.inv.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hMpsd : ∀ v, 0 ≤ v ⬝ᵥ M⁻¹ *ᵥ v := fun v ↦ by
    have := hMpd.inv.posSemidef.dotProduct_mulVec_nonneg v
    rwa [star_trivial] at this
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos a₀).ne'
  have hlog : 0 < Real.log (K / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hg0 : 0 ≤ g := (hMpsd (x a₀)).trans (hg a₀)
  have hN0 : 0 ≤ N := by positivity
  -- the number of samples
  have hcount : ((∑ b, n b : ℕ) : ℝ) ≤ N * ∑ b, w b + (univ.filter fun b ↦ 0 < w b).card := by
    rw [Nat.cast_sum, Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rcases (hw b).eq_or_lt with h | h
    · simp [n, ← h]
    · simp only [h, ↓reduceIte, Nat.cast_one, n]
      exact (Nat.ceil_lt_add_one (mul_nonneg hN0 (hw b))).le
  refine ⟨?_, hcount⟩
  -- the error for one arm
  set A := ∑ b, (n b : ℝ) • vecMulVec (x b) (x b) with hAdef
  set θh : Ω → Fin d → ℝ := fun ω ↦ A⁻¹ *ᵥ ∑ b, ∑ i ∈ range (n b), (x b ⬝ᵥ θ + η b i ω) • x b
    with hθh
  have hone : ∀ a ≠ a₀, P.real {ω | (x a₀ - x a) ⬝ᵥ θh ω ≤ 0} ≤ δ / K := by
    intro a ha
    set y := x a₀ - x a with hy
    have hyθ : Δ ≤ y ⬝ᵥ θ := hgap a ha
    have hy0 : y ≠ 0 := fun h ↦ by rw [h, zero_dotProduct] at hyθ; linarith
    have hyM : y ⬝ᵥ M⁻¹ *ᵥ y ≤ 4 * g := by
      have := quad_sub_le hMs hMpsd (x a₀) (x a)
      have h1 := hg a₀
      have h2 := hg a
      simp only [OptimalDesign.sensitivity] at h1 h2
      rw [← hMdef] at h1 h2
      linarith
    have hyMpos : 0 < y ⬝ᵥ M⁻¹ *ᵥ y :=
      MathlibExt.LinearAlgebra.Matrix.MatchedSNRQuotient.inv_quadForm_pos_of_ne_zero M hMpd y hy0
    have hgpos : 0 < g := by linarith
    have hN : 0 < N := by positivity
    obtain ⟨hApd, hqle⟩ := inv_quad_le x hw (hM' ▸ hM) hN
      (c := fun b ↦ (n b : ℝ)) (fun b ↦ Nat.le_ceil _) y
    rw [← hM', ← hAdef] at hqle
    rw [← hAdef] at hApd
    have hA := hApd.isUnit
    have hAs : Aᵀ = A := sum_outer_transpose x _
    set u := A⁻¹ *ᵥ y with hudef
    have hAu : A *ᵥ u = y := by
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hA), one_mulVec]
    set q := y ⬝ᵥ u with hqdef
    have hqpos : 0 < q :=
      MathlibExt.LinearAlgebra.Matrix.MatchedSNRQuotient.inv_quadForm_pos_of_ne_zero A hApd y hy0
    have hAis : A⁻¹ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAs]
    -- the estimate is `θ` plus a linear function of the noise
    set S : Ω → Fin d → ℝ := fun ω ↦ ∑ b, ∑ i ∈ range (n b), η b i ω • x b with hSdef
    have hθS : ∀ ω, θh ω = θ + A⁻¹ *ᵥ S ω := by
      intro ω
      have hsplit : ∑ b, ∑ i ∈ range (n b), (x b ⬝ᵥ θ + η b i ω) • x b = A *ᵥ θ + S ω := by
        rw [hAdef, sum_outer_mulVec, hSdef, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [add_smul, Finset.sum_add_distrib, Finset.sum_const, card_range]
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rw [hθh]
      simp only
      rw [hsplit, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).1 hA),
        one_mulVec]
    have hyθh : ∀ ω, y ⬝ᵥ θh ω = y ⬝ᵥ θ + ∑ b, ∑ i ∈ range (n b), η b i ω * (u ⬝ᵥ x b) := by
      intro ω
      rw [hθS, dotProduct_add, IsSymm.dotProduct_mulVec_comm hAis, ← hudef, dotProduct_comm, hSdef,
        sum_dotProduct]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [sum_dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
    -- the pairs of an arm and a sample index
    set m := univ.sup n
    set r : Finset (Fin K × ℕ) := (univ ×ˢ range m).filter fun p ↦ p.2 < n p.1 with hrdef
    have hr : ∀ p : Fin K × ℕ, p ∈ r ↔ p.1 ∈ univ ∧ p.2 ∈ range (n p.1) := fun p ↦ by
      simp only [hrdef, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
        true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h (Finset.le_sup (f := n)
        (Finset.mem_univ p.1)), h⟩⟩
    set X : Fin K × ℕ → Ω → ℝ := fun p ω ↦ -(u ⬝ᵥ x p.1) * η p.1 p.2 ω with hXdef
    have hXind : iIndepFun X P :=
      hind.comp (fun p t ↦ -(u ⬝ᵥ x p.1) * t) (fun p ↦ measurable_const.mul measurable_id)
    set c : Fin K × ℕ → NNReal := fun p ↦ ⟨(u ⬝ᵥ x p.1) ^ 2, sq_nonneg _⟩ with hcdef
    have hXsub : ∀ p ∈ r, HasSubgaussianMGF (X p) (c p) P := fun p _ ↦ by
      have h := (hsub p.1 p.2).const_mul (-(u ⬝ᵥ x p.1))
      convert h using 1
      exact NNReal.eq (by simp only [hcdef, neg_sq]; exact congrArg _ (mul_one _).symm)
    have hsumc : ((∑ p ∈ r, c p : NNReal) : ℝ) = q := by
      rw [NNReal.coe_sum, Finset.sum_finset_product' r univ (fun b ↦ range (n b)) hr
        (f := fun b i ↦ ((c (b, i) : NNReal) : ℝ))]
      rw [hqdef, ← hAu, dotProduct_comm, hAdef, dotProduct_sum_outer_mulVec]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hcb : ∀ i, ((c (b, i) : NNReal) : ℝ) = (u ⬝ᵥ x b) ^ 2 := fun i ↦ by
        rfl
      simp only [hcb, Finset.sum_const, card_range, nsmul_eq_mul]
      rw [dotProduct_comm u]
      ring
    have hsub_set : {ω | y ⬝ᵥ θh ω ≤ 0} ⊆ {ω | Δ ≤ ∑ p ∈ r, X p ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hyθh] at hω
      rw [Finset.sum_finset_product' r univ (fun b ↦ range (n b)) hr (f := fun b i ↦ X (b, i) ω)]
      simp only [hXdef, neg_mul, Finset.sum_neg_distrib]
      have : ∑ b, ∑ i ∈ range (n b), u ⬝ᵥ x b * η b i ω =
          ∑ b, ∑ i ∈ range (n b), η b i ω * (u ⬝ᵥ x b) :=
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [this]
      linarith
    have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hXind (s := r) hXsub
      (ε := Δ) hΔ.le
    rw [hsumc] at htail
    have hqN : q ≤ 4 * g / N := by
      calc q ≤ y ⬝ᵥ M⁻¹ *ᵥ y / N := hqle
        _ ≤ 4 * g / N := div_le_div_of_nonneg_right hyM hN.le
    calc P.real {ω | y ⬝ᵥ θh ω ≤ 0} ≤ P.real {ω | Δ ≤ ∑ p ∈ r, X p ω} := measureReal_mono hsub_set
      _ ≤ Real.exp (-Δ ^ 2 / (2 * q)) := htail
      _ ≤ Real.exp (-Δ ^ 2 / (2 * (4 * g / N))) := by
          refine Real.exp_le_exp.2 ?_
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      _ = δ / K := by
          have e : -Δ ^ 2 / (2 * (4 * g / N)) = -Real.log (K / δ) := by
            rw [hNdef]
            field_simp
            ring
          rw [e, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  -- the union bound
  have hbad : {ω | ∀ a ≠ a₀, x a ⬝ᵥ θh ω < x a₀ ⬝ᵥ θh ω}ᶜ ⊆
      ⋃ a ∈ univ.erase a₀, {ω | (x a₀ - x a) ⬝ᵥ θh ω ≤ 0} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨a, ha, hle⟩ := hω
    refine Set.mem_biUnion (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩) ?_
    simp only [Set.mem_ofPred_eq, sub_dotProduct]
    linarith
  have hb : P.real {ω | ∀ a ≠ a₀, x a ⬝ᵥ θh ω < x a₀ ⬝ᵥ θh ω}ᶜ ≤ δ * (K - 1) / K := by
    calc _ ≤ P.real (⋃ a ∈ univ.erase a₀, {ω | (x a₀ - x a) ⬝ᵥ θh ω ≤ 0}) :=
          measureReal_mono hbad (measure_ne_top _ _)
      _ ≤ ∑ a ∈ univ.erase a₀, P.real {ω | (x a₀ - x a) ⬝ᵥ θh ω ≤ 0} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _a ∈ univ.erase a₀, δ / K :=
          Finset.sum_le_sum fun a ha ↦ hone a (Finset.mem_erase.1 ha).1
      _ = δ * (K - 1) / K := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.2
              (Fin.pos a₀).ne')]
          push_cast
          ring
  have hu := measureReal_union_le (μ := P) {ω | ∀ a ≠ a₀, x a ⬝ᵥ θh ω < x a₀ ⬝ᵥ θh ω}
    {ω | ∀ a ≠ a₀, x a ⬝ᵥ θh ω < x a₀ ⬝ᵥ θh ω}ᶜ
  rw [Set.union_compl_self, probReal_univ] at hu
  linarith

end Cslib.MachineLearning.Bandit.LinearBestArm
