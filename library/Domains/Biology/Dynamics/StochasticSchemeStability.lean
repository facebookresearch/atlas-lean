/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathlibExt.Probability.ContinuousDistributions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mean-square stability of stochastic predator-prey difference schemes

The diagonal Fourier analysis uses a gain `a` and a loss `d`. The prey has `d = 0` and
the predator has `a = 0`. The nonstandard scheme puts the loss in the denominator.
`meanSquareStability` gives the two symbols, their second moments, a mesh-independent
nonstandard growth bound on bounded time steps and a necessary explicit mesh condition.
The analysis concerns the scalar stencils, not the consistency of the nonlinear system.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Real Topology

namespace Biology.RatioDependentPredatorPrey

/-- **Stochastic forward Euler multiplier.** For real net rate $r$, noise strength $η$,
diffusion number $D$, step $t$, angle $θ$ and Wiener increment $z$, the scalar symbol is
$1+rt-4D\sin^2(θ/2)+ηz$. The prey rate is $a$ and the predator rate is $-d$. -/
def sfeFactor (r η D t θ z : ℝ) : ℝ :=
  1 + r * t - 4 * D * Real.sin (θ / 2) ^ 2 + η * z

/-- **Nonstandard stochastic multiplier.** For real gain $a$, loss $d$, noise strength $η$,
diffusion number $D$, step $t$, angle $θ$ and Wiener increment $z$, the scalar symbol is
$(1+at+2D-4D\sin^2(θ/2)+ηz)/(1+2D+dt)$. The prey has $d=0$ and the predator has $a=0$.
Division by zero gives zero. -/
def nsfdFactor (a d η D t θ z : ℝ) : ℝ :=
  (1 + a * t + 2 * D - 4 * D * Real.sin (θ / 2) ^ 2 + η * z) / (1 + 2 * D + d * t)

private lemma half_angle (θ : ℝ) : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
  simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
    Real.cos_two_mul_eq_one_sub (θ / 2)

private lemma affine_moment (x η t : ℝ) (ht : 0 < t) :
    (∫ z, (x + η * z) ^ 2 ∂gaussianReal 0 t.toNNReal) = x ^ 2 + η ^ 2 * t := by
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 t.toNNReal) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  have hz₂ : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 t.toNNReal) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hm : (∫ z, z ^ 2 ∂gaussianReal 0 t.toNNReal) = t := by
    simpa only [sub_zero, Real.coe_toNNReal _ ht.le] using
      MathlibExt.Probability.ContinuousDistributions.integral_sub_sq_gaussianReal 0 t.toNNReal
  simp_rw [show ∀ z : ℝ, (x + η * z) ^ 2 = x ^ 2 + (2 * x * η) * z + η ^ 2 * z ^ 2
    from fun z => by ring]
  have hx : Integrable (fun z : ℝ => x ^ 2 + 2 * x * η * z) (gaussianReal 0 t.toNNReal) :=
    (integrable_const _).add (hz.const_mul _)
  rw [integral_add hx (hz₂.const_mul _),
    integral_add (integrable_const _) (hz.const_mul _), integral_const_mul, integral_const_mul,
    integral_id_gaussianReal, hm]
  simp

private lemma nsfd_moment (a d η D t θ : ℝ) (ht : 0 < t) :
    (∫ z, nsfdFactor a d η D t θ z ^ 2 ∂gaussianReal 0 t.toNNReal) =
      ((1 + 2 * D * Real.cos θ + a * t) / (1 + 2 * D + d * t)) ^ 2 +
        η ^ 2 * t / (1 + 2 * D + d * t) ^ 2 := by
  have h : 1 + a * t + 2 * D - 4 * D * Real.sin (θ / 2) ^ 2 =
      1 + 2 * D * Real.cos θ + a * t := by rw [half_angle]; ring
  simp only [nsfdFactor, h, div_pow]
  rw [integral_div, affine_moment _ _ _ ht, add_div]

private lemma nsfd_bound (a d η D t T θ : ℝ) (hd : 0 ≤ d) (hD : 0 < D) (ht : 0 < t)
    (hT : t ≤ T) :
    ((1 + 2 * D * Real.cos θ + a * t) / (1 + 2 * D + d * t)) ^ 2 +
        η ^ 2 * t / (1 + 2 * D + d * t) ^ 2 ≤
      1 + (2 * |a| + a ^ 2 * T + η ^ 2) * t := by
  have hden : 1 ≤ 1 + 2 * D + d * t := by linarith [mul_nonneg hd ht.le]
  have hcos : |1 + 2 * D * Real.cos θ| ≤ 1 + 2 * D := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_pos (show 0 < 2 * D by positivity)]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one θ))
  have hdet : |(1 + 2 * D * Real.cos θ + a * t) / (1 + 2 * D + d * t)| ≤ 1 + |a| * t := by
    rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden),
      div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos ht]
    nlinarith only [hcos, mul_nonneg hd ht.le,
      mul_le_mul_of_nonneg_left hden (show 0 ≤ |a| * t by positivity)]
  have hnoise : η ^ 2 * t / (1 + 2 * D + d * t) ^ 2 ≤ η ^ 2 * t :=
    div_le_self (by positivity) (one_le_pow₀ hden)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdet 2
  rw [sq_abs] at hsq
  refine (add_le_add hsq hnoise).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left hT (show 0 ≤ a ^ 2 * t by positivity),
    congrArg (fun x : ℝ => x * t ^ 2) (sq_abs a)]

private lemma large_step (a η D T K : ℝ) (ha : 0 < a) (hD : 0 < D) (hT : 0 < T) :
    ∃ s > T, 1 + K * s < ∫ z, nsfdFactor a 0 η D s 0 z ^ 2 ∂gaussianReal 0 s.toNNReal := by
  obtain ⟨s, hs⟩ := exists_gt (max T (K * (1 + 2 * D) ^ 2 / a ^ 2))
  obtain ⟨hsT, hK⟩ := max_lt_iff.mp hs
  have hs₀ := hT.trans hsT
  refine ⟨s, hsT, ?_⟩
  rw [nsfd_moment _ _ _ _ _ _ hs₀, Real.cos_zero, mul_one, zero_mul, add_zero,
    div_pow, ← add_div, lt_div_iff₀ (by positivity)]
  have h := (div_lt_iff₀ (by positivity : 0 < a ^ 2)).mp hK
  nlinarith only [mul_lt_mul_of_pos_right h hs₀,
    show 0 ≤ (1 + 2 * D) * (a * s) by positivity, show 0 ≤ η ^ 2 * s by positivity]

/-- **Mean-square stability of the stochastic predator-prey stencils.** For gain $a$, loss
$d ≥ 0$, noise strength $η$, diffusion number $D > 0$ and step $0 < t ≤ T$, take the two
neighbour values of a Fourier mode relative to its centre, at any real angle $θ$. The
explicit and nonstandard stencils give `sfeFactor` and `nsfdFactor` respectively. Here the
diagonal model retains growth alone for prey ($d=0$) and mortality alone for predators
($a=0$); it does not take a Jacobian of the ratio term at the origin.

With a centred Gaussian increment of variance $t$, each second moment is the squared
deterministic multiplier plus $η^2 t$ divided by the squared stencil denominator (one for
Euler). For the nonstandard scheme it is at most $1+(2|a|+a^2T+η^2)t$ independently of $D$.
For Euler, a bound $1+Kt$ over $[-π,π]$ requires deterministic modulus at most $1+Kt/2$
throughout and $D ≤ 1/2+(a-d+K/2)t/4$. At the constant prey mode the deterministic
nonstandard multiplier tends to $1+at$ as $D$ tends to zero. If $a>0$, the bound with
$K=η^2$ fails for all sufficiently small positive $D$, and every $K$ fails for some
step larger than $T$ even at fixed $D$. -/
theorem meanSquareStability (a d η D t T θ : ℝ) (hd : 0 ≤ d) (hD : 0 < D) (ht : 0 < t)
    (hT : t ≤ T) :
    (∀ z : ℝ, let neighbours := Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I)
              D * neighbours + ↑(1 - 2 * D + (a - d) * t + η * z) =
                (sfeFactor (a - d) η D t θ z : ℂ) ∧
              (D * neighbours + ↑(1 + a * t + η * z)) / ↑(1 + 2 * D + d * t) =
                (nsfdFactor a d η D t θ z : ℂ)) ∧
    (∫ z, nsfdFactor a d η D t θ z ^ 2 ∂gaussianReal 0 t.toNNReal) =
      ((1 + 2 * D * Real.cos θ + a * t) / (1 + 2 * D + d * t)) ^ 2 +
        η ^ 2 * t / (1 + 2 * D + d * t) ^ 2 ∧
    (∫ z, nsfdFactor a d η D t θ z ^ 2 ∂gaussianReal 0 t.toNNReal) ≤
      1 + (2 * |a| + a ^ 2 * T + η ^ 2) * t ∧
    (∫ z, sfeFactor (a - d) η D t θ z ^ 2 ∂gaussianReal 0 t.toNNReal) =
      sfeFactor (a - d) η D t θ 0 ^ 2 + η ^ 2 * t ∧
    (∀ K : ℝ, (∀ φ ∈ Set.Icc (-π) π,
        (∫ z, sfeFactor (a - d) η D t φ z ^ 2 ∂gaussianReal 0 t.toNNReal) ≤ 1 + K * t) →
      (∀ φ ∈ Set.Icc (-π) π, |sfeFactor (a - d) η D t φ 0| ≤ 1 + K * t / 2) ∧
      D ≤ 1 / 2 + (a - d + K / 2) * t / 4) ∧
    Tendsto (fun r => nsfdFactor a 0 η r t 0 0) (𝓝[>] 0) (𝓝 (1 + a * t)) ∧
    (0 < a → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      1 + η ^ 2 * t < ∫ z, nsfdFactor a 0 η r t 0 z ^ 2 ∂gaussianReal 0 t.toNNReal) ∧
    (0 < a → ∀ K : ℝ, ∃ s > T,
      1 + K * s < ∫ z, nsfdFactor a 0 η D s 0 z ^ 2 ∂gaussianReal 0 s.toNNReal) := by
  have hns := nsfd_moment a d η D t θ ht
  have hsfe (φ : ℝ) : (∫ z, sfeFactor (a - d) η D t φ z ^ 2 ∂gaussianReal 0 t.toNNReal) =
      sfeFactor (a - d) η D t φ 0 ^ 2 + η ^ 2 * t := by
    simp only [sfeFactor, mul_zero, add_zero, affine_moment _ _ _ ht]
  have hzero : Tendsto (fun r => nsfdFactor a 0 η r t 0 0) (𝓝[>] 0) (𝓝 (1 + a * t)) := by
    have hc : ContinuousAt (fun r => nsfdFactor a 0 η r t 0 0) 0 := by
      unfold nsfdFactor
      fun_prop (disch := norm_num)
    simpa [nsfdFactor] using hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  refine ⟨?_, hns, hns.trans_le (nsfd_bound a d η D t T θ hd hD ht hT), hsfe θ, ?_, hzero, ?_,
    fun ha K => large_step a η D T K ha hD (ht.trans_le hT)⟩
  · intro z
    have hn : Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I) =
        (↑(2 * Real.cos θ : ℝ) : ℂ) := by
      push_cast
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    dsimp only
    rw [hn, half_angle]
    unfold sfeFactor nsfdFactor
    push_cast
    constructor <;> ring
  · intro K hK
    have hdet (φ : ℝ) (hφ : φ ∈ Set.Icc (-π) π) :
        |sfeFactor (a - d) η D t φ 0| ≤ 1 + K * t / 2 := by
      have h := hK φ hφ
      rw [hsfe, ← sq_abs] at h
      nlinarith only [h, sq_nonneg (|sfeFactor (a - d) η D t φ 0| - 1),
        show 0 ≤ η ^ 2 * t by positivity]
    refine ⟨hdet, ?_⟩
    have hπ := (abs_le.mp (hdet π ⟨by linarith [Real.pi_pos], le_rfl⟩)).1
    rw [sfeFactor, Real.sin_pi_div_two] at hπ
    linarith
  · intro ha
    have hnoise : Tendsto (fun r : ℝ => η ^ 2 * t / (1 + 2 * r) ^ 2) (𝓝[>] 0)
        (𝓝 (η ^ 2 * t)) := by
      have hc : ContinuousAt (fun r : ℝ => η ^ 2 * t / (1 + 2 * r) ^ 2) 0 := by
        fun_prop (disch := norm_num)
      simpa using hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
    have hlt : 1 + η ^ 2 * t < (1 + a * t) ^ 2 + η ^ 2 * t := by
      nlinarith [mul_pos ha ht, sq_nonneg (a * t)]
    filter_upwards [((hzero.pow 2).add hnoise).eventually (lt_mem_nhds hlt)] with r hr
    rw [nsfd_moment _ _ _ _ _ _ ht]
    simpa [nsfdFactor, add_comm, add_left_comm, add_assoc] using hr

end Biology.RatioDependentPredatorPrey
