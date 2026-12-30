/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
import MathlibExt.Probability.MarkovChain.FiniteJumpObservables
import MathlibExt.Probability.Statistics.SteinLemma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Mirrored Gaussian perturbations

Evolution strategies improve the $d$ parameters of an objective $J : \mathbb{R}^d \to \mathbb{R}$
without gradients. They add Gaussian noise to the parameters, measure the objective, and move
towards the perturbations that did well. At the centre $\theta$, with a perturbation size
$\sigma \ne 0$ and a random vector $\varepsilon$ of $d$ independent standard normal coordinates,
the one-sided estimate with baseline $b$ is
$G_b = (J(\theta + \sigma \varepsilon) - b)\, \varepsilon / \sigma$. The mirrored estimate also
evaluates the mirror image: $M = (J(\theta + \sigma \varepsilon) - J(\theta - \sigma
\varepsilon))\, \varepsilon / (2\sigma)$. Here $\langle g, x \rangle = \sum_i g_i x_i$,
$\|g\|^2 = \sum_i g_i^2$, and $J$ is measured without noise.

## Results

* `mirrored_spec`: for every objective, every baseline and every perturbation, the mirrored
  estimate is the mean of the one-sided estimates at the perturbation and at its opposite, so the
  baseline drops out; if $J(\theta + y) = c + \langle g, y \rangle + e(y)$ with $e$ even and
  $\sigma \ne 0$, it is $\langle g, \varepsilon \rangle\, \varepsilon$: the constant $c$ and the
  even part, such as a quadratic term, disappear exactly.
* `oneSided_moments`: for a linear objective $J(\theta + y) = c + \langle g, y \rangle$ and
  $\sigma \ne 0$, the one-sided estimate has mean $g$ and mean squared error
  $d (c - b)^2/\sigma^2 + (d + 1)\|g\|^2$.
* `mirrored_moments`: for a linear objective plus any even part and $\sigma \ne 0$, the mirrored
  estimate has mean $g$ and mean squared error $(d + 1)\|g\|^2$.
* `two_oneSided_vs_mirrored`: for a linear objective and $\sigma \ne 0$, the mean of two one-sided
  estimates at independent perturbations has the error $(d (c - b)^2/\sigma^2 + (d + 1)\|g\|^2)/2$
  for the same two evaluations, so the mirrored pair is better exactly when
  $d (c - b)^2/\sigma^2 > (d + 1)\|g\|^2$; with the baseline $b = c$ the independent pair has half
  the error of the mirrored pair.

For $b \ne c$ and $g \ne 0$, both terms grow with the number $d$ of parameters when the other
quantities are fixed: this is the price of not using gradients, since the exact gradient of a
differentiable objective has no such error (not formalized). For a linear objective in dimension
$d > 0$ the mirror pays when the distance of the baseline to the value $J(\theta)$ at the centre is
large compared with $|\sigma| \|g\|$; with a baseline equal to this value it doubles the error of
two independent perturbations. It also removes every even part $e$ of the objective, such as a
curvature term, whereas the one-sided estimate at $\varepsilon$ is that of the linear objective with
the baseline $b - e(\sigma \varepsilon)$, an error of the baseline that depends on the perturbation
when $e$ is not constant (not formalized).

## Implementation notes

Vectors are functions `Fin d → ℝ`, and the law of $\varepsilon$ is the product measure `Measure.pi`
of $d$ copies of `gaussianReal 0 1`. The moments
$\mathbb{E}[\langle g, \varepsilon \rangle \varepsilon_l] = g_l$,
$\mathbb{E} \|\varepsilon\|^2 = d$,
$\mathbb{E}[\langle g, \varepsilon \rangle \|\varepsilon\|^2] = 0$ and
$\mathbb{E}[\langle g, \varepsilon \rangle^2 \|\varepsilon\|^2] = (d + 2)\|g\|^2$ come from the
library's coordinate form of Stein's lemma,
$\mathbb{E}[\varepsilon_l\, h(\varepsilon)] = \mathbb{E}[\partial_l h(\varepsilon)]$, applied to
polynomials. The two independent perturbations live on the product of two copies of this law.

## References

* T. Salimans, J. Ho, X. Chen, S. Sidor and I. Sutskever, *Evolution Strategies as a Scalable
  Alternative to Reinforcement Learning*, preprint, arXiv:1703.03864, 2017 (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Probability.MirroredPerturbations

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

variable {d : ℕ}

/-! ### Definitions -/

/-- **One-sided estimate of a gradient from a Gaussian perturbation.** Let $J : \mathbb{R}^d \to
\mathbb{R}$ be an objective, $\theta \in \mathbb{R}^d$ a centre and $\sigma$ a real number. For a
baseline $b$ and a perturbation $x \in \mathbb{R}^d$, the estimate is $G_b(x) = (J(\theta + \sigma
x) - b)\, x / \sigma$, which is $0$ when $\sigma = 0$.

Source: the gradient estimate of evolution strategies, as used by T. Salimans, J. Ho, X. Chen, S.
Sidor and I. Sutskever, *Evolution Strategies as a Scalable Alternative to Reinforcement Learning*,
preprint, arXiv:1703.03864, 2017 (not read; unverified). -/
noncomputable def oneSided (J : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) (σ b : ℝ) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i => (J (θ + σ • x) - b) * x i / σ

/-- **Mirrored estimate of a gradient from a Gaussian perturbation.** Let $J : \mathbb{R}^d \to
\mathbb{R}$ be an objective, $\theta \in \mathbb{R}^d$ a centre and $\sigma$ a real number. For a
perturbation $x \in \mathbb{R}^d$, the estimate is $M(x) = (J(\theta + \sigma x) - J(\theta - \sigma
x))\, x / (2\sigma)$, which is $0$ when $\sigma = 0$.

Source: the estimate of evolution strategies with mirrored sampling, as used by T. Salimans, J. Ho,
X. Chen, S. Sidor and I. Sutskever, *Evolution Strategies as a Scalable Alternative to Reinforcement
Learning*, preprint, arXiv:1703.03864, 2017 (not read; unverified). -/
noncomputable def mirrored (J : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) (σ : ℝ) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i => (J (θ + σ • x) - J (θ - σ • x)) * x i / (2 * σ)

/-! ### Moments of the standard Gaussian vector -/

-- The exponents `4, 4, 2` satisfy Hölder's relation.
private instance holder442 : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

section Moments

local notation "N" => Measure.pi fun _ : Fin d => gaussianReal 0 1

-- A coordinate of the standard Gaussian vector has all finite moments.
private lemma memLp_coord (i : Fin d) (q : ℝ≥0∞) (hq : q ≠ ∞) :
    MemLp (fun x : Fin d → ℝ => x i) q N :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) q hq).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)

-- A linear form of the standard Gaussian vector has all finite moments.
private lemma memLp_dot (g : Fin d → ℝ) (q : ℝ≥0∞) (hq : q ≠ ∞) :
    MemLp (fun x : Fin d → ℝ => ∑ j, g j * x j) q N :=
  memLp_finsetSum _ fun j _ => (memLp_coord j q hq).const_mul (g j)

-- Products of two variables with fourth moments are square integrable.
private lemma memLp_two_mul {f h : (Fin d → ℝ) → ℝ} (hf : MemLp f 4 N) (hh : MemLp h 4 N) :
    MemLp (fun x => f x * h x) 2 N :=
  hf.mul hh

private lemma memLp_sqnorm : MemLp (fun x : Fin d → ℝ => ∑ j, x j ^ 2) 2 N :=
  memLp_finsetSum _ fun j _ => by
    simpa [pow_two] using memLp_two_mul (memLp_coord j 4 (by simp)) (memLp_coord j 4 (by simp))

private lemma memLp_dot_sq (g : Fin d → ℝ) :
    MemLp (fun x : Fin d → ℝ => (∑ j, g j * x j) ^ 2) 2 N := by
  simpa [pow_two] using memLp_two_mul (memLp_dot g 4 (by simp)) (memLp_dot g 4 (by simp))

-- Updating one coordinate of a linear form, from the library's identity for weighted sums.
private lemma dot_update (g x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    ∑ j, g j * Function.update x i s j = ∑ j, g j * x j + g i * (s - x i) := by
  have h := FiniteJump.weighted_sum_update g id x i s
  simp only [id_eq] at h
  rw [← h]
  ring

private lemma hasDerivAt_dot_update (g x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s => ∑ j, g j * Function.update x i s j) (g i) t := by
  simp_rw [dot_update]
  have := ((hasDerivAt_id t).sub_const (x i)).const_mul (g i)
  simpa using this.const_add (∑ j, g j * x j)

-- Stein's lemma in the coordinate `i` at the centre `0`.
private lemma stein (i : Fin d) {h dh : (Fin d → ℝ) → ℝ}
    (hd : ∀ x : Fin d → ℝ, ∀ t,
      HasDerivAt (fun s => h (Function.update x i s)) (dh (Function.update x i t)) t)
    (hdi : Integrable dh N) (hhi : Integrable (fun x => x i * h x) N) :
    ∫ x, x i * h x ∂N = ∫ x, dh x ∂N := by
  have := integral_sub_mul_pi_gaussianReal (0 : Fin d → ℝ) i (h := h) (dh := dh)
    (Filter.Eventually.of_forall hd) hdi (by simpa using hhi)
  simpa using this

private lemma integral_coord (i : Fin d) : ∫ x, x i ∂N = 0 := by
  have := stein i (h := fun _ => 1) (dh := fun _ => 0) (fun _ t => hasDerivAt_const t 1)
    (integrable_zero _ _ _) (by simpa using (memLp_coord i 1 (by simp)).integrable le_rfl)
  simpa using this

private lemma integral_dot (g : Fin d → ℝ) : ∫ x, ∑ j, g j * x j ∂N = 0 := by
  rw [integral_finsetSum _ fun j _ => ((memLp_coord j 1 (by simp)).integrable le_rfl).const_mul _]
  simp [integral_const_mul, integral_coord]

private lemma integral_dot_mul_coord (g : Fin d → ℝ) (i : Fin d) :
    ∫ x, (∑ j, g j * x j) * x i ∂N = g i := by
  have := stein i (h := fun x => ∑ j, g j * x j) (dh := fun _ => g i)
    (fun x t => hasDerivAt_dot_update g x i t) (integrable_const _)
    ((memLp_coord i 2 (by simp)).integrable_mul (memLp_dot g 2 (by simp)))
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
  rw [← this]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

private lemma integral_dot_sq (g : Fin d → ℝ) :
    ∫ x, (∑ j, g j * x j) ^ 2 ∂N = ∑ j, g j ^ 2 := by
  have e : (fun x : Fin d → ℝ => (∑ j, g j * x j) ^ 2) =
      fun x => ∑ k, g k * ((∑ j, g j * x j) * x k) := by
    funext x
    rw [pow_two, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hI : ∀ k, Integrable (fun x : Fin d → ℝ => g k * ((∑ j, g j * x j) * x k)) N :=
    fun k => ((memLp_dot g 2 (by simp)).integrable_mul (memLp_coord k 2 (by simp))).const_mul _
  rw [e, integral_finsetSum _ fun k _ => hI k]
  simp_rw [integral_const_mul, integral_dot_mul_coord, pow_two]

private lemma integral_sqnorm : ∫ x, ∑ j, x j ^ 2 ∂N = d := by
  simpa using integral_sum_sq_sub_pi_gaussianReal (0 : Fin d → ℝ)

private lemma integral_dot_mul_sqnorm (g : Fin d → ℝ) :
    ∫ x, (∑ j, g j * x j) * ∑ l, x l ^ 2 ∂N = 0 := by
  have hl : ∀ l, ∫ x, x l * ((∑ j, g j * x j) * x l) ∂N = 0 := fun l => by
    have := stein l (h := fun x => (∑ j, g j * x j) * x l)
      (dh := fun x => g l * x l + ∑ j, g j * x j)
      (fun x t => by
        have h2 : HasDerivAt (fun s => Function.update x l s l) 1 t := by
          simp only [Function.update_self]; exact hasDerivAt_id t
        have := (hasDerivAt_dot_update g x l t).mul h2
        convert this using 1
        simp only [Function.update_self]
        ring)
      ((((memLp_coord l 1 (by simp)).integrable le_rfl).const_mul _).add
        ((memLp_dot g 1 (by simp)).integrable le_rfl))
      ((memLp_two_mul (memLp_coord l 4 (by simp)) (memLp_coord l 4 (by simp))).integrable_mul
        (memLp_dot g 2 (by simp)) |>.congr (Filter.Eventually.of_forall fun x => by
          simp only [Pi.mul_apply]; ring))
    rw [this, integral_add (((memLp_coord l 1 (by simp)).integrable le_rfl).const_mul _)
      ((memLp_dot g 1 (by simp)).integrable le_rfl), integral_const_mul, integral_coord,
      integral_dot]
    ring
  have e : (fun x : Fin d → ℝ => (∑ j, g j * x j) * ∑ l, x l ^ 2) =
      fun x => ∑ l, x l * ((∑ j, g j * x j) * x l) := by
    funext x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hI : ∀ l, Integrable (fun x : Fin d → ℝ => x l * ((∑ j, g j * x j) * x l)) N := fun l =>
    ((memLp_two_mul (memLp_coord l 4 (by simp)) (memLp_coord l 4 (by simp))).integrable_mul
      (memLp_dot g 2 (by simp))).congr (Filter.Eventually.of_forall fun x => by
        simp only [Pi.mul_apply]; ring)
  rw [e, integral_finsetSum _ fun l _ => hI l]
  simp [hl]

private lemma integral_dot_sq_mul_sqnorm (g : Fin d → ℝ) :
    ∫ x, (∑ j, g j * x j) ^ 2 * ∑ l, x l ^ 2 ∂N = (d + 2) * ∑ j, g j ^ 2 := by
  have hI : ∀ l, Integrable (fun x : Fin d → ℝ => x l * ((∑ j, g j * x j) ^ 2 * x l)) N :=
    fun l => ((memLp_two_mul (memLp_coord l 4 (by simp)) (memLp_coord l 4 (by simp))).integrable_mul
      (memLp_dot_sq g)).congr (Filter.Eventually.of_forall fun x => by
        simp only [Pi.mul_apply]; ring)
  have hl : ∀ l, ∫ x, x l * ((∑ j, g j * x j) ^ 2 * x l) ∂N =
      2 * g l ^ 2 + ∑ j, g j ^ 2 := fun l => by
    have hA : Integrable (fun x : Fin d → ℝ => 2 * g l * ((∑ j, g j * x j) * x l)) N :=
      ((memLp_dot g 2 (by simp)).integrable_mul (memLp_coord l 2 (by simp))).const_mul _
    have hB : Integrable (fun x : Fin d → ℝ => (∑ j, g j * x j) ^ 2) N :=
      (memLp_dot g 2 (by simp)).integrable_sq
    have := stein l (h := fun x => (∑ j, g j * x j) ^ 2 * x l)
      (dh := fun x => 2 * g l * ((∑ j, g j * x j) * x l) + (∑ j, g j * x j) ^ 2)
      (fun x t => by
        have h2 : HasDerivAt (fun s => Function.update x l s l) 1 t := by
          simp only [Function.update_self]; exact hasDerivAt_id t
        have := ((hasDerivAt_dot_update g x l t).fun_pow 2).mul h2
        convert this using 1
        simp only [Function.update_self]
        push_cast
        ring)
      (hA.add hB) (hI l)
    rw [this, integral_add hA hB, integral_const_mul, integral_dot_mul_coord, integral_dot_sq]
    ring
  have e : (fun x : Fin d → ℝ => (∑ j, g j * x j) ^ 2 * ∑ l, x l ^ 2) =
      fun x => ∑ l, x l * ((∑ j, g j * x j) ^ 2 * x l) := by
    funext x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e, integral_finsetSum _ fun l _ => hI l]
  simp_rw [hl]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

-- The squared error of an estimate `(A + ⟨g, x⟩) x` of `g`, pointwise.
private lemma sum_sq_error (A : ℝ) (g x : Fin d → ℝ) :
    ∑ i, ((A + ∑ j, g j * x j) * x i - g i) ^ 2 =
      A ^ 2 * ∑ l, x l ^ 2 + 2 * A * ((∑ j, g j * x j) * ∑ l, x l ^ 2) +
        (∑ j, g j * x j) ^ 2 * ∑ l, x l ^ 2 - 2 * A * ∑ j, g j * x j -
          2 * (∑ j, g j * x j) ^ 2 + ∑ j, g j ^ 2 := by
  have h : ∀ i, ((A + ∑ j, g j * x j) * x i - g i) ^ 2 =
      (A + ∑ j, g j * x j) ^ 2 * x i ^ 2 - 2 * (A + ∑ j, g j * x j) * (g i * x i) + g i ^ 2 :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

-- The mean squared error of an estimate `(A + ⟨g, x⟩) x` of `g`.
private lemma integral_sum_sq_error (A : ℝ) (g : Fin d → ℝ) :
    ∫ x, ∑ i, ((A + ∑ j, g j * x j) * x i - g i) ^ 2 ∂N = A ^ 2 * d + (d + 1) * ∑ j, g j ^ 2 := by
  simp_rw [sum_sq_error]
  have i1 : Integrable (fun x : Fin d → ℝ => A ^ 2 * ∑ l, x l ^ 2) N :=
    (memLp_sqnorm.integrable one_le_two).const_mul _
  have i2 : Integrable (fun x : Fin d → ℝ => 2 * A * ((∑ j, g j * x j) * ∑ l, x l ^ 2)) N :=
    ((memLp_dot g 2 (by simp)).integrable_mul memLp_sqnorm).const_mul _
  have i3 : Integrable (fun x : Fin d → ℝ => (∑ j, g j * x j) ^ 2 * ∑ l, x l ^ 2) N :=
    (memLp_dot_sq g).integrable_mul memLp_sqnorm
  have i4 : Integrable (fun x : Fin d → ℝ => 2 * A * ∑ j, g j * x j) N :=
    ((memLp_dot g 1 (by simp)).integrable le_rfl).const_mul _
  have i5 : Integrable (fun x : Fin d → ℝ => 2 * (∑ j, g j * x j) ^ 2) N :=
    (memLp_dot g 2 (by simp)).integrable_sq.const_mul _
  have i12 : Integrable (fun x : Fin d → ℝ => A ^ 2 * ∑ l, x l ^ 2 +
      2 * A * ((∑ j, g j * x j) * ∑ l, x l ^ 2)) N := i1.add i2
  have i123 : Integrable (fun x : Fin d → ℝ => A ^ 2 * ∑ l, x l ^ 2 +
      2 * A * ((∑ j, g j * x j) * ∑ l, x l ^ 2) + (∑ j, g j * x j) ^ 2 * ∑ l, x l ^ 2) N :=
    i12.add i3
  have i1234 : Integrable (fun x : Fin d → ℝ => A ^ 2 * ∑ l, x l ^ 2 +
      2 * A * ((∑ j, g j * x j) * ∑ l, x l ^ 2) + (∑ j, g j * x j) ^ 2 * ∑ l, x l ^ 2 -
        2 * A * ∑ j, g j * x j) N := i123.sub i4
  have i12345 : Integrable (fun x : Fin d → ℝ => A ^ 2 * ∑ l, x l ^ 2 +
      2 * A * ((∑ j, g j * x j) * ∑ l, x l ^ 2) + (∑ j, g j * x j) ^ 2 * ∑ l, x l ^ 2 -
        2 * A * ∑ j, g j * x j - 2 * (∑ j, g j * x j) ^ 2) N := i1234.sub i5
  rw [integral_add i12345 (integrable_const _), integral_sub i1234 i5, integral_sub i123 i4,
    integral_add i12 i3, integral_add i1 i2]
  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_sqnorm, integral_dot_mul_sqnorm, integral_dot_sq_mul_sqnorm, integral_dot,
    integral_dot_sq]
  ring

-- The squared error of an estimate `(A + ⟨g, x⟩) x` of `g` is integrable.
private lemma integrable_sum_sq_error (A : ℝ) (g : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ => ∑ i, ((A + ∑ j, g j * x j) * x i - g i) ^ 2) N :=
  integrable_finsetSum _ fun i _ => by
    have h : MemLp (fun x : Fin d → ℝ => (A + ∑ j, g j * x j) * x i - g i) 2 N := by
      have h1 := (memLp_coord i 2 (by simp)).const_mul A
      have h2 := memLp_two_mul (memLp_dot g 4 (by simp)) (memLp_coord i 4 (by simp))
      exact ((h1.add h2).sub (memLp_const (g i))).congr_norm (by fun_prop) (by
        refine Filter.Eventually.of_forall fun x => ?_
        simp only [Pi.add_apply, Pi.sub_apply]
        ring_nf)
    exact h.integrable_sq

-- The mean of an estimate `(A + ⟨g, x⟩) x`, coordinate by coordinate, and its integrability.
private lemma integrable_integral_error (A : ℝ) (g : Fin d → ℝ) (i : Fin d) :
    Integrable (fun x : Fin d → ℝ => (A + ∑ j, g j * x j) * x i) N ∧
    ∫ x, (A + ∑ j, g j * x j) * x i ∂N = g i := by
  have i1 : Integrable (fun x : Fin d → ℝ => A * x i) N :=
    ((memLp_coord i 1 (by simp)).integrable le_rfl).const_mul _
  have i2 : Integrable (fun x : Fin d → ℝ => (∑ j, g j * x j) * x i) N :=
    (memLp_dot g 2 (by simp)).integrable_mul (memLp_coord i 2 (by simp))
  simp_rw [add_mul]
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_const_mul, integral_coord, integral_dot_mul_coord]
  ring

end Moments

/-! ### The theorems -/

-- Pointwise form of the one-sided estimate for a linear objective.
private lemma oneSided_eq {J : (Fin d → ℝ) → ℝ} {θ g : Fin d → ℝ} {c σ : ℝ}
    (hJ : ∀ y, J (θ + y) = c + ∑ i, g i * y i) (hσ : σ ≠ 0) (b : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    oneSided J θ σ b x i = ((c - b) / σ + ∑ j, g j * x j) * x i := by
  simp only [oneSided, hJ, Pi.smul_apply, smul_eq_mul]
  have : ∑ j, g j * (σ * x j) = σ * ∑ j, g j * x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  field_simp
  ring

/-- **The mirrored estimate is the mean of the one-sided estimates at a perturbation and at its
opposite, for every baseline; the value at the centre and every even part of the objective
disappear.** Let $J : \mathbb{R}^d \to \mathbb{R}$ be an objective, $\theta \in \mathbb{R}^d$ a
centre and $\sigma$ a real number. For a perturbation $x \in \mathbb{R}^d$ and a baseline $b$, the
one-sided estimate is $G_b(x) = (J(\theta + \sigma x) - b)\, x / \sigma$ and the mirrored estimate
is $M(x) = (J(\theta + \sigma x) - J(\theta - \sigma x))\, x / (2\sigma)$. Write
$\langle g, x \rangle = \sum_i g_i x_i$. Then for every perturbation $x$:

1. for every baseline $b$, $M(x) = (G_b(x) + G_b(-x))/2$; this holds for every $\sigma$, both sides
   being $0$ at $\sigma = 0$ by the convention that a division by $0$ gives $0$;
2. if $\sigma \ne 0$ and $J(\theta + y) = c + \langle g, y \rangle + e(y)$ for every $y$, where
   $e(-y) = e(y)$ for every $y$, then $M(x) = \langle g, x \rangle\, x$.

Source: the pairing of opposite perturbations in item 1 is the mirrored sampling used by T.
Salimans, J. Ho, X. Chen, S. Sidor and I. Sutskever, *Evolution Strategies as a Scalable Alternative
to Reinforcement Learning*, preprint, arXiv:1703.03864, 2017 (not read; unverified). The common
baseline cancels by algebra. Derived here: item 2. -/
theorem mirrored_spec (J : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) (σ : ℝ) (x : Fin d → ℝ) :
    (∀ b, mirrored J θ σ x = (1 / 2 : ℝ) • (oneSided J θ σ b x + oneSided J θ σ b (-x))) ∧
    ∀ (c : ℝ) (g : Fin d → ℝ) (e : (Fin d → ℝ) → ℝ), (∀ y, J (θ + y) = c + ∑ i, g i * y i + e y) →
      (∀ y, e (-y) = e y) → σ ≠ 0 → mirrored J θ σ x = fun i => (∑ j, g j * x j) * x i := by
  refine ⟨fun b => ?_, fun c g e hJ he hσ => ?_⟩
  · funext i
    simp only [mirrored, oneSided, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
      smul_neg, ← sub_eq_add_neg]
    ring
  · funext i
    have hm : θ - σ • x = θ + -(σ • x) := sub_eq_add_neg _ _
    simp only [mirrored, hm, hJ, he, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    have h1 : ∑ j, g j * (σ * x j) = σ * ∑ j, g j * x j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j, g j * -(σ * x j) = -(σ * ∑ j, g j * x j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]
    field_simp
    ring

/-- **For $\sigma \ne 0$, a standard Gaussian perturbation and a linear objective of value $c$ at
the centre and gradient $g$ in dimension $d$, the one-sided estimate with baseline $b$ is unbiased
and its mean squared error is $d(c - b)^2/\sigma^2 + (d + 1)\|g\|^2$.** Let $J : \mathbb{R}^d \to
\mathbb{R}$ be an objective, $\theta \in \mathbb{R}^d$ a centre and $\sigma$ a real number. For a
perturbation $x \in \mathbb{R}^d$ and a baseline $b$, the one-sided estimate is $G_b(x) =
(J(\theta + \sigma x) - b)\, x / \sigma$. Write $\langle g, x \rangle = \sum_i g_i x_i$ and
$\|g\|^2 = \sum_i g_i^2$. Let $\varepsilon$ be a random vector whose $d$ coordinates are independent
standard normal variables. Assume $\sigma \ne 0$ and $J(\theta + y) = c + \langle g, y \rangle$ for
every $y$ (a linear objective). Then for every baseline $b$:

1. every coordinate of $G_b(\varepsilon)$ is integrable, and $\mathbb{E}\, G_b(\varepsilon) = g$;
2. $\mathbb{E} \sum_i (G_b(\varepsilon)_i - g_i)^2 = d (c - b)^2/\sigma^2 + (d + 1)\|g\|^2$.

Source: the mean in item 1 is a case of the identity $\nabla_\theta\, \mathbb{E}\, J(\theta +
\sigma\varepsilon) = \mathbb{E}[J(\theta + \sigma\varepsilon)\, \varepsilon] / \sigma$ on which T.
Salimans, J. Ho, X. Chen, S. Sidor and I. Sutskever, *Evolution Strategies as a Scalable Alternative
to Reinforcement Learning*, preprint, arXiv:1703.03864, 2017 (not read; unverified) base evolution
strategies, for a linear objective. Derived here: item 2, with its proof. -/
theorem oneSided_moments {J : (Fin d → ℝ) → ℝ} {θ g : Fin d → ℝ} {c σ : ℝ}
    (hJ : ∀ y, J (θ + y) = c + ∑ i, g i * y i) (hσ : σ ≠ 0) (b : ℝ) :
    (∀ i, Integrable (fun x => oneSided J θ σ b x i) (Measure.pi fun _ => gaussianReal 0 1) ∧
      ∫ x, oneSided J θ σ b x i ∂(Measure.pi fun _ => gaussianReal 0 1) = g i) ∧
    ∫ x, ∑ i, (oneSided J θ σ b x i - g i) ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1) =
      d * (c - b) ^ 2 / σ ^ 2 + (d + 1) * ∑ i, g i ^ 2 := by
  simp_rw [oneSided_eq hJ hσ b]
  refine ⟨fun i => integrable_integral_error _ g i, ?_⟩
  rw [integral_sum_sq_error, div_pow]
  ring

/-- **For $\sigma \ne 0$, a standard Gaussian perturbation and a linear objective of gradient $g$ in
dimension $d$ plus any even part, the mirrored estimate is unbiased and its mean squared error is
$(d + 1)\|g\|^2$.** Let $J : \mathbb{R}^d \to \mathbb{R}$ be an objective, $\theta \in \mathbb{R}^d$
a centre and $\sigma$ a real number. For a perturbation $x \in \mathbb{R}^d$, the mirrored estimate
is $M(x) = (J(\theta + \sigma x) - J(\theta - \sigma x))\, x / (2\sigma)$. Write $\langle g, x
\rangle = \sum_i g_i x_i$ and $\|g\|^2 = \sum_i g_i^2$. Let $\varepsilon$ be a random vector whose
$d$ coordinates are independent standard normal variables. Assume $\sigma \ne 0$ and $J(\theta +
y) = c + \langle g, y \rangle + e(y)$ for every $y$, where $e(-y) = e(y)$ for every $y$; no other
condition is put on $e$. Then:

1. every coordinate of $M(\varepsilon)$ is integrable, and $\mathbb{E}\, M(\varepsilon) = g$;
2. $\mathbb{E} \sum_i (M(\varepsilon)_i - g_i)^2 = (d + 1)\|g\|^2$.

Source: derived here. -/
theorem mirrored_moments {J : (Fin d → ℝ) → ℝ} {θ g : Fin d → ℝ} {c σ : ℝ}
    {e : (Fin d → ℝ) → ℝ} (hJ : ∀ y, J (θ + y) = c + ∑ i, g i * y i + e y)
    (he : ∀ y, e (-y) = e y) (hσ : σ ≠ 0) :
    (∀ i, Integrable (fun x => mirrored J θ σ x i) (Measure.pi fun _ => gaussianReal 0 1) ∧
      ∫ x, mirrored J θ σ x i ∂(Measure.pi fun _ => gaussianReal 0 1) = g i) ∧
    ∫ x, ∑ i, (mirrored J θ σ x i - g i) ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1) =
      (d + 1) * ∑ i, g i ^ 2 := by
  have hM : ∀ x i, mirrored J θ σ x i = (0 + ∑ j, g j * x j) * x i := fun x i => by
    rw [(mirrored_spec J θ σ x).2 c g e hJ he hσ, zero_add]
  simp_rw [hM]
  refine ⟨fun i => integrable_integral_error 0 g i, ?_⟩
  rw [integral_sum_sq_error]
  ring

/-- **For $\sigma \ne 0$, standard Gaussian perturbations and a linear objective of value $c$ at the
centre and gradient $g$ in dimension $d$, with two evaluations the mirrored pair has a smaller error
than two independent perturbations with baseline $b$ exactly when $d(c - b)^2/\sigma^2 > (d +
1)\|g\|^2$; with the baseline $b = c$ two independent perturbations have half its error.** Let $J :
\mathbb{R}^d \to \mathbb{R}$ be an objective, $\theta \in \mathbb{R}^d$ a centre and $\sigma$ a real
number. For a perturbation $x \in \mathbb{R}^d$ and a baseline $b$, the one-sided estimate is
$G_b(x) = (J(\theta + \sigma x) - b)\, x / \sigma$ and the mirrored estimate is $M(x) = (J(\theta +
\sigma x) - J(\theta - \sigma x))\, x / (2\sigma)$. Write $\langle g, x \rangle = \sum_i g_i x_i$
and $\|g\|^2 = \sum_i g_i^2$. Let $\varepsilon$ and $\varepsilon'$ be independent random vectors
whose $2d$ coordinates are independent standard normal variables. Assume $\sigma \ne 0$ and
$J(\theta + y) = c + \langle g, y \rangle$ for every $y$ (a linear objective). Let $E_2 = \mathbb{E}
\sum_i ((G_b(\varepsilon)_i + G_b(\varepsilon')_i)/2 - g_i)^2$ and $E_M = \mathbb{E} \sum_i
(M(\varepsilon)_i - g_i)^2$. Then for every baseline $b$:

1. $E_2 = (d (c - b)^2/\sigma^2 + (d + 1)\|g\|^2)/2$;
2. $E_M < E_2$ exactly when $(d + 1)\|g\|^2 < d (c - b)^2/\sigma^2$;
3. if $b = c$, then $E_2 = E_M / 2$.

Source: derived here. -/
theorem two_oneSided_vs_mirrored {J : (Fin d → ℝ) → ℝ} {θ g : Fin d → ℝ} {c σ : ℝ}
    (hJ : ∀ y, J (θ + y) = c + ∑ i, g i * y i) (hσ : σ ≠ 0) (b : ℝ) :
    let two := ∫ p, ∑ i, ((oneSided J θ σ b p.1 i + oneSided J θ σ b p.2 i) / 2 - g i) ^ 2
      ∂((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1))
    let mir := ∫ x, ∑ i, (mirrored J θ σ x i - g i) ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1)
    two = (d * (c - b) ^ 2 / σ ^ 2 + (d + 1) * ∑ i, g i ^ 2) / 2 ∧
    (mir < two ↔ (d + 1) * ∑ i, g i ^ 2 < d * (c - b) ^ 2 / σ ^ 2) ∧
    (b = c → two = mir / 2) := by
  intro two mir
  set N := Measure.pi fun _ : Fin d => gaussianReal 0 1 with hN
  obtain ⟨hmean, herr⟩ := oneSided_moments hJ hσ b
  have hmir : mir = (d + 1) * ∑ i, g i ^ 2 := by
    have hJ' : ∀ y, J (θ + y) = c + ∑ i, g i * y i + (fun _ => (0 : ℝ)) y := fun y => by
      rw [hJ, add_zero]
    exact (mirrored_moments hJ' (fun _ => rfl) hσ).2
  set G := fun x i => oneSided J θ σ b x i - g i with hG
  have hGi : ∀ i, Integrable (fun x => G x i) N := fun i => (hmean i).1.sub (integrable_const _)
  have hG0 : ∀ i, ∫ x, G x i ∂N = 0 := fun i => by
    rw [integral_sub (hmean i).1 (integrable_const _), (hmean i).2, integral_const, probReal_univ,
      one_smul, sub_self]
  have hsq : Integrable (fun x => ∑ i, G x i ^ 2) N := by
    simp_rw [hG, oneSided_eq hJ hσ b]
    exact integrable_sum_sq_error _ g
  have herr' : ∫ x, ∑ i, G x i ^ 2 ∂N = d * (c - b) ^ 2 / σ ^ 2 + (d + 1) * ∑ i, g i ^ 2 := herr
  have hpt : ∀ p : (Fin d → ℝ) × (Fin d → ℝ),
      ∑ i, ((oneSided J θ σ b p.1 i + oneSided J θ σ b p.2 i) / 2 - g i) ^ 2 =
        1 / 4 * ∑ i, G p.1 i ^ 2 + 1 / 4 * ∑ i, G p.2 i ^ 2 +
          1 / 2 * ∑ i, G p.1 i * G p.2 i := fun p => by
    simp only [hG, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have i1 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => 1 / 4 * ∑ i, G p.1 i ^ 2)
      (N.prod N) := (hsq.comp_fst N).const_mul _
  have i2 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => 1 / 4 * ∑ i, G p.2 i ^ 2)
      (N.prod N) := (hsq.comp_snd N).const_mul _
  have i3 : ∀ i, Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => G p.1 i * G p.2 i)
      (N.prod N) := fun i => (hGi i).mul_prod (hGi i)
  have i12 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      1 / 4 * ∑ i, G p.1 i ^ 2 + 1 / 4 * ∑ i, G p.2 i ^ 2) (N.prod N) := i1.add i2
  have hcross : ∫ p, ∑ i, G p.1 i * G p.2 i ∂(N.prod N) = 0 := by
    rw [integral_finsetSum _ fun i _ => i3 i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_prod_mul (fun x => G x i) (fun x => G x i), hG0, zero_mul]
  have htwo : two = (d * (c - b) ^ 2 / σ ^ 2 + (d + 1) * ∑ i, g i ^ 2) / 2 := by
    change ∫ p, ∑ i, ((oneSided J θ σ b p.1 i + oneSided J θ σ b p.2 i) / 2 - g i) ^ 2
      ∂(N.prod N) = _
    simp_rw [hpt]
    rw [integral_add i12 ((integrable_finsetSum _ fun i _ => i3 i).const_mul _),
      integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, hcross,
      integral_fun_fst (fun x => ∑ i, G x i ^ 2), integral_fun_snd (fun x => ∑ i, G x i ^ 2),
      herr']
    simp only [probReal_univ, one_smul]
    ring
  refine ⟨htwo, ?_, fun hbc => ?_⟩
  · rw [htwo, hmir]
    constructor <;> intro h <;> linarith
  · rw [htwo, hmir, hbc, sub_self]
    ring

end MathlibExt.Probability.MirroredPerturbations
