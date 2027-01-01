/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MathlibExt.Probability.Concentration.SubgaussianSquareMoment
import MathlibExt.Probability.Statistics.LinearModel.ResidualVarianceUnbiased
import MathlibExt.Probability.Statistics.EstimationRisk

/-!
# The noise that a least-squares fit absorbs

A value function or a reward model is fitted by least squares to $n$ noisy targets with $d$
features. How much of the noise does the fit follow, how large is its error, and why does its error
on the training targets look better than its error on new targets?

**Setting.** The targets are $y = m + w \in \mathbb{R}^n$: the mean $m$ is fixed and unknown and the
noise $w$ is random. The inputs are fixed, so fresh targets $y' = m + w'$ are new measurements at
the same inputs, with new noise $w'$. The space $V \subseteq \mathbb{R}^n$ of the fits is the span
of an orthonormal family $e_1, \dots, e_d$, $P = \sum_k e_k e_k^\top$ and the least-squares fit is
$Py$. For vectors, $|x|^2 = x \cdot x$ is the sum of squares over the $n$ targets: the training
error of a fit $Sy$ is $|y - Sy|^2$ and its error on fresh targets is $|y' - Sy|^2$. For the means,
$w$ is white noise with level $\sigma$: its coordinates have mean $0$ and $E w_i w_j = \sigma^2 [i =
j]$; the fresh noise $w'$ is white with the same $\sigma$ and uncorrelated with $w$. For the tails,
$w$ is sub-Gaussian noise with variance proxy $\sigma^2$: $E \exp(\lambda \, u \cdot w) \le
\exp(\sigma^2 |u|^2 \lambda^2 / 2)$ for all $u$ and $\lambda$.

* `projMatrix`: the matrix $P = \sum_k e_k e_k^\top$.
* `IsWhiteNoise`: square-integrable coordinates with integral $0$ and
  $\int w_i w_j = \sigma^2 [i = j]$.
* `IsSubgaussianNoise`: every $u \cdot w$ is sub-Gaussian with variance proxy $\sigma^2 |u|^2$.
* `projMatrix_spec`: for an orthonormal family, $P$ is symmetric and idempotent with trace $d$,
  $|Px|^2 = \sum_k (e_k \cdot x)^2$, and $Px$ is the point of $V$ closest to $x$.
* `subgaussian_projection_tail`: for sub-Gaussian noise on a probability space,
  $E \exp(s |Pw|^2) \le (1 - 2 s \sigma^2)^{-d/2}$ for $s \ge 0$ with $2 s \sigma^2 < 1$, and for
  $\sigma \ne 0$ and $t \ge 0$, $|Pw|^2$ and the excess of the error of the fit over $|m - Pm|^2$
  reach $\sigma^2 (d + 2 \sqrt{d t} + 2 t)$ with probability at most $e^{-t}$.
* `isSubgaussianNoise_of_iIndepFun`: independent coordinates that are each sub-Gaussian with
  variance proxy $\sigma^2$ give sub-Gaussian noise with variance proxy $\sigma^2$.
* `fit_error`: for white noise on a probability space, the error of the fit is
  $|m - Pm|^2 + |Pw|^2$ and has mean $|m - Pm|^2 + d \sigma^2$, the squared bias plus the sum of
  the variances.
* `smoother_optimism`: for old and fresh white noise with the same level $\sigma$, uncorrelated
  with each other, on a probability space, and any matrix $S$, the mean error on fresh targets
  exceeds the mean training error by $2 \sigma^2 \operatorname{tr} S$.
* `nested_fits`: under the same assumptions and for $V \subseteq V'$, the mean training error of
  the fit on $V$ is $|m - Pm|^2 + (n - d) \sigma^2$ and its mean error on fresh targets
  $|m - Pm|^2 + (n + d) \sigma^2$; the training error on $V'$ is never larger, and its mean error
  on fresh targets is smaller exactly when $|P'm - Pm|^2 > (d' - d) \sigma^2$.

**Reading.** For white noise with level $\sigma$ on a probability space and least squares on a fixed
space $V$ of dimension $d$, the fit follows the noise in the $d$ directions of $V$ and not in the
$n - d$ others: its mean training error is $|m - Pm|^2 + (n - d) \sigma^2$ and its mean error on
fresh targets at the same inputs is $|m - Pm|^2 + (n + d) \sigma^2$, so the training error is too
small by $2 d \sigma^2$ on average, whatever $m$ is. For any linear fit $Sy$, with old and fresh
noise uncorrelated and of the same level, the gap of the means is $2 \sigma^2 \operatorname{tr} S$;
when $\sigma^2$ is known, $|y - Sy|^2 + 2 \sigma^2 \operatorname{tr} S$ has the mean of the error on
fresh targets. For nested spaces $V \subseteq V'$ the training error never increases from $V$ to
$V'$, whatever the added features are worth, while the mean error on fresh targets decreases exactly
when the part $P'm - Pm$ of the mean that $V'$ adds has squared length above $(d' - d) \sigma^2$.
For sub-Gaussian noise with variance proxy $\sigma^2 > 0$ and $t \ge 0$, the absorbed noise $|Pw|^2$
exceeds $\sigma^2 (d + 2 \sqrt{d t} + 2 t)$ with probability at most $e^{-t}$, a bound that depends
on $d$ and not on $n$. With $n = 2$, $V$ spanned by $(1, 1)$, $m = 0$ and white noise with
$\sigma = 1$, the mean training error is $1$ and the mean error on fresh targets is $3$.

**Not claimed:** new inputs (the design is fixed), an unknown $\sigma$, choosing among many spaces
with the corrected error, nonlinear fits, and a bound on the error at each target separately.

## References

* D. Hsu, S. M. Kakade and T. Zhang, *A tail inequality for quadratic forms of subgaussian random
  vectors*, Electronic Communications in Probability 17 (2012), arXiv:1110.2842v1, Theorem 1 and
  Remark 2, p. 3.
* G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury, 2002, equation (7.3.1).
* Rodríguez, *Generalized Linear Models*, lecture notes, Princeton University, 2007, §§2.2.1 and
  2.9.1, for the full-rank case (not read; unverified).
* C. M. Stein, *Estimation of the mean of a multivariate normal distribution*, Ann. Statist. 9
  (1981), 1135–1151 (not read; unverified).
* C. L. Mallows, *Some comments on $C_p$*, Technometrics 15 (1973), 661–675 (not read; unverified).
* T. Hastie, R. Tibshirani and J. Friedman, *The Elements of Statistical Learning*, 2nd ed.,
  Springer, 2009 (12th printing), Section 7.4, equations (7.21)–(7.24), p. 229, Section 7.6, pp.
  232–233, and Exercises 7.4–7.5, pp. 258–259.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.LinearModel.TrainingError

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n d : ℕ}

/-- **For vectors $e_1, \dots, e_d$ of $\mathbb{R}^n$, the matrix $P = \sum_k e_k e_k^\top$.** When
the $e_k$ are orthonormal, $P$ is the orthogonal projection onto their span $V$, and $Py$ is the
least-squares fit of $y$ by the vectors of $V$.

Source: introduced here. -/
def projMatrix (e : Fin d → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k, vecMulVec (e k) (e k)

/-- **A random vector $w$ of $\mathbb{R}^n$ on a measure space with measure $\mu$ is white noise
with level $\sigma$ when its coordinates are square-integrable, have integral $0$ and satisfy
$\int w_i w_j \, d\mu = \sigma^2 [i = j]$.** On a probability space this says that the coordinates
have mean $0$ and variance $\sigma^2$ and are pairwise uncorrelated; no law is assumed.

Source: introduced here. -/
def IsWhiteNoise (μ : Measure Ω) (σ : ℝ) (w : Ω → Fin n → ℝ) : Prop :=
  (∀ i, MemLp (fun ω => w ω i) 2 μ) ∧ (∀ i, ∫ ω, w ω i ∂μ = 0) ∧
    ∀ i j, ∫ ω, w ω i * w ω j ∂μ = if i = j then σ ^ 2 else 0

/-- **A random vector $w$ of $\mathbb{R}^n$ on a measure space with measure $\mu$ is sub-Gaussian
noise with variance proxy $\sigma^2$ when, for every $u \in \mathbb{R}^n$ and every real $\lambda$,
$\exp(\lambda \, u \cdot w)$ is integrable with
$\int \exp(\lambda \, u \cdot w) \, d\mu \le \exp(\sigma^2 |u|^2 \lambda^2 / 2)$.** Here
$|u|^2 = u \cdot u$. Independent coordinates that are each sub-Gaussian with variance proxy
$\sigma^2$ give such a vector.

Source: introduced here. -/
def IsSubgaussianNoise (μ : Measure Ω) (σ : ℝ) (w : Ω → Fin n → ℝ) : Prop :=
  ∀ u : Fin n → ℝ, HasSubgaussianMGF (fun ω => u ⬝ᵥ w ω) (σ ^ 2 * (u ⬝ᵥ u)).toNNReal μ

-- The projection matrix applied to a vector.
private theorem projMatrix_mulVec (e : Fin d → Fin n → ℝ) (x : Fin n → ℝ) :
    projMatrix e *ᵥ x = ∑ k, (e k ⬝ᵥ x) • e k := by
  rw [projMatrix, sum_mulVec]
  refine sum_congr rfl fun k _ => ?_
  rw [vecMulVec_mulVec, op_smul_eq_smul]

-- A combination of an orthonormal family against one of its members.
private theorem sum_smul_dotProduct {e : Fin d → Fin n → ℝ}
    (he : ∀ k l, e k ⬝ᵥ e l = if k = l then 1 else 0) (c : Fin d → ℝ) (l : Fin d) :
    (∑ k, c k • e k) ⬝ᵥ e l = c l := by
  rw [sum_dotProduct]
  simp [smul_dotProduct, he]

-- The squared length of a combination of an orthonormal family.
private theorem sum_smul_dotProduct_self {e : Fin d → Fin n → ℝ}
    (he : ∀ k l, e k ⬝ᵥ e l = if k = l then 1 else 0) (c : Fin d → ℝ) :
    (∑ k, c k • e k) ⬝ᵥ (∑ k, c k • e k) = ∑ k, c k ^ 2 := by
  rw [dotProduct_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [dotProduct_smul, sum_smul_dotProduct he, smul_eq_mul, sq]

-- A vector is orthogonal to the span of an orthonormal family once it is orthogonal to each member.
private theorem dotProduct_eq_zero_of_mem_span {e : Fin d → Fin n → ℝ} {x v : Fin n → ℝ}
    (hx : ∀ k, x ⬝ᵥ e k = 0) (hv : v ∈ Submodule.span ℝ (Set.range e)) : x ⬝ᵥ v = 0 := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    exact hx k
  | zero => exact dotProduct_zero x
  | add y z _ _ hy hz => rw [dotProduct_add, hy, hz, add_zero]
  | smul a y _ hy => rw [dotProduct_smul, hy, smul_zero]

-- A real dot product of a vector with itself is nonnegative.
private theorem dotProduct_self_nonneg' (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- **For an orthonormal family $e_1, \dots, e_d$ of $\mathbb{R}^n$, the matrix
$P = \sum_k e_k e_k^\top$ is symmetric and idempotent with trace $d$,
$Px = \sum_k (e_k \cdot x) e_k$, $|Px|^2 = \sum_k (e_k \cdot x)^2$, and $Px$ is the point of the
span $V$ of the $e_k$ closest to $x$, with $x - Px$ orthogonal to $V$.**

Let $e_1, \dots, e_d \in \mathbb{R}^n$ satisfy $e_k \cdot e_l = [k = l]$, write $|x|^2 = x \cdot x$
and let $V$ be the span of the $e_k$. Then:

1. $P^\top = P$, $P^2 = P$ and $\operatorname{tr} P = d$;
2. $Px = \sum_k (e_k \cdot x) e_k$ for every $x$;
3. $|Px|^2 = \sum_k (e_k \cdot x)^2$ for every $x$;
4. for every $x$, $Px \in V$, and every $v \in V$ satisfies $(x - Px) \cdot v = 0$ and
   $|x - Px|^2 \le |x - v|^2$.

Source: derived here, except that the inequality of item 4, the least-squares property of $Px$, is,
for the design whose columns are $e_1, \dots, e_d$, a case of the statement that least-squares
fitted values are the orthogonal projection onto the column space: Rodríguez, *Generalized Linear
Models*, lecture notes, Princeton University, 2007, §§2.2.1 and 2.9.1, for the full-rank case (not
read; unverified). -/
theorem projMatrix_spec (e : Fin d → Fin n → ℝ)
    (he : ∀ k l, e k ⬝ᵥ e l = if k = l then 1 else 0) :
    let P := projMatrix e
    Pᵀ = P ∧ P * P = P ∧ P.trace = d ∧
    (∀ x, P *ᵥ x = ∑ k, (e k ⬝ᵥ x) • e k) ∧
    (∀ x, (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = ∑ k, (e k ⬝ᵥ x) ^ 2) ∧
    ∀ x, P *ᵥ x ∈ Submodule.span ℝ (Set.range e) ∧
      ∀ v ∈ Submodule.span ℝ (Set.range e), (x - P *ᵥ x) ⬝ᵥ v = 0 ∧
        (x - P *ᵥ x) ⬝ᵥ (x - P *ᵥ x) ≤ (x - v) ⬝ᵥ (x - v) := by
  intro P
  have hP : ∀ x, P *ᵥ x = ∑ k, (e k ⬝ᵥ x) • e k := projMatrix_mulVec e
  have hPP : ∀ x, P *ᵥ (P *ᵥ x) = P *ᵥ x := fun x => by
    rw [hP (P *ᵥ x), hP x]
    refine sum_congr rfl fun k _ => ?_
    rw [dotProduct_comm, sum_smul_dotProduct he]
  have hT : Pᵀ = P := by
    simp only [P, projMatrix, transpose_sum, transpose_vecMulVec]
  have horth : ∀ x k, (x - P *ᵥ x) ⬝ᵥ e k = 0 := fun x k => by
    rw [sub_dotProduct, hP x, sum_smul_dotProduct he, dotProduct_comm, sub_self]
  have hmem : ∀ x, P *ᵥ x ∈ Submodule.span ℝ (Set.range e) := fun x => by
    rw [hP x]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨hT, ?_, ?_, hP, fun x => by rw [hP x, sum_smul_dotProduct_self he], fun x =>
    ⟨hmem x, fun v hv => ⟨dotProduct_eq_zero_of_mem_span (horth x) hv, ?_⟩⟩⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    simp [Matrix.toLin'_mul, hPP]
  · simp only [P, projMatrix, trace_sum, trace_vecMulVec, he, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · have hd : P *ᵥ x - v ∈ Submodule.span ℝ (Set.range e) :=
      Submodule.sub_mem _ (hmem x) hv
    have h0 := dotProduct_eq_zero_of_mem_span (horth x) hd
    have hsplit : x - v = (x - P *ᵥ x) + (P *ᵥ x - v) := by abel
    rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, h0, dotProduct_comm (P *ᵥ x - v),
      h0]
    linarith [dotProduct_self_nonneg' (P *ᵥ x - v)]

-- Averaging over a standard Gaussian vector turns a linear exponent into the exponential of a
-- sum of squares.
private theorem integral_exp_gaussian_pi (c : ℝ) (a : Fin d → ℝ) :
    Integrable (fun g : Fin d → ℝ => Real.exp (c * ∑ k, g k * a k))
      (Measure.pi fun _ => gaussianReal 0 1) ∧
    ∫ g, Real.exp (c * ∑ k, g k * a k) ∂(Measure.pi fun _ => gaussianReal 0 1) =
      Real.exp (c ^ 2 / 2 * ∑ k, a k ^ 2) := by
  have hprod : ∀ g : Fin d → ℝ,
      Real.exp (c * ∑ k, g k * a k) = ∏ k, Real.exp ((c * a k) * g k) := fun g => by
    rw [mul_sum, Real.exp_sum]
    exact prod_congr rfl fun k _ => by ring_nf
  simp_rw [hprod]
  refine ⟨Integrable.fintype_prod (f := fun k x => Real.exp ((c * a k) * x))
    fun k => integrable_exp_mul_gaussianReal _, ?_⟩
  rw [integral_fintype_prod_eq_prod (f := fun k x => Real.exp ((c * a k) * x))]
  have h1 : ∀ k, ∫ x, Real.exp ((c * a k) * x) ∂gaussianReal 0 1 =
      Real.exp (c ^ 2 / 2 * a k ^ 2) := fun k => by
    change mgf id (gaussianReal 0 1) (c * a k) = _
    rw [mgf_id_gaussianReal]
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
    ring_nf
  simp_rw [h1]
  rw [← Real.exp_sum, mul_sum]

-- The exponential moment of the squared projected noise, written with the coordinates `e k ⬝ᵥ w`.
private theorem integral_exp_sum_sq_le [IsProbabilityMeasure μ] {σ : ℝ} {w : Ω → Fin n → ℝ}
    (hw : IsSubgaussianNoise μ σ w) {e : Fin d → Fin n → ℝ}
    (he : ∀ k l, e k ⬝ᵥ e l = if k = l then 1 else 0) {s : ℝ} (hs : 0 ≤ s)
    (hsσ : 2 * s * σ ^ 2 < 1) :
    Integrable (fun ω => Real.exp (s * ∑ k, (e k ⬝ᵥ w ω) ^ 2)) μ ∧
    ∫ ω, Real.exp (s * ∑ k, (e k ⬝ᵥ w ω) ^ 2) ∂μ ≤ (1 / Real.sqrt (1 - 2 * s * σ ^ 2)) ^ d := by
  let γ : Measure (Fin d → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  have hcoord : ∀ i, AEMeasurable (fun ω => w ω i) μ := fun i => by
    have := (hw (Pi.single i 1)).aemeasurable
    simpa [single_dotProduct] using this
  have hwm : AEMeasurable w μ := AEMeasurable.of_eval hcoord
  let W := hwm.mk w
  have hW : Measurable W := hwm.measurable_mk
  have hwW : w =ᵐ[μ] W := hwm.ae_eq_mk
  set c := Real.sqrt (2 * s) with hcdef
  have hc2 : c ^ 2 = 2 * s := Real.sq_sqrt (by linarith)
  have hgauss : ∀ ω, ENNReal.ofReal (Real.exp (s * ∑ k, (e k ⬝ᵥ W ω) ^ 2)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp (c * ∑ k, g k * (e k ⬝ᵥ W ω))) ∂γ := fun ω => by
    obtain ⟨hi, hv⟩ := integral_exp_gaussian_pi (d := d) c (fun k => e k ⬝ᵥ W ω)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le), hv,
      hc2]
    congr 2
    ring
  have hlin : ∀ (g : Fin d → ℝ) (ω : Ω),
      c * ∑ k, g k * (e k ⬝ᵥ W ω) = (c • ∑ k, g k • e k) ⬝ᵥ W ω := by
    intro g ω
    rw [smul_dotProduct, sum_dotProduct, smul_eq_mul]
    simp only [smul_dotProduct, smul_eq_mul]
  have hnorm : ∀ g : Fin d → ℝ,
      (c • ∑ k, g k • e k) ⬝ᵥ (c • ∑ k, g k • e k) = 2 * s * ∑ k, g k ^ 2 := by
    intro g
    rw [smul_dotProduct, dotProduct_smul, sum_smul_dotProduct_self he, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, hc2]
  have hmeasF : Measurable (Function.uncurry fun ω (g : Fin d → ℝ) =>
      ENNReal.ofReal (Real.exp (c * ∑ k, g k * (e k ⬝ᵥ W ω)))) := by
    simp only [dotProduct]
    have hWi : ∀ i, Measurable fun ω => W ω i := fun i => (measurable_pi_apply i).comp hW
    unfold Function.uncurry
    fun_prop
  have hbound : (∫⁻ ω, ENNReal.ofReal (Real.exp (s * ∑ k, (e k ⬝ᵥ W ω) ^ 2)) ∂μ) ≤
      ENNReal.ofReal ((1 / Real.sqrt (1 - 2 * s * σ ^ 2)) ^ d) := calc
    _ = ∫⁻ ω, ∫⁻ g, ENNReal.ofReal (Real.exp (c * ∑ k, g k * (e k ⬝ᵥ W ω))) ∂γ ∂μ :=
        lintegral_congr fun ω => hgauss ω
    _ = ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∑ k, g k * (e k ⬝ᵥ W ω))) ∂μ ∂γ :=
        lintegral_lintegral_swap hmeasF.aemeasurable
    _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp ((s * σ ^ 2) * ∑ k, g k ^ 2)) ∂γ := by
        refine lintegral_mono fun g => ?_
        have hsub : HasSubgaussianMGF (fun ω => (c • ∑ k, g k • e k) ⬝ᵥ W ω)
            (σ ^ 2 * ((c • ∑ k, g k • e k) ⬝ᵥ (c • ∑ k, g k • e k))).toNNReal μ :=
          (hw _).congr (hwW.mono fun ω h => by simp only [h])
        simp_rw [hlin g]
        have hint : Integrable (fun ω => Real.exp ((c • ∑ k, g k • e k) ⬝ᵥ W ω)) μ := by
          simpa using hsub.integrable_exp_mul 1
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun _ => (Real.exp_pos _).le)]
        apply ENNReal.ofReal_le_ofReal
        have hle := hsub.mgf_le 1
        have hnn : 0 ≤ σ ^ 2 * ((c • ∑ k, g k • e k) ⬝ᵥ (c • ∑ k, g k • e k)) := by
          rw [hnorm]
          exact mul_nonneg (sq_nonneg σ) (mul_nonneg (by linarith)
            (sum_nonneg fun k _ => sq_nonneg (g k)))
        rw [Real.coe_toNNReal _ hnn, hnorm] at hle
        calc ∫ ω, Real.exp ((c • ∑ k, g k • e k) ⬝ᵥ W ω) ∂μ =
              mgf (fun ω => (c • ∑ k, g k • e k) ⬝ᵥ W ω) μ 1 := by simp [mgf]
          _ ≤ _ := hle
          _ = _ := by congr 1; ring
    _ = ENNReal.ofReal (∏ _k : Fin d, (1 / Real.sqrt (1 - 2 * s * σ ^ 2))) := by
        have hprod : ∀ g : Fin d → ℝ, Real.exp ((s * σ ^ 2) * ∑ k, g k ^ 2) =
            ∏ k, Real.exp ((s * σ ^ 2) * g k ^ 2) := fun g => by
          rw [mul_sum, Real.exp_sum]
        simp_rw [hprod]
        have hint : ∀ k : Fin d, Integrable (fun x : ℝ => Real.exp ((s * σ ^ 2) * x ^ 2))
            (gaussianReal 0 1) := fun _ => integrable_exp_mul_sq_stdGaussian (by linarith)
        rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hint)
          (ae_of_all _ fun _ => prod_nonneg fun _ _ => (Real.exp_pos _).le),
          integral_fintype_prod_eq_prod (f := fun _ x => Real.exp ((s * σ ^ 2) * x ^ 2))]
        congr 1
        refine prod_congr rfl fun k _ => ?_
        change mgf (fun x : ℝ => x ^ 2) (gaussianReal 0 1) (s * σ ^ 2) = _
        rw [mgf_sq_stdGaussian, one_div, ← mul_assoc]
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  have hnonneg : 0 ≤ᵐ[μ] (fun ω => Real.exp (s * ∑ k, (e k ⬝ᵥ W ω) ^ 2)) :=
    ae_of_all _ fun _ => (Real.exp_pos _).le
  have hmeas : Measurable (fun ω => Real.exp (s * ∑ k, (e k ⬝ᵥ W ω) ^ 2)) := by
    simp only [dotProduct]
    have hWi : ∀ i, Measurable fun ω => W ω i := fun i => (measurable_pi_apply i).comp hW
    fun_prop
  have hint : Integrable (fun ω => Real.exp (s * ∑ k, (e k ⬝ᵥ W ω) ^ 2)) μ :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).2
      (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hEq : (fun ω => Real.exp (s * ∑ k, (e k ⬝ᵥ w ω) ^ 2)) =ᵐ[μ]
      (fun ω => Real.exp (s * ∑ k, (e k ⬝ᵥ W ω) ^ 2)) :=
    hwW.mono fun _ h => by simp only [h]
  refine ⟨hint.congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound

-- The error of the fit is the bias part plus the projected noise.
private theorem fit_sq_eq {e : Fin d → Fin n → ℝ}
    (he : ∀ k l, e k ⬝ᵥ e l = if k = l then 1 else 0) (m v : Fin n → ℝ) :
    (projMatrix e *ᵥ (m + v) - m) ⬝ᵥ (projMatrix e *ᵥ (m + v) - m) =
      (m - projMatrix e *ᵥ m) ⬝ᵥ (m - projMatrix e *ᵥ m) +
        (projMatrix e *ᵥ v) ⬝ᵥ (projMatrix e *ᵥ v) := by
  obtain ⟨-, -, -, -, -, hproj⟩ := projMatrix_spec e he
  have h0 : (m - projMatrix e *ᵥ m) ⬝ᵥ (projMatrix e *ᵥ v) = 0 :=
    ((hproj m).2 _ ((hproj v).1)).1
  have hsplit : projMatrix e *ᵥ (m + v) - m = -(m - projMatrix e *ᵥ m) + projMatrix e *ᵥ v := by
    rw [mulVec_add]
    abel
  rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, neg_dotProduct, neg_dotProduct,
    dotProduct_neg, dotProduct_neg, h0, dotProduct_comm (projMatrix e *ᵥ v), h0]
  ring

-- For `y ≥ 1`, `log y ≤ (y - 1 / y) / 2`, since `log y ≤ sinh (log y)`.
private theorem log_le_half_diff_inv {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ (y - y⁻¹) / 2 := by
  have h := Real.self_le_sinh_iff.2 (Real.log_nonneg hy)
  have hy0 : 0 < y := by linarith
  rwa [Real.sinh_eq, Real.exp_neg, Real.exp_log hy0] at h

-- The exponent of the tail bound: with `u = √t / (√d + 2 √t)`, the Chernoff bound at `u` gives
-- `exp (-t)`.
private theorem tail_exponent (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.sqrt t / (Real.sqrt d + 2 * Real.sqrt t) ∧
    2 * (Real.sqrt t / (Real.sqrt d + 2 * Real.sqrt t)) < 1 ∧
    Real.exp (-(Real.sqrt t / (Real.sqrt d + 2 * Real.sqrt t) *
        (d + 2 * Real.sqrt (d * t) + 2 * t))) *
      (1 / Real.sqrt (1 - 2 * (Real.sqrt t / (Real.sqrt d + 2 * Real.sqrt t)))) ^ d ≤
      Real.exp (-t) := by
  set r := Real.sqrt d with hrdef
  set x := Real.sqrt t with hxdef
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hx : 0 ≤ x := Real.sqrt_nonneg t
  have hr2 : r ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have hx2 : x ^ 2 = t := Real.sq_sqrt ht
  have hrx : Real.sqrt (d * t) = r * x := Real.sqrt_mul (Nat.cast_nonneg d) t
  have hD : 0 < r + 2 * x := by linarith
  have hu0 : 0 ≤ x / (r + 2 * x) := div_nonneg hx hD.le
  have h1u : 1 - 2 * (x / (r + 2 * x)) = r / (r + 2 * x) := by
    field_simp
    ring
  have hu1 : 2 * (x / (r + 2 * x)) < 1 := by
    have : 0 < r / (r + 2 * x) := div_pos hr hD
    linarith
  refine ⟨hu0, hu1, ?_⟩
  have hz : 1 ≤ (r + 2 * x) / r := by rw [le_div_iff₀ hr]; linarith
  have hzpos : 0 < (r + 2 * x) / r := by linarith
  have hsq : 1 / Real.sqrt (1 - 2 * (x / (r + 2 * x))) = Real.sqrt ((r + 2 * x) / r) := by
    rw [h1u, one_div, ← Real.sqrt_inv, inv_div]
  have hpow : Real.sqrt ((r + 2 * x) / r) ^ d =
      Real.exp (d / 2 * Real.log ((r + 2 * x) / r)) := by
    rw [← Real.exp_log (pow_pos (Real.sqrt_pos.2 hzpos) d), Real.log_pow,
      Real.log_sqrt hzpos.le]
    ring_nf
  rw [hsq, hpow, ← Real.exp_add, Real.exp_le_exp]
  have hlog := log_le_half_diff_inv hz
  have hd2 : (d : ℝ) / 2 * Real.log ((r + 2 * x) / r) ≤
      (d : ℝ) / 2 * (((r + 2 * x) / r - ((r + 2 * x) / r)⁻¹) / 2) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hkey : -(x / (r + 2 * x) * (d + 2 * Real.sqrt (d * t) + 2 * t)) +
      (d : ℝ) / 2 * (((r + 2 * x) / r - ((r + 2 * x) / r)⁻¹) / 2) = -t := by
    rw [hrx, ← hr2, ← hx2, inv_div]
    field_simp
    ring
  linarith

/-- **For sub-Gaussian noise $w$ with variance proxy $\sigma^2$ on a probability space and the
projection $P$ onto the span of an orthonormal family of $d$ vectors, $E \exp(s |Pw|^2)$ is at most
$(1 - 2 s \sigma^2)^{-d/2}$ for $s \ge 0$ with $2 s \sigma^2 < 1$, and for $\sigma \ne 0$ and
$t \ge 0$ both $|Pw|^2$ and the excess of the error of the fit over $|m - Pm|^2$ reach
$\sigma^2 (d + 2 \sqrt{d t} + 2 t)$ with probability at most $e^{-t}$.**

Let $w$ be a random vector of $\mathbb{R}^n$ such that every $u \cdot w$ has
$E \exp(\lambda \, u \cdot w) \le \exp(\sigma^2 |u|^2 \lambda^2 / 2)$ for all real $\lambda$, let
$e_1, \dots, e_d$ be orthonormal and $P = \sum_k e_k e_k^\top$, so that
$|Pw|^2 = \sum_k (e_k \cdot w)^2$. Then:

1. for every $s \ge 0$ with $2 s \sigma^2 < 1$, $\exp(s |Pw|^2)$ is integrable and
   $E \exp(s |Pw|^2) \le (1 / \sqrt{1 - 2 s \sigma^2})^d$;
2. if $\sigma \ne 0$, for every $t \ge 0$,
   $\Pr(|Pw|^2 \ge \sigma^2 (d + 2 \sqrt{d t} + 2 t)) \le e^{-t}$;
3. if $\sigma \ne 0$, for every $t \ge 0$ and every $m \in \mathbb{R}^n$,
   $\Pr(|P(m + w) - m|^2 \ge |m - Pm|^2 + \sigma^2 (d + 2 \sqrt{d t} + 2 t)) \le e^{-t}$.

The bounds depend on $d$ and not on $n$; for $d = 0$, $Pw = 0$.

Source: items 1 and 2 are known: D. Hsu, S. M. Kakade and T. Zhang, *A tail inequality for quadratic
forms of subgaussian random vectors*, Electronic Communications in Probability 17 (2012),
arXiv:1110.2842v1, Theorem 1, p. 3, with mean $0$ and the matrix $A = P$, so that $\Sigma = A^\top
A = P$ has $\operatorname{tr} \Sigma = \operatorname{tr} \Sigma^2 = d$ and $\|\Sigma\| = 1$, under
the same sub-Gaussian condition, their (3), is item 2 with $>$ in place of $\ge$; Remark 2, p. 3,
with the moment generating function of a chi-square variable, is item 1. Item 3 follows from item 2.
Derived here: $\ge$ in place of $>$, and the cases $t = 0$ and $d = 0$, with their proofs. -/
theorem subgaussian_projection_tail [IsProbabilityMeasure μ] {σ : ℝ} {w : Ω → Fin n → ℝ}
    (hw : IsSubgaussianNoise μ σ w) (e : Fin d → Fin n → ℝ)
    (he : ∀ k l, e k ⬝ᵥ e l = if k = l then 1 else 0) :
    let P := projMatrix e
    (∀ s, 0 ≤ s → 2 * s * σ ^ 2 < 1 →
      Integrable (fun ω => Real.exp (s * ((P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω)))) μ ∧
      ∫ ω, Real.exp (s * ((P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω))) ∂μ ≤
        (1 / Real.sqrt (1 - 2 * s * σ ^ 2)) ^ d) ∧
    (σ ≠ 0 → ∀ t, 0 ≤ t → ∀ m : Fin n → ℝ,
      μ.real {ω | σ ^ 2 * (d + 2 * Real.sqrt (d * t) + 2 * t) ≤ (P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω)} ≤
        Real.exp (-t) ∧
      μ.real {ω | (m - P *ᵥ m) ⬝ᵥ (m - P *ᵥ m) + σ ^ 2 * (d + 2 * Real.sqrt (d * t) + 2 * t) ≤
        (P *ᵥ (m + w ω) - m) ⬝ᵥ (P *ᵥ (m + w ω) - m)} ≤ Real.exp (-t)) := by
  intro P
  obtain ⟨-, -, -, -, hnorm, -⟩ := projMatrix_spec e he
  have hZ : ∀ ω, (P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω) = ∑ k, (e k ⬝ᵥ w ω) ^ 2 := fun ω => hnorm (w ω)
  have hmgf : ∀ s, 0 ≤ s → 2 * s * σ ^ 2 < 1 →
      Integrable (fun ω => Real.exp (s * ((P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω)))) μ ∧
      ∫ ω, Real.exp (s * ((P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω))) ∂μ ≤
        (1 / Real.sqrt (1 - 2 * s * σ ^ 2)) ^ d := fun s hs hsσ => by
    simp_rw [hZ]
    exact integral_exp_sum_sq_le hw he hs hsσ
  have htail : σ ≠ 0 → ∀ t, 0 ≤ t →
      μ.real {ω | σ ^ 2 * (d + 2 * Real.sqrt (d * t) + 2 * t) ≤ (P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω)} ≤
        Real.exp (-t) := by
    intro hσ t ht
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have hZ0 : ∀ ω, (P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω) = 0 := fun ω => by simp [hZ]
      rcases eq_or_lt_of_le ht with h0 | htpos
      · subst h0
        simp only [Real.exp_neg, Real.exp_zero, inv_one]
        exact measureReal_le_one
      · have hempty : {ω | σ ^ 2 * ((0 : ℕ) + 2 * Real.sqrt ((0 : ℕ) * t) + 2 * t) ≤
            (P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω)} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hZ0]
          have : 0 < σ ^ 2 := by positivity
          simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, zero_add]
          positivity
        rw [hempty, measureReal_empty]
        exact (Real.exp_pos _).le
    · obtain ⟨hu0, hu1, hexp⟩ := tail_exponent hd ht
      set u := Real.sqrt t / (Real.sqrt d + 2 * Real.sqrt t)
      have hσ2 : 0 < σ ^ 2 := by positivity
      set s := u / σ ^ 2 with hsdef
      have hs : 0 ≤ s := div_nonneg hu0 hσ2.le
      have hsσ : 2 * s * σ ^ 2 = 2 * u := by rw [hsdef]; field_simp
      obtain ⟨hint, hle⟩ := hmgf s hs (by rw [hsσ]; exact hu1)
      have hch := measure_ge_le_exp_mul_mgf (X := fun ω => (P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω))
        (σ ^ 2 * (d + 2 * Real.sqrt (d * t) + 2 * t)) hs hint
      refine hch.trans ?_
      have hmgf_eq : mgf (fun ω => (P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω)) μ s =
          ∫ ω, Real.exp (s * ((P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω))) ∂μ := rfl
      rw [hmgf_eq]
      calc Real.exp (-s * (σ ^ 2 * (d + 2 * Real.sqrt (d * t) + 2 * t))) *
            ∫ ω, Real.exp (s * ((P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω))) ∂μ ≤
          Real.exp (-s * (σ ^ 2 * (d + 2 * Real.sqrt (d * t) + 2 * t))) *
            (1 / Real.sqrt (1 - 2 * s * σ ^ 2)) ^ d :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = Real.exp (-(u * (d + 2 * Real.sqrt (d * t) + 2 * t))) *
            (1 / Real.sqrt (1 - 2 * u)) ^ d := by
          rw [hsσ]
          congr 2
          rw [hsdef]
          field_simp
        _ ≤ Real.exp (-t) := hexp
  refine ⟨hmgf, fun hσ t ht m => ⟨htail hσ t ht, ?_⟩⟩
  have hset : {ω | (m - P *ᵥ m) ⬝ᵥ (m - P *ᵥ m) + σ ^ 2 * (d + 2 * Real.sqrt (d * t) + 2 * t) ≤
      (P *ᵥ (m + w ω) - m) ⬝ᵥ (P *ᵥ (m + w ω) - m)} =
      {ω | σ ^ 2 * (d + 2 * Real.sqrt (d * t) + 2 * t) ≤ (P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, P, fit_sq_eq he m (w ω), add_le_add_iff_left]
  rw [hset]
  exact htail hσ t ht

/-- **A random vector of $\mathbb{R}^n$ whose coordinates are independent and each sub-Gaussian with
variance proxy $\sigma^2$ is sub-Gaussian noise with variance proxy $\sigma^2$.** Let
$w_1, \dots, w_n$ be independent real random variables with
$E \exp(\lambda w_i) \le \exp(\sigma^2 \lambda^2 / 2)$ for every real $\lambda$ and every $i$, all
these exponentials being integrable. Then for every $u \in \mathbb{R}^n$ and every real $\lambda$,
$\exp(\lambda \, u \cdot w)$ is integrable with
$E \exp(\lambda \, u \cdot w) \le \exp(\sigma^2 |u|^2 \lambda^2 / 2)$, where $|u|^2 = u \cdot u$.

Source: derived here. -/
theorem isSubgaussianNoise_of_iIndepFun {σ : ℝ} {w : Ω → Fin n → ℝ}
    (hind : iIndepFun (fun i ω => w ω i) μ)
    (hsub : ∀ i, HasSubgaussianMGF (fun ω => w ω i) (σ ^ 2).toNNReal μ) :
    IsSubgaussianNoise μ σ w := by
  intro u
  have hX : ∀ i, HasSubgaussianMGF (fun ω => u i * w ω i)
      (⟨u i ^ 2, sq_nonneg _⟩ * (σ ^ 2).toNNReal) μ := fun i => (hsub i).const_mul (u i)
  have hindX : iIndepFun (fun i ω => u i * w ω i) μ :=
    hind.comp (fun i x => u i * x) (fun i => measurable_const.mul measurable_id)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindX (s := univ) (fun i _ => hX i)
  have hc : ∑ i, (⟨u i ^ 2, sq_nonneg _⟩ * (σ ^ 2).toNNReal : ℝ≥0) =
      (σ ^ 2 * (u ⬝ᵥ u)).toNNReal := by
    apply NNReal.coe_injective
    have huu : 0 ≤ u ⬝ᵥ u := sum_nonneg fun i _ => mul_self_nonneg (u i)
    rw [NNReal.coe_sum, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) huu)]
    simp only [dotProduct, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change u i ^ 2 * ((σ ^ 2).toNNReal : ℝ) = _
    rw [Real.coe_toNNReal _ (sq_nonneg σ)]
    ring
  rw [hc] at hsum
  refine hsum.congr (ae_of_all _ fun ω => ?_)
  simp [dotProduct]

section Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ} {z : Ω → ι → ℝ}

omit [DecidableEq ι] in
-- A fixed combination of square-integrable coordinates is square-integrable.
private theorem memLp_dotProduct (hL2 : ∀ i, MemLp (fun ω => z ω i) 2 μ) (r : ι → ℝ) :
    MemLp (fun ω => r ⬝ᵥ z ω) 2 μ := by
  have h : MemLp (fun ω => ∑ i, r i * z ω i) 2 μ :=
    memLp_finsetSum univ fun i _ => (hL2 i).const_mul (r i)
  simpa [dotProduct] using h

omit [DecidableEq ι] in
-- A fixed combination of centred coordinates has mean zero.
private theorem integral_dotProduct_eq_zero [IsProbabilityMeasure μ]
    (hL2 : ∀ i, MemLp (fun ω => z ω i) 2 μ) (hmean : ∀ i, ∫ ω, z ω i ∂μ = 0) (r : ι → ℝ) :
    ∫ ω, r ⬝ᵥ z ω ∂μ = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ => ((hL2 i).integrable one_le_two).const_mul (r i)]
  simp [integral_const_mul, hmean]

-- The second moment of a fixed combination of coordinates with raw second moments `σ² [i = j]`.
private theorem integral_dotProduct_sq [IsProbabilityMeasure μ]
    (hL2 : ∀ i, MemLp (fun ω => z ω i) 2 μ)
    (hsecond : ∀ i j, ∫ ω, z ω i * z ω j ∂μ = if i = j then σ ^ 2 else 0) (r : ι → ℝ) :
    ∫ ω, (r ⬝ᵥ z ω) ^ 2 ∂μ = σ ^ 2 * (r ⬝ᵥ r) := by
  have hint : ∀ i j, Integrable (fun ω => z ω i * z ω j) μ := fun i j =>
    (hL2 i).integrable_mul (hL2 j)
  have h := LinearModel.integral_dotProduct σ hint hsecond (vecMulVec r r)
  rw [trace_vecMulVec] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (z ω) r]
  ring

-- The variance of a constant plus a fixed combination of the coordinates.
private theorem variance_const_add_dotProduct [IsProbabilityMeasure μ]
    (hL2 : ∀ i, MemLp (fun ω => z ω i) 2 μ) (hmean : ∀ i, ∫ ω, z ω i ∂μ = 0)
    (hsecond : ∀ i j, ∫ ω, z ω i * z ω j ∂μ = if i = j then σ ^ 2 else 0) (c : ℝ)
    (r : ι → ℝ) :
    variance (fun ω => c + r ⬝ᵥ z ω) μ = σ ^ 2 * (r ⬝ᵥ r) := by
  have hm := memLp_dotProduct hL2 r
  have h1 : variance (fun ω => c + r ⬝ᵥ z ω) μ = variance (fun ω => r ⬝ᵥ z ω) μ := by
    have := variance_add_const hm.aestronglyMeasurable c
    simpa [add_comm] using this
  rw [h1, variance_of_integral_eq_zero hm.aemeasurable
    (integral_dotProduct_eq_zero hL2 hmean r)]
  simpa using integral_dotProduct_sq hL2 hsecond r

-- The mean squared length of `a + M z`, coordinate by coordinate the sum of a variance and a
-- squared bias.
private theorem integral_affine_sq [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ]
    (hL2 : ∀ i, MemLp (fun ω => z ω i) 2 μ) (hmean : ∀ i, ∫ ω, z ω i ∂μ = 0)
    (hsecond : ∀ i j, ∫ ω, z ω i * z ω j ∂μ = if i = j then σ ^ 2 else 0) (a : κ → ℝ)
    (M : Matrix κ ι ℝ) :
    ∫ ω, (a + M *ᵥ z ω) ⬝ᵥ (a + M *ᵥ z ω) ∂μ = a ⬝ᵥ a + σ ^ 2 * ∑ k, ∑ i, M k i ^ 2 := by
  let ν : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
  have hW : ∀ k, MemLp (fun ω => a k + M k ⬝ᵥ z ω) 2 μ := fun k =>
    (memLp_const (a k)).add (memLp_dotProduct hL2 (M k))
  have hcoord : ∀ k, ∫ ω, (a k + M k ⬝ᵥ z ω) ^ 2 ∂μ = σ ^ 2 * (M k ⬝ᵥ M k) + a k ^ 2 := by
    intro k
    have h := EstimationRisk.meanSquaredError_eq_variance_add_sq_bias (μ := ν) (θ := 0) (hW k)
    rw [EstimationRisk.meanSquaredError_eq_integral, EstimationRisk.bias_eq_integral] at h
    simp only [sub_zero] at h
    change ∫ ω, (a k + M k ⬝ᵥ z ω) ^ 2 ∂μ = variance (fun ω => a k + M k ⬝ᵥ z ω) μ +
      (∫ ω, (a k + M k ⬝ᵥ z ω) ∂μ) ^ 2 at h
    rw [h, variance_const_add_dotProduct hL2 hmean hsecond,
      integral_add (integrable_const _) ((memLp_dotProduct hL2 (M k)).integrable one_le_two),
      integral_dotProduct_eq_zero hL2 hmean, integral_const]
    simp
  have hexp : ∀ ω, (a + M *ᵥ z ω) ⬝ᵥ (a + M *ᵥ z ω) = ∑ k, (a k + M k ⬝ᵥ z ω) ^ 2 := fun ω => by
    simp only [dotProduct, Pi.add_apply, mulVec, sq]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ => (hW k).integrable_sq]
  simp_rw [hcoord]
  rw [sum_add_distrib, ← mul_sum]
  simp only [dotProduct, sq]
  ring

end Moments

-- The sum of the squared entries of a symmetric idempotent matrix is its trace.
private theorem sum_sq_entries_eq_trace {P : Matrix (Fin n) (Fin n) ℝ} (hT : Pᵀ = P)
    (hPP : P * P = P) : ∑ k, ∑ i, P k i ^ 2 = P.trace := by
  conv_rhs => rw [← hPP]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [← Matrix.transpose_apply P i k, hT]

/-- **For white noise $w$ with level $\sigma$ on a probability space, a fixed mean
$m \in \mathbb{R}^n$ and the projection $P$ onto the span of an orthonormal family of $d$ vectors,
the error of the least-squares fit, $|P(m + w) - m|^2$, equals $|m - Pm|^2 + |Pw|^2$, and its mean
is $|m - Pm|^2 + d \sigma^2$: the squared bias plus the sum of the variances.**

Let $w$ have coordinates of mean $0$ with $E w_i w_j = \sigma^2 [i = j]$, let $e_1, \dots, e_d$ be
orthonormal and $P = \sum_k e_k e_k^\top$. Then:

1. $|P(m + w) - m|^2 = |m - Pm|^2 + |Pw|^2$ for every outcome;
2. the coordinate $(P(m + w))_i$ has mean $(Pm)_i$, so its bias is $(Pm)_i - m_i$;
3. the variances of the coordinates of $P(m + w)$ add up to $d \sigma^2$;
4. $E |P(m + w) - m|^2 = |m - Pm|^2 + d \sigma^2$.

Source: derived here, except that item 4 is, coordinate by coordinate, the decomposition of the mean
squared error of $(P(m + w))_i$ as an estimate of $m_i$ into its variance plus its squared bias,
which the proof uses: G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury, 2002,
equation (7.3.1) (not read; unverified). Items 1 to 3, and the sum $d \sigma^2$ of the variances,
are derived here. -/
theorem fit_error [IsProbabilityMeasure μ] {σ : ℝ} {w : Ω → Fin n → ℝ}
    (hw : IsWhiteNoise μ σ w) (e : Fin d → Fin n → ℝ)
    (he : ∀ k l, e k ⬝ᵥ e l = if k = l then 1 else 0) (m : Fin n → ℝ) :
    let P := projMatrix e
    (∀ ω, (P *ᵥ (m + w ω) - m) ⬝ᵥ (P *ᵥ (m + w ω) - m) =
      (m - P *ᵥ m) ⬝ᵥ (m - P *ᵥ m) + (P *ᵥ w ω) ⬝ᵥ (P *ᵥ w ω)) ∧
    (∀ i, ∫ ω, (P *ᵥ (m + w ω)) i ∂μ = (P *ᵥ m) i) ∧
    ∑ i, variance (fun ω => (P *ᵥ (m + w ω)) i) μ = d * σ ^ 2 ∧
    ∫ ω, (P *ᵥ (m + w ω) - m) ⬝ᵥ (P *ᵥ (m + w ω) - m) ∂μ =
      (m - P *ᵥ m) ⬝ᵥ (m - P *ᵥ m) + d * σ ^ 2 := by
  intro P
  obtain ⟨hL2, hmean, hsecond⟩ := hw
  obtain ⟨hT, hPP, htr, -, -, hproj⟩ := projMatrix_spec e he
  have hsq : ∑ k, ∑ i, P k i ^ 2 = d := (sum_sq_entries_eq_trace hT hPP).trans htr
  have hsplit : ∀ ω, P *ᵥ (m + w ω) - m = (P *ᵥ m - m) + P *ᵥ w ω := fun ω => by
    rw [mulVec_add]
    abel
  have hcoord : ∀ ω i, (P *ᵥ (m + w ω)) i = (P *ᵥ m) i + P i ⬝ᵥ w ω := fun ω i => by
    rw [mulVec_add, Pi.add_apply]
    rfl
  refine ⟨fun ω => ?_, fun i => ?_, ?_, ?_⟩
  · exact fit_sq_eq he m (w ω)
  · simp_rw [hcoord]
    rw [integral_add (integrable_const _) ((memLp_dotProduct hL2 (P i)).integrable one_le_two),
      integral_dotProduct_eq_zero hL2 hmean, integral_const]
    simp
  · simp_rw [hcoord, variance_const_add_dotProduct hL2 hmean hsecond, ← mul_sum]
    simp only [dotProduct, ← sq]
    rw [hsq]
    ring
  · simp_rw [hsplit]
    rw [integral_affine_sq hL2 hmean hsecond, hsq,
      show P *ᵥ m - m = -(m - P *ᵥ m) by abel, neg_dotProduct, dotProduct_neg, neg_neg]
    ring

-- The old and the fresh noise, stacked into one vector, again have mean zero and raw second
-- moments `σ² [i = j]`.
private theorem stacked_moments {σ : ℝ} {w w' : Ω → Fin n → ℝ}
    (hw : IsWhiteNoise μ σ w) (hw' : IsWhiteNoise μ σ w')
    (hcross : ∀ i j, ∫ ω, w ω i * w' ω j ∂μ = 0) :
    (∀ i, MemLp (fun ω => Sum.elim (w ω) (w' ω) i) 2 μ) ∧
    (∀ i, ∫ ω, Sum.elim (w ω) (w' ω) i ∂μ = 0) ∧
    ∀ i j, ∫ ω, Sum.elim (w ω) (w' ω) i * Sum.elim (w ω) (w' ω) j ∂μ =
      if i = j then σ ^ 2 else 0 := by
  obtain ⟨h1, h2, h3⟩ := hw
  obtain ⟨h1', h2', h3'⟩ := hw'
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · cases i with
    | inl a => exact h1 a
    | inr a => exact h1' a
  · cases i with
    | inl a => exact h2 a
    | inr a => exact h2' a
  · cases i with
    | inl a =>
      cases j with
      | inl b => simpa using h3 a b
      | inr b => simpa using hcross a b
    | inr a =>
      cases j with
      | inl b =>
        simp only [Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ite_false]
        simpa [mul_comm] using hcross b a
      | inr b => simpa using h3' a b

-- The sum of the squared entries of `1 - S`.
private theorem sum_sq_one_sub (S : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, ((1 - S : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 =
      n - 2 * S.trace + ∑ i, ∑ j, S i j ^ 2 := by
  have h : ∀ i j, ((1 - S : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 =
      (if i = j then 1 - 2 * S i j else 0) + S i j ^ 2 := fun i j => by
    rw [Matrix.sub_apply, Matrix.one_apply]
    split_ifs <;> ring
  simp_rw [h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_sub_distrib]
  simp [Matrix.trace, mul_sum]

/-- **For old and fresh noise $w$, $w'$ that are white with the same level $\sigma$ and
uncorrelated with each other on a probability space, a fixed mean $m$ and any matrix $S$, the mean
error of $S y$ on fresh targets $y' = m + w'$ exceeds the mean training error on $y = m + w$ by
$2 \sigma^2 \operatorname{tr} S$.**

Let $w$ and $w'$ have coordinates of mean $0$ with
$E w_i w_j = E w'_i w'_j = \sigma^2 [i = j]$ and $E w_i w'_j = 0$, put $y = m + w$ and
$y' = m + w'$, and let the training error be $|y - Sy|^2$ and the error on fresh targets be
$|y' - Sy|^2$, both sums over the $n$ targets. Then:

1. $E |y - Sy|^2 = |m - Sm|^2 + \sigma^2 \sum_{i, j} ((I - S)_{ij})^2$;
2. $E |y' - Sy|^2 = |m - Sm|^2 + \sigma^2 (n + \sum_{i, j} S_{ij}^2)$;
3. $E |y' - Sy|^2 - E |y - Sy|^2 = 2 \sigma^2 \operatorname{tr} S$.

So, when $\sigma^2$ is known, $|y - Sy|^2 + 2 \sigma^2 \operatorname{tr} S$ has the mean of the
error on fresh targets.

Source: items 1 and 2 are, coordinate by coordinate, the decomposition of a mean squared error into
a variance plus a squared bias, which the proof uses: G. Casella and R. L. Berger, *Statistical
Inference*, 2nd ed., Duxbury, 2002, equation (7.3.1). Item 3 is the optimism $2 \sigma^2
\operatorname{tr} S$ of the training error of a linear smoother $S$, summed over the $n$ points with
fixed inputs and new responses: T. Hastie, R. Tibshirani and J. Friedman, *The Elements of
Statistical Learning*, 2nd ed., Springer, 2009 (12th printing), Section 7.4, equations
(7.21)–(7.24), p. 229, Section 7.6, pp. 232–233, and Exercises 7.4–7.5, pp. 258–259. Since $E |y' -
Sy|^2 = E |Sy - m|^2 + n \sigma^2$, it is also the unbiasedness of the statistic $C_L = |y -
Sy|^2/\sigma^2 - n + 2 \operatorname{tr} S$ for $E |Sy - m|^2/\sigma^2$: C. L. Mallows, *Some
comments on $C_p$*, Technometrics 15 (1973), 661–675. For noise $w$ with the law $N(0, I)$ and fresh
noise $w'$ of the same law independent of it, item 3 also follows (not formalized) from Stein's
unbiased risk estimate for the estimator $y + g(y)$ of $m$ with $g(y) = (S - I) y$: C. M. Stein,
*Estimation of the mean of a multivariate normal distribution*, Ann. Statist. 9 (1981), 1135–1151.
Derived here: the values of the variances in items 1 and 2, with their proofs. -/
theorem smoother_optimism [IsProbabilityMeasure μ] {σ : ℝ} {w w' : Ω → Fin n → ℝ}
    (hw : IsWhiteNoise μ σ w) (hw' : IsWhiteNoise μ σ w')
    (hcross : ∀ i j, ∫ ω, w ω i * w' ω j ∂μ = 0) (m : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    let train := ∫ ω, (m + w ω - S *ᵥ (m + w ω)) ⬝ᵥ (m + w ω - S *ᵥ (m + w ω)) ∂μ
    let fresh := ∫ ω, (m + w' ω - S *ᵥ (m + w ω)) ⬝ᵥ (m + w' ω - S *ᵥ (m + w ω)) ∂μ
    train = (m - S *ᵥ m) ⬝ᵥ (m - S *ᵥ m) +
      σ ^ 2 * ∑ i, ∑ j, ((1 - S : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 ∧
    fresh = (m - S *ᵥ m) ⬝ᵥ (m - S *ᵥ m) + σ ^ 2 * (n + ∑ i, ∑ j, S i j ^ 2) ∧
    fresh - train = 2 * σ ^ 2 * S.trace := by
  intro train fresh
  obtain ⟨hL2, hmean, hsecond⟩ := stacked_moments hw hw' hcross
  let z : Ω → Fin n ⊕ Fin n → ℝ := fun ω => Sum.elim (w ω) (w' ω)
  let Mt : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun k => Sum.elim ((1 - S) k) 0
  let Mf : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.of fun k => Sum.elim (-S k) ((1 : Matrix (Fin n) (Fin n) ℝ) k)
  have hMt : ∀ ω, m + w ω - S *ᵥ (m + w ω) = (m - S *ᵥ m) + Mt *ᵥ z ω := fun ω => by
    ext k
    simp [Mt, z, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.sub_apply, Matrix.one_apply,
      sub_mul, sum_sub_distrib, mul_add, sum_add_distrib]
    ring
  have hMf : ∀ ω, m + w' ω - S *ᵥ (m + w ω) = (m - S *ᵥ m) + Mf *ᵥ z ω := fun ω => by
    ext k
    simp [Mf, z, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, mul_add,
      sum_add_distrib]
    ring
  have htrain : train = (m - S *ᵥ m) ⬝ᵥ (m - S *ᵥ m) +
      σ ^ 2 * ∑ i, ∑ j, ((1 - S : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 := by
    change ∫ ω, _ ∂μ = _
    simp_rw [hMt]
    rw [integral_affine_sq hL2 hmean hsecond]
    simp [Mt, Fintype.sum_sum_type]
  have hfresh : fresh = (m - S *ᵥ m) ⬝ᵥ (m - S *ᵥ m) + σ ^ 2 * (n + ∑ i, ∑ j, S i j ^ 2) := by
    change ∫ ω, _ ∂μ = _
    simp_rw [hMf]
    rw [integral_affine_sq hL2 hmean hsecond]
    simp [Mf, Fintype.sum_sum_type, Matrix.one_apply, sum_add_distrib, -mul_eq_mul_left_iff]
    ring
  refine ⟨htrain, hfresh, ?_⟩
  rw [htrain, hfresh, sum_sq_one_sub]
  ring

/-- **For old and fresh noise that are white with the same level $\sigma$ and uncorrelated on a
probability space, a fixed mean $m$ and the projections $P$, $P'$ onto spans $V \subseteq V'$ of
orthonormal families of $d$ and $d'$ vectors, the least-squares fit on $V$ has mean training error
$|m - Pm|^2 + (n - d) \sigma^2$ and mean error on fresh targets $|m - Pm|^2 + (n + d) \sigma^2$; the
training error on $V'$ is at most that on $V$, while the mean error on fresh targets is smaller on
$V'$ if and only if $|P'm - Pm|^2 > (d' - d) \sigma^2$.**

Let $w$ and $w'$ have coordinates of mean $0$ with $E w_i w_j = E w'_i w'_j = \sigma^2 [i = j]$ and
$E w_i w'_j = 0$, put $y = m + w$ and $y' = m + w'$, and let $e_1, \dots, e_d$ and
$e'_1, \dots, e'_{d'}$ be orthonormal families with spans $V \subseteq V'$,
$P = \sum_k e_k e_k^\top$ and $P' = \sum_k e'_k e'^\top_k$. Then:

1. $E |y - Py|^2 = |m - Pm|^2 + (n - d) \sigma^2$;
2. $E |y' - Py|^2 = |m - Pm|^2 + (n + d) \sigma^2$;
3. $|y - P'y|^2 \le |y - Py|^2$ for every outcome;
4. $E |y' - P'y|^2 < E |y' - Py|^2$ if and only if $(d' - d) \sigma^2 < |P'm - Pm|^2$.

Source: items 1 and 2 are, coordinate by coordinate, decompositions of mean squared errors into
variances plus squared biases, which the proof uses: G. Casella and R. L. Berger, *Statistical
Inference*, 2nd ed., Duxbury, 2002, equation (7.3.1). The difference $2 d \sigma^2$ of items 2 and 1
is the optimism of the projection on a space of dimension $d$, summed over the $n$ points with fixed
inputs and new responses: T. Hastie, R. Tibshirani and J. Friedman, *The Elements of Statistical
Learning*, 2nd ed., Springer, 2009 (12th printing), Section 7.4, equations (7.21)–(7.24), p. 229,
Section 7.6, pp. 232–233, and Exercises 7.4–7.5, pp. 258–259; it is also the correction of the $C_p$
criterion: C. L. Mallows, *Some comments on $C_p$*, Technometrics 15 (1973), 661–675. Item 3 is, for
the design whose columns are $e'_1, \dots, e'_{d'}$, a case of the statement that least-squares
fitted values are the orthogonal projection onto the column space: Rodríguez, *Generalized Linear
Models*, lecture notes, Princeton University, 2007, §§2.2.1 and 2.9.1, for the full-rank case.
Derived here: the values in items 1 and 2, and item 4, with their proofs. -/
theorem nested_fits [IsProbabilityMeasure μ] {σ : ℝ} {w w' : Ω → Fin n → ℝ}
    (hw : IsWhiteNoise μ σ w) (hw' : IsWhiteNoise μ σ w')
    (hcross : ∀ i j, ∫ ω, w ω i * w' ω j ∂μ = 0) (m : Fin n → ℝ)
    (e : Fin d → Fin n → ℝ) (he : ∀ k l, e k ⬝ᵥ e l = if k = l then 1 else 0)
    {d' : ℕ} (e' : Fin d' → Fin n → ℝ) (he' : ∀ k l, e' k ⬝ᵥ e' l = if k = l then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range e) ≤ Submodule.span ℝ (Set.range e')) :
    let P := projMatrix e
    let P' := projMatrix e'
    let train := fun Q : Matrix (Fin n) (Fin n) ℝ =>
      ∫ ω, (m + w ω - Q *ᵥ (m + w ω)) ⬝ᵥ (m + w ω - Q *ᵥ (m + w ω)) ∂μ
    let fresh := fun Q : Matrix (Fin n) (Fin n) ℝ =>
      ∫ ω, (m + w' ω - Q *ᵥ (m + w ω)) ⬝ᵥ (m + w' ω - Q *ᵥ (m + w ω)) ∂μ
    train P = (m - P *ᵥ m) ⬝ᵥ (m - P *ᵥ m) + (n - d) * σ ^ 2 ∧
    fresh P = (m - P *ᵥ m) ⬝ᵥ (m - P *ᵥ m) + (n + d) * σ ^ 2 ∧
    (∀ ω, (m + w ω - P' *ᵥ (m + w ω)) ⬝ᵥ (m + w ω - P' *ᵥ (m + w ω)) ≤
      (m + w ω - P *ᵥ (m + w ω)) ⬝ᵥ (m + w ω - P *ᵥ (m + w ω))) ∧
    (fresh P' < fresh P ↔ (d' - d) * σ ^ 2 < (P' *ᵥ m - P *ᵥ m) ⬝ᵥ (P' *ᵥ m - P *ᵥ m)) := by
  intro P P' train fresh
  obtain ⟨hT, hPP, htr, -, -, hproj⟩ := projMatrix_spec e he
  obtain ⟨hT', hPP', htr', -, -, hproj'⟩ := projMatrix_spec e' he'
  have hvals : ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (k : ℕ), Qᵀ = Q → Q * Q = Q → Q.trace = k →
      train Q = (m - Q *ᵥ m) ⬝ᵥ (m - Q *ᵥ m) + (n - k) * σ ^ 2 ∧
      fresh Q = (m - Q *ᵥ m) ⬝ᵥ (m - Q *ᵥ m) + (n + k) * σ ^ 2 := by
    intro Q k hQT hQQ hQtr
    obtain ⟨h1, h2, -⟩ := smoother_optimism hw hw' hcross m Q
    have hsq : ∑ i, ∑ j, Q i j ^ 2 = k := (sum_sq_entries_eq_trace hQT hQQ).trans hQtr
    refine ⟨?_, ?_⟩
    · change ∫ ω, _ ∂μ = _
      rw [h1, sum_sq_one_sub, hsq, hQtr]
      ring
    · change ∫ ω, _ ∂μ = _
      rw [h2, hsq]
      ring
  obtain ⟨htrainP, hfreshP⟩ := hvals P d hT hPP htr
  obtain ⟨-, hfreshP'⟩ := hvals P' d' hT' hPP' htr'
  refine ⟨htrainP, hfreshP, fun ω => ?_, ?_⟩
  · exact ((hproj' (m + w ω)).2 _ (hsub ((hproj (m + w ω)).1))).2
  · have hmem : P' *ᵥ m - P *ᵥ m ∈ Submodule.span ℝ (Set.range e') :=
      Submodule.sub_mem _ (hproj' m).1 (hsub (hproj m).1)
    have h0 := ((hproj' m).2 _ hmem).1
    have hpyth : (m - P *ᵥ m) ⬝ᵥ (m - P *ᵥ m) =
        (m - P' *ᵥ m) ⬝ᵥ (m - P' *ᵥ m) + (P' *ᵥ m - P *ᵥ m) ⬝ᵥ (P' *ᵥ m - P *ᵥ m) := by
      have hsplit : m - P *ᵥ m = (m - P' *ᵥ m) + (P' *ᵥ m - P *ᵥ m) := by abel
      rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, h0,
        dotProduct_comm (P' *ᵥ m - P *ᵥ m) (m - P' *ᵥ m), h0]
      ring
    rw [hfreshP, hfreshP', hpyth]
    constructor <;> intro h <;> linarith

end MathlibExt.Probability.Statistics.LinearModel.TrainingError
