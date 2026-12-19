/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import MathlibExt.InformationTheory.ScalarGaussianKL
import MathlibExt.InformationTheory.ConditionalKLDivergence

namespace InformationTheory

open Real Finset ProbabilityTheory MeasureTheory
open scoped ENNReal NNReal

namespace AutoregressivePath

-- Last coordinate of a path, `0` for the empty path.
def lastVal : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, x => x (Fin.last m)

lemma measurable_lastVal (n : ℕ) : Measurable (lastVal n) := by
  cases n with
  | zero => exact measurable_const
  | succ m => exact measurable_pi_apply _

-- The transition kernel `x ↦ N(a · x_last, 1)`.
noncomputable def transition (a : ℝ) (n : ℕ) : Kernel (Fin n → ℝ) ℝ where
  toFun x := gaussianReal (a * lastVal n x) 1
  measurable' := measurable_gaussianReal.comp
    (((measurable_lastVal n).const_mul a).prodMk measurable_const)

instance (a : ℝ) (n : ℕ) : IsMarkovKernel (transition a n) :=
  ⟨fun x => by change IsProbabilityMeasure (gaussianReal _ _); infer_instance⟩

-- Append a value at the end of a path.
def snocEquiv (n : ℕ) : (Fin n → ℝ) × ℝ ≃ᵐ (Fin (n + 1) → ℝ) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm

lemma lastVal_snocEquiv (n : ℕ) (x : Fin n → ℝ) (y : ℝ) :
    lastVal (n + 1) (snocEquiv n (x, y)) = y := by
  simp [snocEquiv, lastVal, MeasurableEquiv.prodComm]

end AutoregressivePath

open AutoregressivePath

/-- **Path law of a Gaussian autoregression.** For a real slope $a$, `pathLaw a n` is the
probability measure on $\mathbb R^n$ (paths $(x_1,\dots,x_n)$) built from the transition
$x_t\sim\mathcal N(ax_{t-1},1)$ with $x_0=0$: `pathLaw a 0` is the point mass on the empty
path, and `pathLaw a (n+1)` is the image of `pathLaw a n` composed with the kernel
$x\mapsto\mathcal N(a\,x_n,1)$ (read $x_0=0$ when $n=0$) under appending the new value to the
path.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.2, p. 660, defines $P_\theta$ as the law of
$(X_1,\dots,X_n)$ for $X_0=0$, $X_t=\theta X_{t-1}+Z_t$ with independent standard Gaussian
$Z_t$; here that law is encoded through its transition kernel. -/
public noncomputable def pathLaw (a : ℝ) : (n : ℕ) → Measure (Fin n → ℝ)
  | 0 => Measure.dirac 0
  | n + 1 => ((pathLaw a n) ⊗ₘ transition a n).map (snocEquiv n)

public instance (a : ℝ) (n : ℕ) : IsProbabilityMeasure (pathLaw a n) := by
  induction n with
  | zero => unfold pathLaw; infer_instance
  | succ n ih =>
    unfold pathLaw
    exact (Measure.isProbabilityMeasure_map_iff (snocEquiv n).measurable.aemeasurable).2
      inferInstance

private lemma lintegral_sq_gaussianReal (m : ℝ) :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂gaussianReal m 1 = ENNReal.ofReal (1 + m ^ 2) := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := m) (v := 1) 2)
  rw [variance_id_gaussianReal] at h
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal, NNReal.coe_one] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y : ℝ => y ^ 2)
    (by simpa using (memLp_id_gaussianReal (μ := m) (v := 1) 2).integrable_sq)
    (ae_of_all _ fun y => sq_nonneg y)]
  congr 1; linarith

private lemma lintegral_lastVal_sq (a : ℝ) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (lastVal n x ^ 2) ∂pathLaw a n =
      ENNReal.ofReal (∑ k ∈ range n, (a ^ 2) ^ k) := by
  induction n with
  | zero => simp [pathLaw, lastVal]
  | succ n ih =>
    unfold pathLaw
    rw [lintegral_map_equiv, Measure.lintegral_compProd]
    · have hl : ∀ x y, lastVal (n + 1) (snocEquiv n (x, y)) = y := lastVal_snocEquiv n
      simp_rw [hl]
      change ∫⁻ x, ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂gaussianReal (a * lastVal n x) 1 ∂_ = _
      simp only [lintegral_sq_gaussianReal]
      have e x : ENNReal.ofReal (1 + (a * lastVal n x) ^ 2) =
          1 + ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (lastVal n x ^ 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (by positivity)]
        ring_nf
      simp only [e]
      rw [lintegral_add_left measurable_const, lintegral_const_mul _
        ((measurable_lastVal n).pow_const 2).ennreal_ofReal, ih]
      simp only [lintegral_const, measure_univ, mul_one]
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (by positivity), sum_range_succ', pow_zero]
      congr 1
      simp_rw [pow_succ', ← mul_sum]
      ring
    · exact (((measurable_lastVal (n + 1)).comp (snocEquiv n).measurable).pow_const
        2).ennreal_ofReal

private lemma klDiv_transition (a b : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    klDiv (transition a n x) (transition b n x) =
      ENNReal.ofReal ((a - b) ^ 2 / 2) * ENNReal.ofReal (lastVal n x ^ 2) := by
  change klDiv (gaussianReal _ 1) (gaussianReal _ 1) = _
  rw [MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal _ _ _ _ one_pos one_pos,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp [MathlibExt.InformationTheory.ScalarGaussianKL.scalarGaussianKLReal]
  ring

private theorem klDiv_pathLaw (n : ℕ) (a b : ℝ) :
    klDiv (pathLaw a n) (pathLaw b n) =
      ENNReal.ofReal ((a - b) ^ 2 * (∑ j ∈ range n, ∑ k ∈ range j, (a ^ 2) ^ k) / 2) := by
  induction n with
  | zero => simp [pathLaw, klDiv_self]
  | succ n ih =>
    unfold pathLaw
    rw [klDiv_map_measurableEquiv, klDiv_compProd_eq_add, ih, klDiv_compProd_eq_lintegral]
    simp only [klDiv_transition]
    rw [lintegral_const_mul _ ((measurable_lastVal n).pow_const 2).ennreal_ofReal,
      lintegral_lastVal_sq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), sum_range_succ]
    congr 1
    ring

private theorem sum_eq_source (n : ℕ) (a : ℝ) :
    ∑ j ∈ range n, ∑ k ∈ range j, (a ^ 2) ^ k =
      ∑ t ∈ Ico 1 n, a ^ (2 * t - 2) * ((n : ℝ) - t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hs : ∑ k ∈ range n, (a ^ 2) ^ k = ∑ t ∈ Ico 1 n, a ^ (2 * t - 2) + a ^ (2 * n - 2) := by
      rw [← sum_Ico_succ_top (by omega : 1 ≤ n), sum_Ico_eq_sum_range]
      refine sum_congr (by simp) fun k _ => ?_
      rw [← pow_mul]; congr 1; omega
    rw [hs, sum_Ico_succ_top (by omega : 1 ≤ n)]
    have h2 : ∑ t ∈ Ico 1 n, a ^ (2 * t - 2) * (((n + 1 : ℕ) : ℝ) - t) =
        ∑ t ∈ Ico 1 n, a ^ (2 * t - 2) * ((n : ℝ) - t) + ∑ t ∈ Ico 1 n, a ^ (2 * t - 2) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun t _ => ?_; push_cast; ring
    rw [h2]; push_cast; ring

/-- **Divergence between the path laws of a Gaussian autoregression.** For real slopes $a,b$ and
$n$ observations, the Kullback–Leibler divergence from `pathLaw b n` to `pathLaw a n` is
$(a-b)^2J_n(a)/2$, where $J_n(a)=\sum_{j=0}^{n-1}\sum_{k=0}^{j-1}a^{2k}$ (empty inner sum at
$j=0$). Moreover $J_n(a)=\sum_{t=1}^{n-1}a^{2t-2}(n-t)$, the weighted sum the source displays
for the Fisher information; that $J_n(a)$ is the Fisher information is not proved here.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.2, displayed Fisher information for scalar system
identification, p. 660. The exercise asks for $D(P_\theta\|P_{\theta'})$ in the zero-start,
unit-noise Gaussian autoregression and displays the weighted sum. The closed form of the
divergence and the equality of the nested sum with the displayed sum are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem autoregressive_path_information (n : ℕ) (a b : ℝ) :
    let J := ∑ j ∈ range n, ∑ k ∈ range j, (a ^ 2) ^ k
    klDiv (pathLaw a n) (pathLaw b n) = ENNReal.ofReal ((a - b) ^ 2 * J / 2) ∧
      J = ∑ t ∈ Ico 1 n, a ^ (2 * t - 2) * ((n : ℝ) - t) :=
  ⟨klDiv_pathLaw n a b, sum_eq_source n a⟩

/-- **Nested one-step log-ratio integral of a Gaussian autoregression.** Fix real slopes $a,b$
and $n$ steps. Let $V(b)$ be the iterated integral that starts at $x=0$ and, at each of the $n$
steps, integrates against $y\sim\mathcal N(ax,1)$ the log-ratio of the unit-variance normal
densities with means $ax$ and $bx$ at $y$, plus the remaining iterated integral at $y$. Then
$V(b)=(a-b)^2J_n(a)/2$ with $J_n(a)=\sum_{j=0}^{n-1}\sum_{k=0}^{j-1}a^{2k}$, $V$ has derivative
$(b-a)J_n(a)$ at every $b$, and its derivative has derivative $J_n(a)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.2, displayed Fisher information for scalar system
identification, p. 660. This iterated integral is a step towards
`autoregressive_path_information`; its closed form and the two derivatives are derived here. -/
public theorem iterated_log_ratio_integral (n : ℕ) (a : ℝ) :
    let V := fun b : ℝ => Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 0) (fun _ f x =>
      ∫ y, log (gaussianPDFReal (a * x) 1 y / gaussianPDFReal (b * x) 1 y) +
        f y ∂gaussianReal (a * x) 1) n 0
    let J := ∑ j ∈ range n, ∑ k ∈ range j, (a ^ 2) ^ k
    (∀ b, V b = (a - b) ^ 2 * J / 2) ∧ (∀ b, HasDerivAt V ((b - a) * J) b) ∧
      (∀ b, HasDerivAt (deriv V) J b) := by
  intro V J
  let A := fun j => ∑ k ∈ range j, (a^2)^k
  let B := fun j => ∑ k ∈ range j, A k
  have next j : A (j+1)=1+a^2*A j := by
    dsimp only [A]
    rw [sum_range_succ']
    simp_rw [pow_succ',← mul_sum]
    ring
  have mean (s : ℝ) : (∫ y, y ∂gaussianReal s 1) = s := integral_id_gaussianReal
  have second (s : ℝ) : (∫ y, y^2 ∂gaussianReal s 1)=1+s^2 := by
    have h := variance_eq_sub (memLp_id_gaussianReal (μ := s) (v := 1) 2)
    rw [variance_id_gaussianReal] at h
    simp only [Pi.pow_apply,id_eq,integral_id_gaussianReal,NNReal.coe_one] at h
    linarith
  have poly s (u v w : ℝ) : (∫ y, u+v*y+w*y^2 ∂gaussianReal s 1)=u+v*s+w*(1+s^2) := by
    have i1 : Integrable (fun y : ℝ => v*y) (gaussianReal s 1) :=
      ((memLp_id_gaussianReal (μ := s) (v := 1) 1).integrable (by norm_num)).const_mul _
    have i2 : Integrable (fun y : ℝ => w*y^2) (gaussianReal s 1) :=
      (memLp_id_gaussianReal (μ := s) (v := 1) 2).integrable_sq.const_mul _
    have j1 : Integrable (fun y : ℝ => u+v*y) (gaussianReal s 1) := (integrable_const _).add i1
    rw [integral_add j1 i2,integral_add (integrable_const _) i1,integral_const_mul,
      integral_const_mul,mean,second,integral_const]; simp
  have ratio s t y : log (gaussianPDFReal s 1 y / gaussianPDFReal t 1 y) =
      (s-t)*y + (t^2-s^2)/2 := by
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one]
    rw [mul_div_mul_left _ _ (inv_ne_zero (sqrt_pos.mpr (by positivity)).ne'),
      log_div (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]; ring
  have calcV b : V b=(a-b)^2*J/2 := by
    let F := fun j => Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 0) (fun _ f x =>
      ∫ y, log (gaussianPDFReal (a*x) 1 y/gaussianPDFReal (b*x) 1 y)+f y ∂gaussianReal (a*x) 1) j
    have eq : ∀ j x, F j x = (a-b)^2/2*(A j*x^2+B j) := by
      intro j; induction j with
      | zero => intro x; simp [F,A,B]
      | succ j ih =>
        intro x
        change (∫ y, log (gaussianPDFReal _ _ y/gaussianPDFReal _ _ y)+F j y ∂gaussianReal _ _) = _
        simp_rw [ratio,ih]; let c := (a-b)^2/2
        have e y : (a*x-b*x)*y+((b*x)^2-(a*x)^2)/2+(a-b)^2/2*(A j*y^2+B j)=
            (((b*x)^2-(a*x)^2)/2+c*B j)+(a*x-b*x)*y+(c*A j)*y^2 := by dsimp [c]; ring
        simp_rw [e,poly,next,show B (j+1)=B j+A j from sum_range_succ _ _]; dsimp [c]; ring
    change F n 0=_; rw [eq]; change (a-b)^2/2*(A n*0^2+J)=(a-b)^2*J/2; ring
  have deriv1 b : HasDerivAt V ((b-a)*J) b := by
    rw [show V=fun b => (a-b)^2*J/2 from funext calcV]
    convert ((((hasDerivAt_id b).const_sub a).pow 2).mul_const J).div_const 2 using 1 <;> dsimp
    ring
  refine ⟨calcV,deriv1,?_⟩; intro b
  rw [show deriv V=fun b => (b-a)*J from funext fun b => (deriv1 b).deriv]
  simpa using ((hasDerivAt_id b).sub_const a).mul_const J

end InformationTheory
