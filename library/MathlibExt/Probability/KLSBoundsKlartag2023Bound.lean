/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLSLowerBound
public import MathlibExt.Probability.Geometry.KLSPoincareCheeger
public import MathlibExt.Probability.Geometry.StdGaussianInverseCheeger
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import MathlibExt.Probability.KLSBoundsKannanLovaszSimonovits1995Bound
public import MathlibExt.Probability.KLSBoundsLeeVempala2024Bound

import MathlibExt.MeasureTheory.Integral.PrekopaLeindler
import MathlibExt.Probability.FunctionalInequalities.QuadraticPrekopaLeindler
import MathlibExt.Probability.Geometry.KLSReverse.Boundary
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.Tilted

/-!
# Klartag's square-root-logarithmic bound on the KLS constant

The dimensional KLS constant $\psi_n$, the supremum of the inverse Cheeger constants of the
isotropic log-concave probability measures on $\mathbb{R}^n$, is at most a constant times
$\sqrt{\log n}$ for every $n \ge 2$.

## Main results

* `MathlibExt.Probability.KLS.klartag2023_bound`: there is $C > 0$ with
  $\psi_n \le C \sqrt{\log n}$ for all $n \ge 2$.

## Outline of the proof

Every other declaration of the module is a private step of the following proof.

1. *Improved Lichnerowicz inequality.* A bounded-support law that is log-concave with respect to a
  Gaussian weight of parameter $t$, and whose covariance is at most $L$, satisfies the Poincaré
  inequality with
  constant $\sqrt{L / t}$. We smooth the law by a small Gaussian. For a function that is almost
  extremal in the Poincaré inequality we compare its energy with the energies of its posterior
  average given a Gaussian observation, and of the Gaussian average of the latter. Both averages
  contract the variance of the components of the gradient, curvature lowers the energy further, and
  the mean gradient of an almost extremal function is controlled by the covariance. Letting the
  noise of the observation tend to zero gives the inequality.
2. *Localization without stochastic calculus.* For a law with bounded support we follow its tilts by
  $\langle c, x \rangle - t |x|^2 / 2$ as functions of $(c, t)$. By the first step the trace of the
  power $p$ of the covariance matrix, for $p$ of order $\log n$, stays under control until a time
  that depends on a parameter $\beta$. A maximum principle on the region where it does, with an
  explicit barrier, bounds the variance of a function $f$ under the initial law. We restrict an
  isotropic law to balls and let the radius tend to infinity. The result, for $n \ge 2$, is a weak
  Poincaré inequality: for every $\beta > 0$ the variance of $f$ is at most a constant times
  $(\log n + \beta) \int |\nabla f|^2$ plus $128 n e^{-\beta / 10} \sup |\nabla f|^2$.
3. *Averaging and logarithmic slopes.* One averaging step is a posterior average given a Gaussian
  observation followed by a Gaussian average. The Prékopa–Leindler inequality gives entropy bounds
  for the posterior laws. With them, averaging does not increase a bound for $|\nabla \log u|$, and
  after $k$ steps with noise $h$ a function with values in $[m, 1/2]$ ($m > 0$) satisfies
  $|\nabla \log u|^2 \le \frac{2}{k h} \log(1/u)$.
4. *No mass at large heights.* A density $u$ with $|\nabla \log u|$ at most a small multiple of
  $1/\sqrt{\log n}$ cannot carry most of its mass where it is large: by the weak Poincaré inequality
  one averaging step moves very little mass between the high and the low values, while finitely many
  averaging steps reduce the variance to at most $1$. Hence $\int w^2 \le 96 (\int w)^2$ for
  functions $w$ whose logarithm has a
  small slope.
5. *Functions with small support.* The squared norm of the averages of $f$ is log-convex in the
  number of steps. If the energy of $f$ is small, a positive part of the squared norm survives for
  a number of steps proportional to $\log(1/\int f)$. The averages then have a small logarithmic
  slope, and the third and fourth steps give a contradiction.
6. *Conclusion.* A dyadic decomposition of the values of a function around its median turns the
  fifth step into a Poincaré inequality with constant proportional to $\log n$. The comparison of
  the inverse Cheeger constant with the Poincaré constant gives the theorem.

## References

* B. Klartag, *Logarithmic bounds for isoperimetry and slices of convex sets*, Ars Inveniendi
  Analytica (2023), Paper No. 4, arXiv:2303.14938v1, Theorem 1.2.
-/

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-! ### Averages against posterior laws -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {h C : ℝ}
  {f g w : EuclideanSpace ℝ (Fin n) → ℝ}

/-- A real function on `ℝⁿ` that is continuous and bounded. -/
private def BddCont (f : E → ℝ) : Prop := Continuous f ∧ ∃ M, ∀ x, ‖f x‖ ≤ M

/-- A bounded `C¹` real function on `ℝⁿ` with bounded derivative. -/
private def Nice (f : E → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ (∃ M, ∀ x, ‖f x‖ ≤ M) ∧ ∃ L, ∀ x, ‖fderiv ℝ f x‖ ≤ L

private lemma Nice.bc (hf : Nice f) : BddCont f := ⟨hf.1.continuous, hf.2.1⟩

private lemma BddCont.mul (hf : BddCont f) (hg : BddCont g) : BddCont (fun x => f x * g x) := by
  obtain ⟨M, hM⟩ := hf.2
  obtain ⟨N, hN⟩ := hg.2
  refine ⟨hf.1.mul hg.1, M * N, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hM x) (hN x) (norm_nonneg _) ((norm_nonneg _).trans (hM x))

private lemma BddCont.sq (hf : BddCont f) : BddCont (fun x => f x ^ 2) := by
  simpa only [_root_.sq] using hf.mul hf

private lemma BddCont.memLp (hf : BddCont f) (μ : Measure E) [IsFiniteMeasure μ] : MemLp f 2 μ := by
  obtain ⟨M, hM⟩ := hf.2
  exact MemLp.of_bound hf.1.aestronglyMeasurable M (ae_of_all _ hM)

private lemma BddCont.integrable (hf : BddCont f) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable f μ :=
  (hf.memLp μ).integrable one_le_two

private lemma Nice.dir (hf : Nice f) (v : E) : BddCont (fun x => fderiv ℝ f x v) := by
  obtain ⟨L, hL⟩ := hf.2.2
  refine ⟨(hf.1.continuous_fderiv one_ne_zero).clm_apply continuous_const, L * ‖v‖, fun x => ?_⟩
  exact ((fderiv ℝ f x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg v))

private lemma Nice.normSq (hf : Nice f) : BddCont (fun x => ‖fderiv ℝ f x‖ ^ 2) := by
  obtain ⟨L, hL⟩ := hf.2.2
  refine BddCont.sq (f := fun x => ‖fderiv ℝ f x‖)
    ⟨(hf.1.continuous_fderiv one_ne_zero).norm, L, fun x => ?_⟩
  rw [norm_norm]
  exact hL x

private lemma linear_mem (hμ : Prior μ) (hh : 0 < h) (y v : E) :
    MemLp (fun x => ⟪v, x⟫) 2 (posterior μ h y) ∧
    ∀ s : ℝ, Integrable (fun x => exp (s * ⟪v, x⟫)) (posterior μ h y) := by
  have he (s : ℝ) : Integrable (fun x => exp (s * ⟪v, x⟫)) (posterior μ h y) := by
    rw [posterior, integrable_tilted_iff (hμ.integrable_tilt hh _)]
    refine (hμ.integrable_tilt hh (h⁻¹ • y + s • v)).congr (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, ← exp_add, shellTilt, inner_add_left, real_inner_smul_left]
    congr 1
    ring
  refine ⟨?_, he⟩
  have hm : 0 ∈ interior (integrableExpSet (fun x => ⟪v, x⟫) (posterior μ h y)) :=
    mem_interior_iff_mem_nhds.mpr (Filter.Eventually.of_forall he)
  simpa using memLp_of_mem_interior_integrableExpSet hm 2

/-- Under the midpoint inequality with modulus `h⁻¹`, where `h > 0`, a square-integrable linear
function `⟪v, ·⟫` with finite exponential moments has variance at most `h ‖v‖²`. -/
private lemma linear_variance {σ : Measure E} [IsProbabilityMeasure σ] (hm : MidpointBound σ h⁻¹)
    (hh : 0 < h) (v : E) (h₂ : MemLp (fun x => ⟪v, x⟫) 2 σ)
    (he : ∀ s : ℝ, Integrable (fun x => exp (s * ⟪v, x⟫)) σ) :
    Var[fun x => ⟪v, x⟫; σ] ≤ h * ‖v‖ ^ 2 := by
  let a := InnerProductSpace.toDual ℝ E v
  have hr : (fun z => ⟪v, z⟫) = ⇑a := funext fun u => by
    rw [show a = InnerProductSpace.toDual ℝ E v by rfl, InnerProductSpace.toDual_apply_apply]
  have ha : ∀ x, ‖fderiv ℝ (fun z => ⟪v, z⟫) x‖ = ‖v‖ := by
    intro x
    rw [hr, a.fderiv, LinearIsometryEquiv.norm_map]
  have hlin : ContDiff ℝ 1 (fun x => ⟪v, x⟫) := by
    rw [hr]
    exact a.contDiff
  have hp := variance_le_of_midpoint hm hh hlin h₂ ⟨‖v‖, fun x => (ha x).le⟩ he
  simpa only [ha, integral_const, probReal_univ, one_smul] using hp

/-- The posterior average of a bounded continuous function `f` is a `C¹` function of the
observation. Its derivative in the direction `v`, times `h`, is the posterior covariance of `f` and
`⟪v, ·⟫`, and its squared derivative norm, times `h`, is at most the posterior variance of `f`. -/
private lemma avg_grad (hμ : Prior μ) (hh : 0 < h) (hf : BddCont f) :
    ContDiff ℝ 1 (avg μ h f) ∧ (∀ y v, h * fderiv ℝ (avg μ h f) y v =
      cov[f, fun x => ⟪v, x⟫; posterior μ h y]) ∧
    ∀ y, h * ‖fderiv ℝ (avg μ h f) y‖ ^ 2 ≤ Var[f; posterior μ h y] := by
  have hc := hμ.smooth_avg hh hf.1 hf.2
  have hcov : ∀ y v, h * fderiv ℝ (avg μ h f) y v =
      cov[f, fun x => ⟪v, x⟫; posterior μ h y] := by
    intro y v
    have := hμ.prob hh y
    let p (s : ℝ) := y + s • v
    have hp : HasDerivAt p v 0 := by
      simpa only [one_smul, p] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y)
    have hp' : HasDerivAt (fun s => h⁻¹ • p s) (h⁻¹ • v) 0 := hp.const_smul h⁻¹
    have hraw (g : E → ℝ) (hg : BddCont g) : HasDerivAt (fun s => raw μ h g (h⁻¹ • p s))
        (h⁻¹ * raw μ h (fun x => g x * ⟪v, x⟫) (h⁻¹ • y)) 0 := by
      obtain ⟨hd, he⟩ := hμ.raw_smooth hh hg.1 hg.2
      have ht := (hd.differentiable_one (h⁻¹ • p 0)).hasFDerivAt.comp_hasDerivAt 0 hp'
      rw [map_smul, smul_eq_mul, he, show p 0 = y by simp [p]] at ht
      exact ht
    have ha := (hc.differentiable_one (p 0)).hasFDerivAt.comp_hasDerivAt 0 hp
    have hd := (hraw f hf).div (hraw (fun _ => 1) ⟨continuous_const, 1, by simp⟩)
      (hμ.raw_pos hh _).ne'
    have he : (avg μ h f ∘ p) = (fun s => raw μ h f (h⁻¹ • p s)) /
        (fun s => raw μ h (fun _ => 1) (h⁻¹ • p s)) := funext fun s => avg_eq_div _ _ _ _
    rw [he, show p 0 = y by simp [p]] at ha
    have hd' := ha.unique hd
    simp only [show p 0 = y by simp [p], one_mul] at hd'
    rw [hd', covariance_eq_sub (hf.memLp _) (linear_mem hμ hh y v).1]
    change _ = avg μ h (fun x => f x * ⟪v, x⟫) y - avg μ h f y * avg μ h (fun x => ⟪v, x⟫) y
    rw [avg_eq_div, avg_eq_div, avg_eq_div]
    have hz := (hμ.raw_pos hh (h⁻¹ • y)).ne'
    field_simp
  refine ⟨hc, hcov, fun y => ?_⟩
  have := hμ.prob hh y
  have hv := variance_nonneg f (posterior μ h y)
  have hb : ‖fderiv ℝ (avg μ h f) y‖ ≤ √(Var[f; posterior μ h y] / h) := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (sqrt_nonneg _) fun v hv' => ?_
    rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _), sq_abs,
      sq_sqrt (div_nonneg hv hh.le), le_div_iff₀ hh]
    obtain ⟨h₂, he⟩ := linear_mem hμ hh y v
    have ht := cov_sq_le (hf.memLp (posterior μ h y)) h₂
    have hl := linear_variance (hμ.midpoint h y) hh v h₂ he
    rw [hv', one_pow, mul_one] at hl
    rw [← hcov, mul_pow] at ht
    have hr := ht.trans (mul_le_mul_of_nonneg_left hl hv)
    apply le_of_mul_le_mul_right _ hh
    linarith
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [sq_sqrt (div_nonneg hv hh.le), le_div_iff₀ hh, mul_comm] at hs
  exact hs

private lemma avg_const (hμ : Prior μ) (hh : 0 < h) (a : ℝ) (y : E) :
    avg μ h (fun _ => a) y = a := by
  have := hμ.prob hh y
  simp [avg]

private lemma avg_mono (hμ : Prior μ) (hh : 0 < h) (hf : BddCont f) (hg : BddCont g)
    (hfg : ∀ x, f x ≤ g x) (y : E) : avg μ h f y ≤ avg μ h g y := by
  have := hμ.prob hh y
  exact integral_mono (hf.integrable _) (hg.integrable _) hfg

private lemma avg_bc (hμ : Prior μ) (hh : 0 < h) (hf : BddCont f) : BddCont (avg μ h f) := by
  obtain ⟨M, hM⟩ := hf.2
  refine ⟨(avg_grad hμ hh hf).1.continuous, M, fun y => ?_⟩
  have := hμ.prob hh y
  simpa [avg] using norm_integral_le_of_norm_le_const (μ := posterior μ h y) (ae_of_all _ hM)

/-- The posterior variance of a bounded continuous function as a difference of averages. -/
private lemma avg_var (hμ : Prior μ) (hh : 0 < h) (hf : BddCont f) (y : E) :
    Var[f; posterior μ h y] = avg μ h (fun x => f x ^ 2) y - avg μ h f y ^ 2 := by
  have := hμ.prob hh y
  exact variance_eq_sub (hf.memLp _)

private lemma avg_nice (hμ : Prior μ) (hh : 0 < h) (hf : BddCont f) : Nice (avg μ h f) := by
  obtain ⟨hc, -, hv⟩ := avg_grad hμ hh hf
  obtain ⟨N, hN⟩ := (avg_bc hμ hh hf.sq).2
  refine ⟨hc, (avg_bc hμ hh hf).2, √(N / h), fun y => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ hh]
  have h1 := hv y
  rw [avg_var hμ hh hf] at h1
  have h2 := (le_abs_self _).trans (hN y)
  linarith [sq_nonneg (avg μ h f y)]

/-- The posterior law satisfies the Poincaré inequality with constant `h` for bounded `C¹`
functions with bounded derivative. -/
private lemma avg_poincare (hμ : Prior μ) (hh : 0 < h) (hf : Nice f) (y : E) :
    Var[f; posterior μ h y] ≤ h * avg μ h (fun x => ‖fderiv ℝ f x‖ ^ 2) y := by
  have := hμ.prob hh y
  obtain ⟨M, hM⟩ := hf.2.1
  refine variance_le_of_midpoint (hμ.midpoint h y) hh hf.1 (hf.bc.memLp _) hf.2.2 (fun t => ?_)
  have hc := hf.1.continuous
  refine Integrable.of_bound (by fun_prop) (exp (|t| * M)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg t)

private lemma sum_basis_sq (b : OrthonormalBasis (Fin n) ℝ E) (l : E →L[ℝ] ℝ) :
    ∑ i, l (b i) ^ 2 = ‖l‖ ^ 2 := by
  have h := b.sum_sq_norm_inner_left ((InnerProductSpace.toDual ℝ E).symm l)
  simp only [InnerProductSpace.toDual_symm_apply, Real.norm_eq_abs, sq_abs,
    LinearIsometryEquiv.norm_map] at h
  exact h

end MathlibExt.Probability.ThinShell

end

/-! ### Two averaging steps and near-extremal functions -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {h C : ℝ}
  {f g w : EuclideanSpace ℝ (Fin n) → ℝ}

/-- For `h > 0`, the expectation of `f` at a `μ`-distributed point plus an independent centred
Gaussian vector whose covariance is `h` times the identity. -/
private noncomputable def noisy (μ : Measure E) (h : ℝ) (f : E → ℝ) : ℝ := ∫ x, avg volume h f x ∂μ

variable [IsProbabilityMeasure μ]

private lemma noisy_mono (hh : 0 < h) (hf : BddCont f) (hg : BddCont g) (hfg : ∀ x, f x ≤ g x) :
    noisy μ h f ≤ noisy μ h g :=
  integral_mono ((avg_bc prior_volume hh hf).integrable _)
    ((avg_bc prior_volume hh hg).integrable _) (avg_mono prior_volume hh hf hg hfg)

omit [IsProbabilityMeasure μ] in
private lemma avg_add' (hμ : Prior μ) (hh : 0 < h) (hf : BddCont f) (hg : BddCont g) (y : E) :
    avg μ h (fun x => f x + g x) y = avg μ h f y + avg μ h g y := by
  have := hμ.prob hh y
  exact integral_add (hf.integrable _) (hg.integrable _)

omit [IsProbabilityMeasure μ] in
private lemma avg_mul' (a : ℝ) (y : E) : avg μ h (fun x => a * f x) y = a * avg μ h f y :=
  integral_const_mul _ _

private lemma noisy_add (hh : 0 < h) (hf : BddCont f) (hg : BddCont g) :
    noisy μ h (fun x => f x + g x) = noisy μ h f + noisy μ h g := by
  unfold noisy
  simp_rw [avg_add' prior_volume hh hf hg]
  exact integral_add ((avg_bc prior_volume hh hf).integrable _)
    ((avg_bc prior_volume hh hg).integrable _)

omit [IsProbabilityMeasure μ] in
private lemma noisy_const_mul (a : ℝ) : noisy μ h (fun x => a * f x) = a * noisy μ h f := by
  unfold noisy
  simp_rw [avg_mul']
  exact integral_const_mul _ _

private lemma noisy_avg (hμ : Prior μ) (hh : 0 < h) (hf : BddCont f) :
    noisy μ h (avg μ h f) = ∫ x, f x ∂μ := by
  have h1 := adjoint hμ hh hf.1 hf.2 (g := fun _ => 1) continuous_const ⟨1, by simp⟩
  simp only [avg_const prior_volume hh, mul_one] at h1
  exact h1.symm

/-- If `μ` satisfies a Poincaré inequality with constant `C`, then Gaussian averaging of a bounded
continuous function lowers the variance at least by the factor `C / (C + h)`. -/
private lemma contract_avg (hh : 0 < h) (hC : 0 < C)
    (hP : ∀ f : E → ℝ, Nice f → Var[f; μ] ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) (hg : BddCont g) :
    (C + h) * Var[avg volume h g; μ] ≤ C * (noisy μ h (fun x => g x ^ 2) - noisy μ h g ^ 2) := by
  have hn := avg_nice prior_volume hh hg
  have h1 := hP _ hn
  have h2 : h * ∫ x, ‖fderiv ℝ (avg volume h g) x‖ ^ 2 ∂μ ≤
      noisy μ h (fun x => g x ^ 2) - ∫ x, avg volume h g x ^ 2 ∂μ := by
    unfold noisy
    rw [← integral_const_mul, ← integral_sub ((avg_bc prior_volume hh hg.sq).integrable _)
      (hn.bc.sq.integrable _)]
    refine integral_mono (hn.normSq.integrable _ |>.const_mul _)
      (((avg_bc prior_volume hh hg.sq).integrable _).sub (hn.bc.sq.integrable _)) fun x => ?_
    have := (avg_grad prior_volume hh hg).2.2 x
    rwa [avg_var prior_volume hh hg] at this
  have h3 : Var[avg volume h g; μ] = (∫ x, avg volume h g x ^ 2 ∂μ) - noisy μ h g ^ 2 :=
    variance_eq_sub (hn.bc.memLp _)
  have h4 := mul_le_mul_of_nonneg_left h1 hh.le
  have h5 := mul_le_mul_of_nonneg_left h2 hC.le
  rw [h3] at h4 ⊢
  linarith

/-- If `μ` satisfies a Poincaré inequality with constant `C`, then posterior averaging of a
bounded continuous function lowers the variance at least by the factor `C / (C + h)`. -/
private lemma contract_adj (hμ : Prior μ) (hh : 0 < h) (hC : 0 < C)
    (hP : ∀ f : E → ℝ, Nice f → Var[f; μ] ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) (hw : BddCont w) :
    (C + h) * (noisy μ h (fun y => avg μ h w y ^ 2) - (∫ x, w x ∂μ) ^ 2) ≤ C * Var[w; μ] := by
  have hu := avg_bc hμ hh hw
  have hs := avg_bc prior_volume hh hu
  have h1 := contract_avg (μ := μ) hh hC hP hu
  rw [noisy_avg hμ hh hw] at h1
  have h2 : cov[w, avg volume h (avg μ h w); μ] =
      noisy μ h (fun y => avg μ h w y ^ 2) - (∫ x, w x ∂μ) ^ 2 := by
    rw [covariance_eq_sub (hw.memLp _) (hs.memLp _)]
    have h3 := adjoint hμ hh hw.1 hw.2 hu.1 hu.2
    have h4 : (∫ x, avg volume h (avg μ h w) x ∂μ) = ∫ x, w x ∂μ := noisy_avg hμ hh hw
    simp only [Pi.mul_apply, h3, h4, noisy, sq]
  have h5 := cov_sq_le (hw.memLp μ) (hs.memLp μ)
  rw [h2] at h5
  set v := noisy μ h (fun y => avg μ h w y ^ 2) - (∫ x, w x ∂μ) ^ 2
  have hw0 := variance_nonneg w μ
  rcases le_or_gt v 0 with hv | hv
  · have := mul_nonneg hC.le hw0
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ C + h) hv
    linarith
  · refine le_of_mul_le_mul_right ?_ hv
    have h6 := mul_le_mul_of_nonneg_left h1 hw0
    have h7 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ C + h)
    linarith

/-- The function `(k + 1) sin (⟪v, x⟫ / (k + 1))`, which approximates `⟪v, x⟫`, is bounded and `C¹`
with bounded derivative, and its derivative is `cos (⟪v, x⟫ / (k + 1)) ⟪v, ·⟫`. -/
private lemma sin_nice (v : E) (k : ℕ) : Nice (fun x => ((k : ℝ) + 1) * sin (⟪v, x⟫ / (k + 1))) ∧
    (∀ x, fderiv ℝ (fun x => ((k : ℝ) + 1) * sin (⟪v, x⟫ / (k + 1))) x =
      cos (⟪v, x⟫ / (k + 1)) • InnerProductSpace.toDual ℝ E v) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hd (x : E) : HasFDerivAt (fun x => ((k : ℝ) + 1) * sin (⟪v, x⟫ / (k + 1)))
      (cos (⟪v, x⟫ / (k + 1)) • InnerProductSpace.toDual ℝ E v) x := by
    have h1 : HasFDerivAt (fun x => ⟪v, x⟫ / ((k : ℝ) + 1))
        (((k : ℝ) + 1)⁻¹ • InnerProductSpace.toDual ℝ E v) x := by
      have := ((InnerProductSpace.toDual ℝ E v).hasFDerivAt (x := x)).const_mul ((k : ℝ) + 1)⁻¹
      simpa only [InnerProductSpace.toDual_apply_apply, div_eq_inv_mul] using this
    have h2 := (h1.sin).const_mul ((k : ℝ) + 1)
    convert h2 using 1
    ext z
    simp
    field_simp
  refine ⟨⟨?_, ⟨k + 1, fun x => ?_⟩, ‖v‖, fun x => ?_⟩, fun x => (hd x).fderiv⟩
  · have hi : ContDiff ℝ 1 (fun x : E => ⟪v, x⟫) := contDiff_const.inner ℝ contDiff_id
    fun_prop
  · rw [norm_mul, Real.norm_of_nonneg hk.le]
    exact mul_le_of_le_one_right hk.le (abs_sin_le_one _)
  · rw [(hd x).fderiv, norm_smul, LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg v) (abs_cos_le_one _)

private lemma sin_scaled_abs (k : ℕ) (a : ℝ) : |((k : ℝ) + 1) * sin (a / (k + 1))| ≤ |a| := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [abs_mul, abs_of_pos hk]
  calc _ ≤ (k + 1) * |a / (k + 1)| := mul_le_mul_of_nonneg_left abs_sin_le_abs hk.le
    _ = |a| := by rw [abs_div, abs_of_pos hk]; field_simp

private lemma sin_scaled_tendsto (a : ℝ) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * sin (a / (k + 1))) atTop (𝓝 a) := by
  have h1 : HasDerivAt (fun s => sin (a * s)) a 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).const_mul a).sin
    simpa using this
  have h2 := h1.tendsto_slope_zero_right
  have h3 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => by simp only [mem_Ioi]; positivity⟩
  refine (h2.comp h3).congr fun k => ?_
  simp [div_eq_mul_inv]

/-- A Poincaré inequality for bounded `C¹` functions with bounded derivative holds also for the sum
of such a function and a square-integrable linear function. -/
private lemma poincare_add_linear
    (hP : ∀ f : E → ℝ, Nice f → Var[f; μ] ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)
    (hf : Nice f) (v : E) (hv : MemLp (fun x => ⟪v, x⟫) 2 μ) :
    Var[fun x => f x + ⟪v, x⟫; μ] ≤
      C * ∫ x, ‖fderiv ℝ f x + InnerProductSpace.toDual ℝ E v‖ ^ 2 ∂μ := by
  let l (k : ℕ) (x : E) := ((k : ℝ) + 1) * sin (⟪v, x⟫ / (k + 1))
  let u (k : ℕ) (x : E) := f x + l k x
  obtain ⟨M, hM⟩ := hf.2.1
  obtain ⟨L, hL⟩ := hf.2.2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hl (k) : Nice (l k) := (sin_nice v k).1
  have hdu (k x) : fderiv ℝ (u k) x =
      fderiv ℝ f x + cos (⟪v, x⟫ / (k + 1)) • InnerProductSpace.toDual ℝ E v := by
    rw [← (sin_nice v k).2 x]
    exact fderiv_add (hf.1.differentiable_one x) ((hl k).1.differentiable_one x)
  have hdb (k x) : ‖fderiv ℝ (u k) x‖ ≤ L + ‖v‖ := by
    rw [hdu]
    refine (norm_add_le _ _).trans (add_le_add (hL x) ?_)
    rw [norm_smul, LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg v) (abs_cos_le_one _)
  have hu (k) : Nice (u k) := by
    obtain ⟨N, hN⟩ := (hl k).2.1
    exact ⟨hf.1.add (hl k).1, ⟨M + N, fun x => (norm_add_le _ _).trans (add_le_add (hM x) (hN x))⟩,
      L + ‖v‖, hdb k⟩
  have hub (k x) : ‖u k x‖ ≤ M + |⟪v, x⟫| :=
    (norm_add_le _ _).trans (add_le_add (hM x) (sin_scaled_abs k _))
  have hut (x) : Tendsto (fun k => u k x) atTop (𝓝 (f x + ⟪v, x⟫)) :=
    tendsto_const_nhds.add (sin_scaled_tendsto _)
  have hbm : MemLp (fun x => M + |⟪v, x⟫|) 2 μ := (memLp_const M).add hv.abs
  have hi : Tendsto (fun k => ∫ x, u k x ∂μ) atTop (𝓝 (∫ x, f x + ⟪v, x⟫ ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ (fun k => (hu k).1.continuous.aestronglyMeasurable)
      (hbm.integrable one_le_two) (fun k => ae_of_all _ (hub k)) (ae_of_all _ hut)
  have hi₂ : Tendsto (fun k => ∫ x, u k x ^ 2 ∂μ) atTop (𝓝 (∫ x, (f x + ⟪v, x⟫) ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun k => ((hu k).1.continuous.pow 2).aestronglyMeasurable) hbm.integrable_sq
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (hut x).pow 2)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hub k x) 2
  have hE : Tendsto (fun k => ∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖fderiv ℝ f x + InnerProductSpace.toDual ℝ E v‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (L + ‖v‖) ^ 2)
      (fun k => (hu k).normSq.1.aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hdb k x) 2
    · simp_rw [hdu]
      have hc : Tendsto (fun k : ℕ => cos (⟪v, x⟫ / ((k : ℝ) + 1))) atTop (𝓝 1) := by
        rw [← cos_zero]
        refine (continuous_cos.tendsto 0).comp ?_
        have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul ⟪v, x⟫
        simpa [div_eq_mul_inv] using this
      have := (tendsto_const_nhds (x := fderiv ℝ f x)).add
        (hc.smul_const (InnerProductSpace.toDual ℝ E v))
      rw [one_smul] at this
      exact this.norm.pow 2
  have hfl : MemLp (fun x => f x + ⟪v, x⟫) 2 μ := (hf.bc.memLp μ).add hv
  rw [variance_eq_sub hfl]
  refine le_of_tendsto_of_tendsto' (hi₂.sub (hi.pow 2)) (hE.const_mul C) fun k => ?_
  have hk := hP _ (hu k)
  rwa [variance_eq_sub ((hu k).bc.memLp μ)] at hk

/-- Suppose that `μ` satisfies a Poincaré inequality with constant `C > 0` and that every linear
function `⟪v, ·⟫` is square-integrable with variance at most `L ‖v‖²`. Write `F` for the energy of
`f` and `m` for its mean gradient. Then `√(C ‖m‖²) ≤ √(L F) + √(C F - Var f)`, so the mean gradient
is small when `f` is almost extremal. -/
private lemma mean_grad_le {L : ℝ} (hC : 0 < C)
    (hP : ∀ f : E → ℝ, Nice f → Var[f; μ] ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)
    (hlin : ∀ v : E, MemLp (fun x => ⟪v, x⟫) 2 μ ∧ Var[fun x => ⟪v, x⟫; μ] ≤ L * ‖v‖ ^ 2)
    (hL : 0 ≤ L) (hf : Nice f) :
    √(C * ∑ i, (∫ x, fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i) ∂μ) ^ 2) ≤
      √(L * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) + √((C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) - Var[f; μ]) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let F := ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ
  let m : E := ∑ i, (∫ x, fderiv ℝ f x (e i) ∂μ) • e i
  let b := ∑ i, (∫ x, fderiv ℝ f x (e i) ∂μ) ^ 2
  have hF : 0 ≤ F := integral_nonneg fun _ => sq_nonneg _
  have hfm (v : E) : ∫ x, fderiv ℝ f x v ∂μ = ⟪m, v⟫ := by
    have hv : ∀ x, fderiv ℝ f x v = ∑ i, ⟪e i, v⟫ * fderiv ℝ f x (e i) := by
      intro x
      conv_lhs => rw [← e.sum_repr v]
      simp only [map_sum, map_smul, smul_eq_mul, e.repr_apply_apply]
    simp_rw [hv]
    rw [integral_finsetSum _ (fun i _ => ((hf.dir (e i)).integrable μ).const_mul _)]
    simp only [integral_const_mul, m, sum_inner, real_inner_smul_left]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hmm : ‖m‖ ^ 2 = b := by
    rw [← real_inner_self_eq_norm_sq, ← hfm m]
    simp only [m, map_sum, map_smul, smul_eq_mul]
    rw [integral_finsetSum _ (fun i _ => ((hf.dir (e i)).integrable μ).const_mul _)]
    simp only [integral_const_mul, b, sq]
  obtain ⟨hm₂, hmv⟩ := hlin m
  have hfl := hf.bc.memLp μ
  let ζ := cov[f, fun x => ⟪m, x⟫; μ]
  have hquad (s : ℝ) : 0 ≤ (C * b) * (s * s) + (2 * (C * b - ζ)) * s + (C * F - Var[f; μ]) := by
    have hs : MemLp (fun x => ⟪s • m, x⟫) 2 μ := (hlin (s • m)).1
    have h1 := poincare_add_linear hP hf (s • m) hs
    have h2 : Var[fun x => f x + ⟪s • m, x⟫; μ] =
        Var[f; μ] + 2 * s * ζ + s ^ 2 * Var[fun x => ⟪m, x⟫; μ] := by
      have h3 : (fun x => ⟪s • m, x⟫) = fun x => s * ⟪m, x⟫ :=
        funext fun x => real_inner_smul_left _ _ _
      have h4 : (fun x => f x + ⟪s • m, x⟫) = f + fun x => ⟪s • m, x⟫ := rfl
      rw [h4, variance_add hfl hs, h3, covariance_const_mul_right, variance_const_mul]
      ring
    have h5 : (∫ x, ‖fderiv ℝ f x + InnerProductSpace.toDual ℝ E (s • m)‖ ^ 2 ∂μ) =
        F + 2 * s * b + s ^ 2 * b := by
      have h6 (x : E) : ‖fderiv ℝ f x + InnerProductSpace.toDual ℝ E (s • m)‖ ^ 2 =
          ‖fderiv ℝ f x‖ ^ 2 + 2 * s * fderiv ℝ f x m + s ^ 2 * ‖m‖ ^ 2 := by
        have h7 : fderiv ℝ f x =
            InnerProductSpace.toDual ℝ E ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)) := by
          simp
        have h8 : fderiv ℝ f x m =
            ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x), m⟫ := by
          rw [InnerProductSpace.toDual_symm_apply]
        rw [h8]
        conv_lhs => rw [h7]
        rw [← map_add, LinearIsometryEquiv.norm_map, norm_add_sq_real, real_inner_smul_right,
          norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, LinearIsometryEquiv.norm_map]
        ring
      simp_rw [h6]
      have i1 := hf.normSq.integrable μ
      have i2 : Integrable (fun x => 2 * s * fderiv ℝ f x m) μ :=
        ((hf.dir m).integrable μ).const_mul _
      have i3 : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2 + 2 * s * fderiv ℝ f x m) μ := i1.add i2
      rw [integral_add i3 (integrable_const _), integral_add i1 i2, integral_const_mul, hfm,
        real_inner_self_eq_norm_sq, integral_const, probReal_univ, one_smul, hmm]
    rw [h2, h5] at h1
    have h9 : 0 ≤ s ^ 2 * Var[fun x => ⟪m, x⟫; μ] := mul_nonneg (sq_nonneg _) (variance_nonneg _ _)
    linarith
  have hb : 0 ≤ C * b := mul_nonneg hC.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hA : 0 ≤ C * F - Var[f; μ] := sub_nonneg.mpr (hP f hf)
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  have hB : C * b - ζ ≤ √(C * F - Var[f; μ]) * √(C * b) := by
    rw [← sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hζ : ζ ≤ √(L * F) * √(C * b) := by
    rw [← sqrt_mul (mul_nonneg hL hF)]
    refine Real.le_sqrt_of_sq_le ((cov_sq_le hfl hm₂).trans ?_)
    rw [hmm] at hmv
    calc _ ≤ (C * F) * (L * b) := mul_le_mul (hP f hf) hmv (variance_nonneg _ _) (by positivity)
      _ = _ := by ring
  rcases (sqrt_nonneg (C * b)).eq_or_lt with h0 | h0
  · change √(C * b) ≤ _
    rw [← h0]
    positivity
  · refine le_of_mul_le_mul_right ?_ h0
    change √(C * b) * √(C * b) ≤ _
    rw [mul_self_sqrt hb]
    linarith

end MathlibExt.Probability.ThinShell

end

/-! ### The curvature gain -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {h C : ℝ}
  {f g w : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Under the midpoint inequality with nonnegative modulus, the fourth moment of the distance to a
point is at most `576` times the square of the second moment, when both are finite. -/
private lemma fourth_moment {σ : Measure E} [IsProbabilityMeasure σ] {t : ℝ}
    (hm : MidpointBound σ t) (ht : 0 ≤ t) (a : E) (h₂ : Integrable (fun x => ‖x - a‖ ^ 2) σ)
    (h₄ : Integrable (fun x => (‖x - a‖ ^ 2) ^ 2) σ) :
    ∫ x, (‖x - a‖ ^ 2) ^ 2 ∂σ ≤ 576 * (∫ x, ‖x - a‖ ^ 2 ∂σ) ^ 2 := by
  refine hm.integral_sq_le ht (by fun_prop) (fun x => sq_nonneg _) h₂ h₄ fun x y => ?_
  have h1 : x - a = (2 : ℝ) • ((1 / 2 : ℝ) • (x + y) - a) - (y - a) := by module
  have h2 : ‖x - a‖ ≤ 2 * ‖(1 / 2 : ℝ) • (x + y) - a‖ + ‖y - a‖ := by
    rw [h1]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith [sq_nonneg (2 * ‖(1 / 2 : ℝ) • (x + y) - a‖ - ‖y - a‖)]

/-- The mean vector of a posterior law. -/
private noncomputable def pmean (μ : Measure E) (h : ℝ) (y : E) : E :=
  ∑ i, (∫ x, ⟪EuclideanSpace.basisFun (Fin n) ℝ i, x⟫ ∂posterior μ h y) •
    EuclideanSpace.basisFun (Fin n) ℝ i

private lemma posterior_exp_norm (hμ : Prior μ) (hh : 0 < h) (y : E) :
    ∀ k : ℕ, Integrable (fun x => ‖x‖ ^ k) (posterior μ h y) := by
  have hp := hμ.prob hh y
  intro k
  rw [posterior, integrable_tilted_iff (hμ.integrable_tilt hh _)]
  have ha : 0 < h⁻¹ / 4 := by positivity
  refine (((hμ.2.2 (h⁻¹ / 4) ha).const_mul (k.factorial * exp (h * (‖h⁻¹ • y‖ + 1) ^ 2)))).mono'
    (by unfold shellTilt; fun_prop) (ae_of_all _ fun x => ?_)
  rw [smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _), norm_pow, norm_norm]
  have h1 := pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) k
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : exp (shellTilt (h⁻¹ • y) h⁻¹ x) * exp ‖x‖ ≤
      exp (h * (‖h⁻¹ • y‖ + 1) ^ 2) * exp (-(h⁻¹ / 4) * ‖x‖ ^ 2) := by
    rw [← exp_add, ← exp_add, exp_le_exp, shellTilt]
    have h3 := real_inner_le_norm (h⁻¹ • y) x
    set v := ‖h⁻¹ • y‖
    have h4 : 0 ≤ h * ((v + 1) - h⁻¹ / 2 * ‖x‖) ^ 2 := by positivity
    have h5 : h * ((v + 1) - h⁻¹ / 2 * ‖x‖) ^ 2 =
        h * (v + 1) ^ 2 - (v + 1) * ‖x‖ + h⁻¹ / 4 * ‖x‖ ^ 2 := by field_simp; ring
    rw [h5] at h4
    linarith
  calc _ ≤ exp (shellTilt (h⁻¹ • y) h⁻¹ x) * (exp ‖x‖ * k.factorial) :=
        mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    _ ≤ _ := by nlinarith [(Nat.cast_nonneg (α := ℝ) k.factorial)]

private lemma posterior_second (hμ : Prior μ) (hh : 0 < h) (y : E) :
    ∫ x, ‖x - pmean μ h y‖ ^ 2 ∂posterior μ h y ≤ n * h := by
  have hp := hμ.prob hh y
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let σ := posterior μ h y
  have he (i : Fin n) : ∀ x : E, ⟪e i, x - pmean μ h y⟫ = ⟪e i, x⟫ - ∫ z, ⟪e i, z⟫ ∂σ := by
    intro x
    rw [inner_sub_right]
    congr 1
    simp only [pmean, inner_sum, real_inner_smul_right]
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, e.norm_eq_one]; simp [e, σ]
    · intro j _ hj
      rw [e.inner_eq_zero hj.symm, mul_zero]
    · simp
  have hs (x : E) : ‖x - pmean μ h y‖ ^ 2 = ∑ i, (⟪e i, x⟫ - ∫ z, ⟪e i, z⟫ ∂σ) ^ 2 := by
    rw [← e.sum_sq_norm_inner_right]
    exact Finset.sum_congr rfl fun i _ => by rw [he, Real.norm_eq_abs, sq_abs]
  simp_rw [hs]
  have hl (i : Fin n) := linear_mem hμ hh y (e i)
  have hi (i : Fin n) : Integrable (fun x => (⟪e i, x⟫ - ∫ z, ⟪e i, z⟫ ∂σ) ^ 2) σ :=
    ((hl i).1.sub (memLp_const _)).integrable_sq
  rw [integral_finsetSum _ (fun i _ => hi i)]
  calc _ = ∑ i, Var[fun x => ⟪e i, x⟫; σ] :=
        Finset.sum_congr rfl fun i _ => (variance_eq_integral (hl i).1.aemeasurable).symm
    _ ≤ ∑ _i : Fin n, h := Finset.sum_le_sum fun i _ => by
        have := linear_variance (hμ.midpoint h y) hh (e i) (hl i).1 (hl i).2
        rwa [e.norm_eq_one, one_pow, mul_one] at this
    _ = _ := by simp

/-- The field `G` acts as the gradient of the potential of `μ`: it satisfies the integration by
parts formula for every posterior law, and near each point `a` it is affine with linear part `B a`,
up to an error at most `M ‖p‖ ‖x - a‖²` in the direction `p`. The quadratic form of `B a` is bounded
below by `κ > 0`. -/
private structure Curv (μ : Measure E) (κ M : ℝ) (G : E → E) (B : E → E → E) : Prop where
  pos : 0 < κ
  nonneg : 0 ≤ M
  cont : Continuous G
  low : ∀ a p, κ * ‖p‖ ^ 2 ≤ ⟪p, B a p⟫
  rem : ∀ a p x, |⟪p, G x - G a⟫ - ⟪B a p, x - a⟫| ≤ M * ‖p‖ * ‖x - a‖ ^ 2
  parts : ∀ h, 0 < h → ∀ f, Nice f → ∀ y v, ∫ x, fderiv ℝ f x v ∂posterior μ h y =
    h⁻¹ * cov[f, fun x => ⟪v, x⟫; posterior μ h y] + cov[f, fun x => ⟪v, G x⟫; posterior μ h y]

variable {κ M : ℝ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- The gain from curvature at one observation `y`: the squared norm of the posterior average of
the gradient is at least `1 + 2 h κ` times that of the gradient of the posterior average, up to an
explicit error. -/
private lemma curvature_point (hμ : Prior μ) (hG : Curv μ κ M G B) (hh : 0 < h) (hf : Nice f)
    (y : E) :
    (1 + 2 * h * κ) * ‖fderiv ℝ (avg μ h f) y‖ ^ 2 -
        48 * M * n * h * (√(Var[f; posterior μ h y]) * ‖fderiv ℝ (avg μ h f) y‖) ≤
      ∑ i, avg μ h (fun x => fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i)) y ^ 2 := by
  have hp := hμ.prob hh y
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let σ := posterior μ h y
  let L := fderiv ℝ (avg μ h f) y
  let p := (InnerProductSpace.toDual ℝ E).symm L
  let a := pmean μ h y
  have hpn : ‖p‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ _
  have hLv (v : E) : L v = ⟪p, v⟫ := (InnerProductSpace.toDual_symm_apply).symm
  have hcov (v : E) : cov[f, fun x => ⟪v, x⟫; σ] = h * ⟪p, v⟫ := by
    rw [← hLv]
    exact ((avg_grad hμ hh hf.bc).2.1 y v).symm
  have hfm : MemLp f 2 σ := hf.bc.memLp σ
  have hpow := posterior_exp_norm hμ hh y
  have hlin (v : E) : MemLp (fun x => ⟪v, x⟫) 2 σ := (linear_mem hμ hh y v).1
  let R (x : E) := ⟪p, G x - G a⟫ - ⟪B a p, x - a⟫
  have hGc := hG.cont
  have hRc : Continuous R := by unfold R; fun_prop
  have hq2 : Integrable (fun x => ‖x - a‖ ^ 2) σ := by
    refine (((hpow 2).const_mul 2).add (integrable_const (2 * ‖a‖ ^ 2))).mono'
      (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [norm_sub_le x a, norm_nonneg (x - a), sq_nonneg (‖x‖ - ‖a‖)]
  have hq4 : Integrable (fun x => (‖x - a‖ ^ 2) ^ 2) σ := by
    refine (((hpow 4).const_mul 8).add (integrable_const (8 * ‖a‖ ^ 4))).mono'
      (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
    have h1 : ‖x - a‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
      nlinarith [norm_sub_le x a, norm_nonneg (x - a), sq_nonneg (‖x‖ - ‖a‖)]
    have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖a‖ ^ 2)]
  have hR2 : ∀ x, R x ^ 2 ≤ (M * ‖p‖) ^ 2 * (‖x - a‖ ^ 2) ^ 2 := by
    intro x
    rw [← mul_pow, ← sq_abs (R x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hG.rem a p x) 2
  have hRm : MemLp R 2 σ := by
    rw [memLp_two_iff_integrable_sq hRc.aestronglyMeasurable]
    refine (hq4.const_mul ((M * ‖p‖) ^ 2)).mono' (hRc.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hR2 x
  have hRv : Var[R; σ] ≤ (M * ‖p‖ * (24 * (n * h))) ^ 2 := by
    have h1 : Var[R; σ] ≤ ∫ x, R x ^ 2 ∂σ := variance_le_expectation_sq hRc.aestronglyMeasurable
    have h2 : (∫ x, R x ^ 2 ∂σ) ≤ (M * ‖p‖) ^ 2 * ∫ x, (‖x - a‖ ^ 2) ^ 2 ∂σ := by
      rw [← integral_const_mul]
      exact integral_mono hRm.integrable_sq (hq4.const_mul _) hR2
    have h3 := fourth_moment (hμ.midpoint h y) (inv_nonneg.mpr hh.le) a hq2 hq4
    have h4 := pow_le_pow_left₀ (integral_nonneg fun x => sq_nonneg _)
      (posterior_second hμ hh y) 2
    have h5 : (∫ x, (‖x - a‖ ^ 2) ^ 2 ∂σ) ≤ 576 * (n * h) ^ 2 := by
      refine h3.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))
    calc _ ≤ (M * ‖p‖) ^ 2 * (576 * (n * h) ^ 2) :=
          h1.trans (h2.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)))
      _ = _ := by ring
  have hcR : |cov[f, R; σ]| ≤ √(Var[f; σ]) * (M * ‖p‖ * (24 * (n * h))) := by
    rw [← Real.sqrt_sq (show 0 ≤ M * ‖p‖ * (24 * (n * h)) by have := hG.nonneg; positivity),
      ← sqrt_mul (variance_nonneg _ _)]
    refine Real.abs_le_sqrt ((cov_sq_le hfm hRm).trans ?_)
    exact mul_le_mul_of_nonneg_left hRv (variance_nonneg _ _)
  have hcG : cov[f, fun x => ⟪p, G x⟫; σ] = h * ⟪p, B a p⟫ + cov[f, R; σ] := by
    have h1 : (fun x => ⟪p, G x⟫) =
        fun x => ((fun x => ⟪B a p, x⟫) + R) x + (⟪p, G a⟫ - ⟪B a p, a⟫) := by
      funext x
      simp only [R, inner_sub_right, Pi.add_apply]
      ring
    rw [h1, covariance_add_const_right ((hlin _).add hRm |>.integrable one_le_two),
      covariance_add_right hfm (hlin _) hRm, hcov]
  have hdot : ∑ i, avg μ h (fun x => fderiv ℝ f x (e i)) y * ⟪p, e i⟫ =
      ‖p‖ ^ 2 + cov[f, fun x => ⟪p, G x⟫; σ] := by
    have h1 := hG.parts h hh f hf y p
    rw [hcov, real_inner_self_eq_norm_sq, inv_mul_cancel_left₀ hh.ne'] at h1
    rw [← h1]
    have h2 : ∀ x, fderiv ℝ f x p = ∑ i, fderiv ℝ f x (e i) * ⟪p, e i⟫ := by
      intro x
      conv_lhs => rw [← e.sum_repr p]
      simp only [map_sum, map_smul, smul_eq_mul, e.repr_apply_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, real_inner_comm]
    simp_rw [h2]
    rw [integral_finsetSum _ (fun i _ => ((hf.dir (e i)).integrable σ).mul_const _)]
    simp only [integral_mul_const, avg, σ]
  have hpp : ∑ i, ⟪p, e i⟫ ^ 2 = ‖p‖ ^ 2 := by
    rw [← e.sum_sq_norm_inner_left]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have hsum : 2 * (∑ i, avg μ h (fun x => fderiv ℝ f x (e i)) y * ⟪p, e i⟫) - ‖p‖ ^ 2 ≤
      ∑ i, avg μ h (fun x => fderiv ℝ f x (e i)) y ^ 2 := by
    rw [← hpp, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => by
      nlinarith [sq_nonneg (avg μ h (fun x => fderiv ℝ f x (e i)) y - ⟪p, e i⟫)]
  rw [hdot, hcG] at hsum
  have h6 := mul_le_mul_of_nonneg_left (hG.low a p) hh.le
  have h7 := neg_abs_le cov[f, R; σ]
  change (1 + 2 * h * κ) * ‖L‖ ^ 2 - 48 * M * n * h * (√(Var[f; σ]) * ‖L‖) ≤ _
  rw [← hpn]
  linarith

end MathlibExt.Probability.ThinShell

end

/-! ### A scalar inequality -/

section

open Real Set Filter
open scoped Topology

namespace MathlibExt.Probability.ThinShell

private lemma scalar_core {C L κ K s h β b b' Q G₀ F V V' : ℝ} (hC : 0 < C) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (hs : 0 < s) (hh : h = s * s) (hKs : K * s < 2 * κ)
    (hβ : β = √L * √(1 + K * h * s) + s * √(C * K * s + h + 2))
    (hP : 0 < (C + h) * (1 + 2 * h * κ - K * h * s) * ((C + h) * (C - h ^ 2 - 2 * h)) - C ^ 3 -
      C * h * (√L + h) ^ 2 - C ^ 2 * ((C + h) * (K * h * s)) -
      (C + h) * (1 + 2 * h * κ - K * h * s) * h * β ^ 2)
    (hF : 0 ≤ F) (hb' : 0 ≤ b')
    (h1 : (1 + 2 * h * κ - K * h * s) * G₀ ≤ Q + K * h * s) (h2 : (C + h) * Q ≤ C + h * b)
    (h3 : (C + h) * F ≤ C * G₀ + h * b') (hb1 : b ≤ 1) (hbF : b' ≤ F) (h4 : V' ≤ C * F)
    (h5 : C - h ^ 2 ≤ V) (h6 : V - 2 * h ≤ V') (h7 : √(C * b) ≤ √L + √(C - V))
    (h8 : √(C * b') ≤ √(L * F) + √(C * F - V')) (hb0 : 0 ≤ b) : False := by
  have hh0 : 0 < h := hh ▸ mul_pos hs hs
  have hCh : 0 < C + h := by linarith
  have hKhs : 0 ≤ K * h * s := by positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + 2 * h * κ - K * h * s := ⟨_, rfl⟩
  rw [← hD] at h1 hP
  have hD1 : 1 ≤ D := by
    have := mul_nonneg hh0.le (sub_nonneg.mpr hKs.le)
    rw [hD]
    linarith
  have hD0 : 0 < D := by linarith
  have hQ : Q ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ hCh
    have := mul_le_mul_of_nonneg_left hb1 hh0.le
    linarith
  have hFG : F ≤ G₀ := by
    refine le_of_mul_le_mul_left ?_ hC
    have := mul_le_mul_of_nonneg_left hbF hh0.le
    linarith
  have hG0 : 0 ≤ G₀ := hF.trans hFG
  have hG1 : G₀ ≤ 1 + K * h * s := by
    have := mul_le_mul_of_nonneg_right hD1 hG0
    linarith
  have hF1 := hFG.trans hG1
  have h7' : C * b ≤ (√L + h) ^ 2 := by
    have h9 : √(C - V) ≤ h := by
      rw [Real.sqrt_le_left hh0.le]
      linarith
    have h10 := pow_le_pow_left₀ (sqrt_nonneg _) (h7.trans (add_le_add_right h9 _)) 2
    rwa [sq_sqrt (by positivity)] at h10
  have h8' : C * b' ≤ β ^ 2 := by
    have h9 : √(L * F) ≤ √L * √(1 + K * h * s) := by
      rw [← sqrt_mul hL]
      exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left hF1 hL)
    have h10 : √(C * F - V') ≤ s * √(C * K * s + h + 2) := by
      rw [show s * √(C * K * s + h + 2) = √(s ^ 2 * (C * K * s + h + 2)) by
        rw [sqrt_mul (sq_nonneg s), sqrt_sq hs.le]]
      refine sqrt_le_sqrt ?_
      have h12 := mul_le_mul_of_nonneg_left hF1 hC.le
      have h13 : s ^ 2 * (C * K * s + h + 2) = C * (K * h * s) + h ^ 2 + 2 * h := by
        rw [hh]
        ring
      rw [h13]
      linarith
    have h11 := pow_le_pow_left₀ (sqrt_nonneg _) (h8.trans (add_le_add h9 h10)) 2
    rwa [sq_sqrt (by positivity), ← hβ] at h11
  have g1 : (C + h) * V' ≤ C * (C * G₀ + h * b') := by
    have e1 := mul_le_mul_of_nonneg_left h4 hCh.le
    have e2 := mul_le_mul_of_nonneg_left h3 hC.le
    linarith
  have g2 : (C + h) * D * ((C + h) * (C - h ^ 2 - 2 * h)) ≤
      (C + h) * D * (C * (C * G₀ + h * b')) := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ g1) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hCh.le
  have g3 : C ^ 2 * ((C + h) * (D * G₀)) ≤ C ^ 2 * (C + h * b + (C + h) * (K * h * s)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left h1 hCh.le
    linarith
  have g4 : C * h * (C * b) ≤ C * h * (√L + h) ^ 2 :=
    mul_le_mul_of_nonneg_left h7' (by positivity)
  have g5 : (C + h) * D * h * (C * b') ≤ (C + h) * D * h * β ^ 2 :=
    mul_le_mul_of_nonneg_left h8' (by positivity)
  linarith

/-- If `L < κ C²`, then for some `h > 0` with `h² < C` the inequalities satisfied by an almost
extremal function of unit energy are contradictory. -/
private lemma scalar_limit {C L κ K : ℝ} (hC : 0 < C) (hL : 0 ≤ L) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hgap : L < κ * C ^ 2) : ∃ h : ℝ, 0 < h ∧ h ^ 2 < C ∧
    ∀ b b' Q G₀ F V V' : ℝ, 0 ≤ F → 0 ≤ b' →
      (1 + 2 * h * κ - K * h * √h) * G₀ ≤ Q + K * h * √h → (C + h) * Q ≤ C + h * b →
      (C + h) * F ≤ C * G₀ + h * b' → b ≤ 1 → b' ≤ F → V' ≤ C * F → C - h ^ 2 ≤ V →
      V - 2 * h ≤ V' → √(C * b) ≤ √L + √(C - V) → √(C * b') ≤ √(L * F) + √(C * F - V') →
      0 ≤ b → False := by
  let β (s : ℝ) := √L * √(1 + K * (s * s) * s) + s * √(C * K * s + s * s + 2)
  let P (s : ℝ) := 2 * C ^ 2 + C * (s * s) - (2 + s * s) * (C + s * s) ^ 2 +
    (2 * κ - K * s) * (C + s * s) ^ 2 * (C - 2 * (s * s) - (s * s) ^ 2) - C * (√L + s * s) ^ 2 -
    C ^ 2 * (C + s * s) * (K * s) -
    (C + s * s) * (1 + 2 * (s * s) * κ - K * (s * s) * s) * β s ^ 2
  have hP : Continuous P := by unfold P β; fun_prop
  have hP0 : 0 < P 0 := by
    have : P 0 = 2 * C * (κ * C ^ 2 - L) := by
      simp only [P, β, mul_zero, zero_mul, add_zero, sqrt_one, mul_one, sub_zero]
      rw [sq_sqrt hL]
      ring
    rw [this]
    have := sub_pos.mpr hgap
    positivity
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < P s ∧ K * s < 2 * κ ∧ (s * s) ^ 2 < C := by
    refine nhdsWithin_le_nhds ?_
    have h1 : Continuous fun s : ℝ => K * s := by fun_prop
    have h2 : Continuous fun s : ℝ => (s * s) ^ 2 := by fun_prop
    exact (hP.tendsto 0 |>.eventually (lt_mem_nhds hP0)).and
      ((h1.tendsto 0 |>.eventually (gt_mem_nhds (by simpa using hκ))).and
        (h2.tendsto 0 |>.eventually (gt_mem_nhds (by simpa using hC))))
  obtain ⟨s, ⟨hPs, hKs, hsC⟩, hs⟩ := (hev.and self_mem_nhdsWithin).exists
  have hs : 0 < s := hs
  refine ⟨s * s, by positivity, hsC, ?_⟩
  intro b b' Q G₀ F V V' hF hb' h1 h2 h3 hb1 hbF h4 h5 h6 h7 h8 hb0
  rw [sqrt_mul_self hs.le] at h1
  refine scalar_core hC hL hK hs rfl hKs (β := β s) rfl ?_ hF hb' h1 h2 h3 hb1 hbF h4 h5 h6 h7 h8
    hb0
  have g7 : 0 < s * s * P s := mul_pos (mul_pos hs hs) hPs
  refine g7.trans_eq ?_
  simp only [P]
  ring

end MathlibExt.Probability.ThinShell

end

/-! ### The improved Lichnerowicz inequality for smooth laws -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {h C : ℝ}
  {f g w : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The Gaussian average of `f` at `x` is the average of `f (· + x)` at the origin. -/
private lemma avg_volume_shift (h : ℝ) (f : E → ℝ) (x : E) :
    avg volume h f x = ∫ z, f (z + x) ∂posterior volume h (0 : E) := by
  have he (z : E) : exp (shellTilt (h⁻¹ • x) h⁻¹ (z + x)) =
      exp (h⁻¹ * ‖x‖ ^ 2 / 2) * exp (shellTilt (h⁻¹ • (0 : E)) h⁻¹ z) := by
    rw [← exp_add]
    congr 1
    simp only [shellTilt, smul_zero, inner_zero_left, real_inner_smul_left, inner_add_right,
      real_inner_self_eq_norm_sq, norm_add_sq_real, real_inner_comm z x]
    ring
  simp only [avg, posterior, integral_tilted, smul_eq_mul]
  rw [← integral_add_right_eq_self (fun y => exp (shellTilt (h⁻¹ • x) h⁻¹ y) /
    (∫ y, exp (shellTilt (h⁻¹ • x) h⁻¹ y)) * f y) x,
    ← integral_add_right_eq_self (fun y => exp (shellTilt (h⁻¹ • x) h⁻¹ y)) x]
  simp_rw [he, integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [mul_div_mul_left _ _ (exp_pos _).ne']

/-- For bounded `C¹` functions with bounded derivative, Gaussian averaging commutes with
differentiation. -/
private lemma fderiv_avg_volume (hh : 0 < h) (hg : Nice g) (x v : E) :
    fderiv ℝ (avg volume h g) x v = avg volume h (fun y => fderiv ℝ g y v) x := by
  let γ := posterior volume h (0 : E)
  have hp : IsProbabilityMeasure γ := prior_volume.prob hh 0
  obtain ⟨L, hL⟩ := hg.2.2
  obtain ⟨M, hM⟩ := hg.2.1
  have hc' := hg.1.continuous_fderiv one_ne_zero
  have hc := hg.1.continuous
  have hd : HasFDerivAt (fun y => ∫ z, g (z + y) ∂γ) (∫ z, fderiv ℝ g (z + x) ∂γ) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y z => g (z + y))
      (F' := fun y z => fderiv ℝ g (z + y)) (bound := fun _ => L)
      Filter.univ_mem (.of_forall fun y => ?_) ?_ ?_
      (ae_of_all _ fun z y _ => hL _) (integrable_const _) (ae_of_all _ fun z y _ => ?_)
    · exact (hc.comp (by fun_prop)).aestronglyMeasurable
    · exact Integrable.of_bound (hc.comp (by fun_prop)).aestronglyMeasurable M
        (ae_of_all _ fun z => hM _)
    · exact (hc'.comp (by fun_prop)).aestronglyMeasurable
    · have hc := (hg.1.differentiable_one (z + y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_add z)
      rw [ContinuousLinearMap.comp_id] at hc
      exact hc
  rw [show avg volume h g = fun y => ∫ z, g (z + y) ∂γ from funext (avg_volume_shift h g),
    hd.fderiv, ContinuousLinearMap.integral_apply, avg_volume_shift]
  exact Integrable.of_bound (hc'.comp (by fun_prop)).aestronglyMeasurable L
    (ae_of_all _ fun z => hL _)

variable [IsProbabilityMeasure μ]

/-- Posterior averaging followed by Gaussian averaging lowers the variance by at most `2 h` times
the energy. -/
private lemma two_step_variance (hμ : Prior μ) (hh : 0 < h) (hf : Nice f) :
    Var[f; μ] - 2 * h * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ ≤ Var[avg volume h (avg μ h f); μ] := by
  have hg := avg_nice hμ hh hf.bc
  have hk := avg_nice prior_volume hh hg.bc
  let F := ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ
  have hF : 0 ≤ F := integral_nonneg fun _ => sq_nonneg _
  have hV := variance_nonneg f μ
  have h1 : noisy μ h (fun y => avg μ h f y ^ 2) = cov[f, avg volume h (avg μ h f); μ] +
      (∫ x, f x ∂μ) ^ 2 := by
    rw [covariance_eq_sub (hf.bc.memLp _) (hk.bc.memLp _)]
    have h3 := adjoint hμ hh hf.bc.1 hf.bc.2 hg.bc.1 hg.bc.2
    have h4 : (∫ x, avg volume h (avg μ h f) x ∂μ) = ∫ x, f x ∂μ := noisy_avg hμ hh hf.bc
    simp only [Pi.mul_apply, h3, h4, noisy, sq]
    ring
  have h2 : (∫ x, f x ^ 2 ∂μ) - noisy μ h (fun y => avg μ h f y ^ 2) ≤ h * F := by
    have h3 := noisy_mono (μ := μ) hh (avg_bc hμ hh hf.bc.sq) (g := fun y =>
      avg μ h f y ^ 2 + h * avg μ h (fun x => ‖fderiv ℝ f x‖ ^ 2) y) ?_ fun y => ?_
    · rw [noisy_add hh hg.bc.sq, noisy_const_mul, noisy_avg hμ hh hf.bc.sq,
          noisy_avg hμ hh hf.normSq] at h3
      · linarith
      · obtain ⟨hc, N, hN⟩ := avg_bc hμ hh hf.normSq
        exact BddCont.mul ⟨continuous_const, |h|, fun _ => le_rfl⟩ ⟨hc, N, hN⟩
    · obtain ⟨hc, N, hN⟩ := avg_bc hμ hh hf.normSq
      obtain ⟨hc', N', hN'⟩ := hg.bc.sq
      refine ⟨hc'.add (hc.const_mul h), N' + |h| * N, fun y => (norm_add_le _ _).trans
        (add_le_add (hN' y) ?_)⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hN y) (abs_nonneg h)
    · have h4 := avg_poincare hμ hh hf y
      rw [avg_var hμ hh hf.bc] at h4
      linarith
  have h5 := cov_sq_le (hf.bc.memLp μ) (hk.bc.memLp μ)
  have h6 : Var[f; μ] = (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 := variance_eq_sub (hf.bc.memLp _)
  have h7 : Var[f; μ] - h * F ≤ cov[f, avg volume h (avg μ h f); μ] := by linarith
  have h8 := variance_nonneg (avg volume h (avg μ h f)) μ
  change Var[f; μ] - 2 * h * F ≤ _
  have hhF : 0 ≤ h * F := mul_nonneg hh.le hF
  rcases le_or_gt (Var[f; μ] - h * F) 0 with h9 | h9
  · linarith
  · have hV' : 0 < Var[f; μ] := by linarith
    refine le_of_mul_le_mul_left ?_ hV'
    have h10 := pow_le_pow_left₀ h9.le h7 2
    nlinarith [sq_nonneg (h * F)]

private lemma mean_sq_le (hw : BddCont w) : (∫ x, w x ∂μ) ^ 2 ≤ ∫ x, w x ^ 2 ∂μ := by
  have h1 := variance_nonneg w μ
  have h2 : Var[w; μ] = (∫ x, w x ^ 2 ∂μ) - (∫ x, w x ∂μ) ^ 2 := variance_eq_sub (hw.memLp _)
  linarith

private lemma energy_eq_sum (hf : Nice f) : ∑ i, ∫ x, fderiv ℝ f x
    (EuclideanSpace.basisFun (Fin n) ℝ i) ^ 2 ∂μ = ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  rw [← integral_finsetSum _ (fun i _ => (hf.dir _).sq.integrable μ)]
  exact integral_congr_ae (ae_of_all _ fun x => sum_basis_sq _ _)

private lemma mean_grad_le_energy (hf : Nice f) :
    ∑ i, (∫ x, fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i) ∂μ) ^ 2 ≤
      ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  rw [← energy_eq_sum hf]
  exact Finset.sum_le_sum fun i _ => mean_sq_le (hf.dir _)

variable {κ M : ℝ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

private lemma noisy_finsetSum (hh : 0 < h) {ι : Type*} (s : Finset ι) (u : ι → E → ℝ)
    (hu : ∀ i, BddCont (u i)) : noisy μ h (fun x => ∑ i ∈ s, u i x) = ∑ i ∈ s, noisy μ h (u i) := by
  unfold noisy
  have h1 : avg volume h (fun x => ∑ i ∈ s, u i x) = fun x => ∑ i ∈ s, avg volume h (u i) x := by
    funext x
    have := (prior_volume (n := n)).prob hh x
    exact integral_finsetSum _ fun i _ => (hu i).integrable _
  rw [h1]
  exact integral_finsetSum _ fun i _ => (avg_bc prior_volume hh (hu i)).integrable _

/-- The energy balance over the two averaging steps. Here `Q` is the total second moment of the
posterior average of the gradient of `f`,
    and `G₀` is that of the gradient of the posterior average. -/
private lemma energy_step (hμ : Prior μ) (hG : Curv μ κ M G B) (hh : 0 < h) (hC : 0 < C)
    (hP : ∀ f : E → ℝ, Nice f → Var[f; μ] ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) (hf : Nice f) :
    ∃ Q G₀ : ℝ,
      (1 + 2 * h * κ - 24 * M * n * h * √h) * G₀ ≤
        Q + 24 * M * n * h * √h * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ ∧
      (C + h) * Q ≤ C * (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) +
        h * ∑ i, (∫ x, fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i) ∂μ) ^ 2 ∧
      (C + h) * (∫ x, ‖fderiv ℝ (avg volume h (avg μ h f)) x‖ ^ 2 ∂μ) ≤ C * G₀ +
        h * ∑ i, (∫ x, fderiv ℝ (avg volume h (avg μ h f)) x
          (EuclideanSpace.basisFun (Fin n) ℝ i) ∂μ) ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hg := avg_nice hμ hh hf.bc
  have hk := avg_nice prior_volume hh hg.bc
  let F := ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ
  let Q := ∑ i, noisy μ h (fun y => avg μ h (fun x => fderiv ℝ f x (e i)) y ^ 2)
  let G₀ := noisy μ h (fun y => ‖fderiv ℝ (avg μ h f) y‖ ^ 2)
  let K := 24 * M * n
  have hK : 0 ≤ K := by have := hG.nonneg; unfold K; positivity
  have hs : 0 < √h := sqrt_pos.mpr hh
  have hss : √h * √h = h := mul_self_sqrt hh.le
  have hBC (a : ℝ) {u : E → ℝ} (hu : BddCont u) : BddCont (fun x => a * u x) :=
    BddCont.mul ⟨continuous_const, |a|, fun _ => le_rfl⟩ hu
  have hadd {u v : E → ℝ} (hu : BddCont u) (hv : BddCont v) : BddCont (fun x => u x + v x) := by
    obtain ⟨M, hM⟩ := hu.2
    obtain ⟨N, hN⟩ := hv.2
    exact ⟨hu.1.add hv.1, M + N, fun x => (norm_add_le _ _).trans (add_le_add (hM x) (hN x))⟩
  have hD (i) := avg_bc hμ hh (hf.dir (e i))
  have hsumBC : BddCont (fun y => ∑ i, avg μ h (fun x => fderiv ℝ f x (e i)) y ^ 2) := by
    choose N hN using fun i => (hD i).sq.2
    exact ⟨continuous_finsetSum _ fun i _ => (hD i).sq.1, ∑ i, N i, fun x =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hN i x)⟩
  refine ⟨Q, G₀, ?_, ?_, ?_⟩
  · have h1 := noisy_mono (μ := μ) hh (hBC (1 + 2 * h * κ - K * h * √h) hg.normSq)
      (hadd hsumBC (hBC (K * h * √h) (avg_bc hμ hh hf.normSq))) fun y => ?_
    · rw [noisy_const_mul, noisy_add hh hsumBC (hBC _ (avg_bc hμ hh hf.normSq)), noisy_const_mul,
        noisy_finsetSum hh _ _ (fun i => (hD i).sq), noisy_avg hμ hh hf.normSq] at h1
      exact h1
    · have h2 := curvature_point hμ hG hh hf y
      have h3 := avg_poincare hμ hh hf y
      have hV := variance_nonneg f (posterior μ h y)
      set V := Var[f; posterior μ h y]
      set d := ‖fderiv ℝ (avg μ h f) y‖
      have h4 : 2 * (√V * d) ≤ √h * d ^ 2 + √h * avg μ h (fun x => ‖fderiv ℝ f x‖ ^ 2) y := by
        have h5 : √h * (2 * (√V * d)) ≤ h * d ^ 2 + V := by
          nlinarith [sq_nonneg (√h * d - √V), sq_sqrt hV]
        refine le_of_mul_le_mul_left ?_ hs
        calc _ ≤ h * d ^ 2 + V := h5
          _ ≤ h * d ^ 2 + h * avg μ h (fun x => ‖fderiv ℝ f x‖ ^ 2) y := by linarith
          _ = _ := by rw [mul_add, ← mul_assoc, ← mul_assoc, hss]
      have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hK hh.le)
      change (1 + 2 * h * κ - K * h * √h) * d ^ 2 ≤ _ + K * h * √h * _
      unfold K at *
      linarith
  · have h1 (i : Fin n) := contract_adj hμ hh hC hP (hf.dir (e i))
    have h2 (i : Fin n) : Var[fun x => fderiv ℝ f x (e i); μ] =
        (∫ x, fderiv ℝ f x (e i) ^ 2 ∂μ) - (∫ x, fderiv ℝ f x (e i) ∂μ) ^ 2 :=
      variance_eq_sub ((hf.dir (e i)).memLp _)
    simp_rw [h2] at h1
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, energy_eq_sum hf, e] at h3
    change (C + h) * Q ≤ C * F + h * _
    change (C + h) * (Q - _) ≤ C * (F - _) at h3
    linarith
  · have h1 (i : Fin n) := contract_avg (μ := μ) hh hC hP (hg.dir (e i))
    have h4 (i : Fin n) : avg volume h (fun y => fderiv ℝ (avg μ h f) y (e i)) =
        fun x => fderiv ℝ (avg volume h (avg μ h f)) x (e i) :=
      funext fun x => (fderiv_avg_volume hh hg x (e i)).symm
    have h5 (i : Fin n) : noisy μ h (fun y => fderiv ℝ (avg μ h f) y (e i)) =
        ∫ x, fderiv ℝ (avg volume h (avg μ h f)) x (e i) ∂μ := by rw [noisy, h4]
    have h2 (i : Fin n) : Var[fun x => fderiv ℝ (avg volume h (avg μ h f)) x (e i); μ] =
        (∫ x, fderiv ℝ (avg volume h (avg μ h f)) x (e i) ^ 2 ∂μ) -
          (∫ x, fderiv ℝ (avg volume h (avg μ h f)) x (e i) ∂μ) ^ 2 :=
      variance_eq_sub ((hk.dir (e i)).memLp _)
    simp_rw [h5, h4, h2] at h1
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, energy_eq_sum hk, e] at h3
    rw [← noisy_finsetSum hh _ _ (fun i => (hg.dir _).sq)] at h3
    simp_rw [sum_basis_sq] at h3
    change _ ≤ C * G₀ + _
    change _ ≤ C * (G₀ - _) at h3
    linarith

omit [IsProbabilityMeasure μ] in
private lemma nice_mul (a : ℝ) (hf : Nice f) : Nice (fun x => a * f x) ∧
    (∫ x, ‖fderiv ℝ (fun x => a * f x) x‖ ^ 2 ∂μ) = a ^ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  obtain ⟨M, hM⟩ := hf.2.1
  obtain ⟨L, hL⟩ := hf.2.2
  have hd (x) : fderiv ℝ (fun x => a * f x) x = a • fderiv ℝ f x :=
    fderiv_const_mul (hf.1.differentiable_one x) a
  refine ⟨⟨contDiff_const.mul hf.1, ⟨|a| * M, fun x => ?_⟩, |a| * L, fun x => ?_⟩, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg a)
  · rw [hd, norm_smul]
    exact mul_le_mul_of_nonneg_left (hL x) (abs_nonneg a)
  · simp_rw [hd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact integral_const_mul _ _

/-- **Improved Lichnerowicz inequality, smooth case.** Suppose that `μ` satisfies the curvature
hypotheses with lower bound `κ` and some Poincaré inequality, and that every linear function
`⟪v, ·⟫` is square-integrable with variance at most `L ‖v‖²`. Then `μ` satisfies the Poincaré
inequality with constant `√(L / κ)`, for bounded `C¹` functions with bounded derivative. -/
private theorem improved_smooth {L C₀ : ℝ} (hμ : Prior μ) (hG : Curv μ κ M G B) (hL : 0 ≤ L)
    (hlin : ∀ v : E, MemLp (fun x => ⟪v, x⟫) 2 μ ∧ Var[fun x => ⟪v, x⟫; μ] ≤ L * ‖v‖ ^ 2)
    (hC₀ : 0 ≤ C₀)
    (hP₀ : ∀ f : E → ℝ, Nice f → Var[f; μ] ≤ C₀ * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) (hf : Nice f) :
    Var[f; μ] ≤ √(L / κ) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  let S := {D : ℝ | 0 ≤ D ∧ ∀ f : E → ℝ, Nice f → Var[f; μ] ≤ D * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ}
  have hSn : S.Nonempty := ⟨C₀, hC₀, hP₀⟩
  have hSb : BddBelow S := ⟨0, fun D hD => hD.1⟩
  let C := sInf S
  have hC : 0 ≤ C := le_csInf hSn fun D hD => hD.1
  have hE (f : E → ℝ) : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hP : ∀ f : E → ℝ, Nice f → Var[f; μ] ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
    intro f hf
    rcases (hE f).eq_or_lt with h0 | h0
    · have := hP₀ f hf
      rw [← h0, mul_zero] at this ⊢
      exact this
    · rw [← div_le_iff₀ h0]
      exact le_csInf hSn fun D hD => (div_le_iff₀ h0).mpr (hD.2 f hf)
  suffices h : κ * C ^ 2 ≤ L by
    refine (hP f hf).trans (mul_le_mul_of_nonneg_right ?_ (hE f))
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hG.pos]
    linarith
  by_contra! hgap
  have hC' : 0 < C := by
    refine lt_of_le_of_ne hC fun h0 => ?_
    rw [← h0] at hgap
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hgap
    exact hgap.not_ge hL
  have hM := hG.nonneg
  obtain ⟨h, hh, hhC, H⟩ := scalar_limit hC' hL hG.pos (K := 24 * M * n) (by positivity) hgap
  have hnot : C - h ^ 2 ∉ S := fun hmem => by
    have := csInf_le hSb hmem
    change C ≤ _ at this
    have : 0 < h ^ 2 := by positivity
    linarith
  obtain ⟨f₀, hf₀, hlt⟩ : ∃ f : E → ℝ, Nice f ∧
      (C - h ^ 2) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ < Var[f; μ] := by
    by_contra! hcon
    exact hnot ⟨by linarith, hcon⟩
  have hF₀ : 0 < ∫ x, ‖fderiv ℝ f₀ x‖ ^ 2 ∂μ := by
    refine lt_of_le_of_ne (hE _) fun h0 => ?_
    have := hP f₀ hf₀
    rw [← h0, mul_zero] at this hlt
    linarith
  -- normalise the energy to one
  let a := (√(∫ x, ‖fderiv ℝ f₀ x‖ ^ 2 ∂μ))⁻¹
  have ha : a ^ 2 = (∫ x, ‖fderiv ℝ f₀ x‖ ^ 2 ∂μ)⁻¹ := by rw [inv_pow, sq_sqrt hF₀.le]
  obtain ⟨hu, hue⟩ := nice_mul (μ := μ) a hf₀
  set u := fun x => a * f₀ x
  rw [ha, inv_mul_cancel₀ hF₀.ne'] at hue
  have huv : C - h ^ 2 ≤ Var[u; μ] := by
    rw [variance_const_mul, ha, inv_mul_eq_div, le_div_iff₀ hF₀]
    exact hlt.le
  have hg := avg_nice hμ hh hu.bc
  have hk := avg_nice prior_volume hh hg.bc
  obtain ⟨Q, G₀, h1, h2, h3⟩ := energy_step hμ hG hh hC' hP hu
  have h4 := mean_grad_le hC' hP hlin hL hu
  have h5 := mean_grad_le hC' hP hlin hL hk
  have h6 := two_step_variance hμ hh hu
  have h7 := mean_grad_le_energy (μ := μ) hu
  have h8 := mean_grad_le_energy (μ := μ) hk
  have h9 := hP u hu
  rw [hue, mul_one] at h1 h2 h4 h6 h9
  rw [hue] at h7
  rw [mul_one] at h4
  exact H _ _ Q G₀ _ _ _ (hE _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) h1 h2 h3 h7 h8
    (hP _ hk) huv h6 h4 h5 (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end MathlibExt.Probability.ThinShell

end

/-! ### Derivatives of tilted expectations -/

section

open MeasureTheory Real Set Filter
open scoped Topology RealInnerProductSpace

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {R : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The integral of `f` against the tilt of `μ` by `⟪c, x⟫ - t ‖x‖² / 2`. -/
private noncomputable def ev (μ : Measure E) (f : E → ℝ) (c : E) (t : ℝ) : ℝ :=
  ∫ x, f x ∂μ.tilted (shellTilt c t)

private lemma cpt_int [IsFiniteMeasure μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    (hf : Continuous f) : Integrable f μ := by
  have hi := hf.continuousOn.integrableOn_compact (μ := μ) (isCompact_closedBall 0 R)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ha] at hi

private lemma tilted_mem (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) (T : E → ℝ) :
    ∀ᵐ x ∂μ.tilted T, x ∈ Metric.closedBall 0 R :=
  ha.filter_mono (tilted_absolutelyContinuous μ _).ae_le

private lemma cpt_tilted_prob [IsFiniteMeasure μ] [NeZero μ]
    (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) {T : E → ℝ} (hT : Continuous T) :
    IsProbabilityMeasure (μ.tilted T) :=
  isProbabilityMeasure_tilted (cpt_int ha (by fun_prop))

variable [IsFiniteMeasure μ]

private lemma cpt_param (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    {F G : ℝ → E → ℝ} (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ s x, HasDerivAt (fun r => F r x) (G s x) s) (s : ℝ) :
    HasDerivAt (fun r => ∫ x, F r x ∂μ) (∫ x, G s x ∂μ) s := by
  obtain ⟨a, h⟩ := ((isCompact_closedBall s 1).prod
    (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn hg.continuousOn
  have hf' (r) : Continuous (F r) := hf.comp (continuous_const.prodMk continuous_id)
  have hg' (r) : Continuous (G r) := hg.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Metric.closedBall_mem_nhds s zero_lt_one) (Eventually.of_forall fun r =>
      (hf' r).aestronglyMeasurable) (cpt_int ha (hf' s)) (hg' s).aestronglyMeasurable
      ?_ (integrable_const a) (ae_of_all _ fun x r _ => hd r x)).2
  filter_upwards [ha] with x hx using fun r hr => h (r, x) ⟨hr, hx⟩

/-- For a nonzero finite measure supported in a ball, the derivative of a tilted expectation is the
covariance with the derivative of the exponent. -/
private lemma tilt_deriv [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) {T T' : ℝ → E → ℝ}
    (hT : Continuous (Function.uncurry T)) (hT' : Continuous (Function.uncurry T'))
    (hd : ∀ s x, HasDerivAt (fun r => T r x) (T' s x) s) (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun r => ∫ x, f x ∂μ.tilted (T r))
      ((∫ x, f x * T' s x ∂μ.tilted (T s)) -
        (∫ x, f x ∂μ.tilted (T s)) * ∫ x, T' s x ∂μ.tilted (T s)) s := by
  have hq (g : E → ℝ) (r : ℝ) : (∫ x, g x ∂μ.tilted (T r)) =
      (∫ x, exp (T r x) * g x ∂μ) / ∫ x, exp (T r x) ∂μ := by
    simp only [integral_tilted, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  have hTc (r) : Continuous (T r) := hT.comp (continuous_const.prodMk continuous_id)
  have hpos : 0 < ∫ x, exp (T s x) ∂μ :=
    integral_exp_pos (cpt_int ha (by have := hTc s; fun_prop))
  have hT1 : Continuous fun p : ℝ × E => T p.1 p.2 := hT
  have hT2 : Continuous fun p : ℝ × E => T' p.1 p.2 := hT'
  have h1 : HasDerivAt (fun r => ∫ x, exp (T r x) * f x ∂μ)
      (∫ x, exp (T s x) * (f x * T' s x) ∂μ) s := by
    refine cpt_param ha (F := fun r x => exp (T r x) * f x)
      (G := fun r x => exp (T r x) * (f x * T' r x))
      (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
      (fun r x => ?_) s
    convert ((hd r x).exp.mul_const (f x)) using 1
    ring
  have h2 : HasDerivAt (fun r => ∫ x, exp (T r x) ∂μ) (∫ x, exp (T s x) * T' s x ∂μ) s :=
    cpt_param ha (F := fun r x => exp (T r x)) (G := fun r x => exp (T r x) * T' r x)
      (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
      (fun r x => (hd r x).exp) s
  simp_rw [hq]
  convert h1.div h2 hpos.ne' using 1
  field_simp

variable [NeZero μ]

private lemma ev_line (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) (hf : Continuous f) (c b : E)
    (t s : ℝ) :
    HasDerivAt (fun r => ev μ f (c + r • b) t)
      (ev μ (fun x => f x * ⟪b, x⟫) (c + s • b) t -
        ev μ f (c + s • b) t * ev μ (fun x => ⟪b, x⟫) (c + s • b) t) s := by
  refine tilt_deriv ha (T := fun r => shellTilt (c + r • b) t) (T' := fun _ x => ⟪b, x⟫)
    (by unfold Function.uncurry shellTilt; fun_prop) (by unfold Function.uncurry; fun_prop)
    (fun r x => ?_) hf s
  simp only [shellTilt, inner_add_left, real_inner_smul_left]
  simpa using ((((hasDerivAt_id' r).mul_const ⟪b, x⟫).const_add ⟪c, x⟫).sub_const
    (t * ‖x‖ ^ 2 / 2))

private lemma ev_time (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) (hf : Continuous f) (c : E)
    (t : ℝ) :
    HasDerivAt (fun r => ev μ f c r)
      (-(ev μ (fun x => f x * ‖x‖ ^ 2) c t - ev μ f c t * ev μ (fun x => ‖x‖ ^ 2) c t) / 2) t := by
  have h := tilt_deriv ha (T := fun r => shellTilt c r) (T' := fun _ x => -(‖x‖ ^ 2 / 2))
    (by unfold Function.uncurry shellTilt; fun_prop) (by unfold Function.uncurry; fun_prop)
    (fun r x => ?_) hf t
  · refine h.congr_deriv ?_
    unfold ev
    rw [integral_neg, integral_div]
    simp_rw [mul_neg, ← mul_div_assoc]
    rw [integral_neg, integral_div]
    ring
  · simp only [shellTilt]
    convert ((((hasDerivAt_id' r).mul_const (‖x‖ ^ 2)).div_const 2).const_sub ⟪c, x⟫) using 1
    ring

private lemma ev_cont (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) (hf : Continuous f) :
    Continuous (fun p : E × ℝ => ev μ f p.1 p.2) := by
  have hr (g : E → ℝ) (hg : Continuous g) :
      Continuous fun p : E × ℝ => ∫ x, exp (shellTilt p.1 p.2 x) * g x ∂μ := by
    have h := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun p : E × ℝ => fun x => exp (shellTilt p.1 p.2 x) * g x)
      (by unfold Function.uncurry shellTilt; fun_prop) (isCompact_closedBall (0 : E) R)
    rwa [Measure.restrict_eq_self_of_ae_mem ha] at h
  have he : (fun p : E × ℝ => ev μ f p.1 p.2) = fun p =>
      (∫ x, exp (shellTilt p.1 p.2 x) * f x ∂μ) / ∫ x, exp (shellTilt p.1 p.2 x) * 1 ∂μ := by
    funext p
    simp only [ev, integral_tilted, smul_eq_mul, mul_one, div_mul_eq_mul_div, integral_div]
  rw [he]
  refine (hr f hf).div (hr (fun _ => 1) continuous_const) fun p => ?_
  simp only [mul_one]
  exact (integral_exp_pos (cpt_int ha (by unfold shellTilt; fun_prop))).ne'

end MathlibExt.Probability.ThinShell

end

/-! ### Gaussian smoothing of a compactly supported law -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace ENNReal
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell


/-- A probability law supported in the ball of radius `R` about the origin, with a log-concave
density, whose tilt by `⟪c, x⟫ - s ‖x‖² / 2` satisfies the midpoint inequality with modulus `t + s`
for all `c` and `s`, where `t > 0`. -/
private structure Strong (σ : Measure E) (R t : ℝ) : Prop where
  prob : IsProbabilityMeasure σ
  mem : ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R
  dens : ∃ p, IsLogConcaveDensity p ∧ σ = volume.withDensity (fun x => ENNReal.ofReal (p x))
  pos : 0 < t
  mid : ∀ c s, MidpointBound (σ.tilted (shellTilt c s)) (t + s)

variable {σ : Measure (EuclideanSpace ℝ (Fin n))} {R t ε : ℝ}
  {f : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma Strong.prior (hσ : Strong σ R t) : Prior σ := by
  have := hσ.prob
  obtain ⟨p, hp, he⟩ := hσ.dens
  refine ⟨NeZero.ne _, ⟨p, hp, he⟩, fun a ha => Integrable.of_bound (by fun_prop) 1 ?_⟩
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))

/-- For `ε > 0`, the density of the centred Gaussian law whose covariance is `ε` times the
identity. -/
private noncomputable def ker (ε : ℝ) (x : E) : ℝ :=
  exp (shellTilt (ε⁻¹ • (0 : E)) ε⁻¹ x) / ∫ y : E, exp (shellTilt (ε⁻¹ • (0 : E)) ε⁻¹ y)

private lemma ker_eq (ε : ℝ) (x : E) : ker ε x =
    exp (-(ε⁻¹ * ‖x‖ ^ 2 / 2)) / ∫ y : E, exp (shellTilt (ε⁻¹ • (0 : E)) ε⁻¹ y) := by
  simp [ker, shellTilt]

private lemma ker_norm_pos (hε : 0 < ε) : 0 < ∫ y : E, exp (shellTilt (ε⁻¹ • (0 : E)) ε⁻¹ y) :=
  integral_exp_pos (prior_volume.integrable_tilt hε _)

private lemma ker_pos (hε : 0 < ε) (x : E) : 0 < ker ε x :=
  div_pos (exp_pos _) (ker_norm_pos hε)

private lemma ker_cont (ε : ℝ) : Continuous (ker (n := n) ε) := by
  unfold ker shellTilt
  fun_prop

private lemma gauss_eq (ε : ℝ) : posterior volume ε (0 : E) =
    volume.withDensity (fun x => ENNReal.ofReal (ker ε x)) := rfl

/-- For `ε > 0`, the law of a `σ`-distributed vector plus an independent centred Gaussian vector
whose covariance is `ε` times the identity. -/
private noncomputable def smooth (σ : Measure E) (ε : ℝ) : Measure E :=
  (σ.prod (posterior volume ε (0 : E))).map (fun p => p.2 + p.1)

/-- The density of the smoothed law, the average of the translated Gaussian kernels. -/
private noncomputable def dens (σ : Measure E) (ε : ℝ) (x : E) : ℝ := ∫ z, ker ε (x - z) ∂σ

private lemma smooth_prob [IsProbabilityMeasure σ] (hε : 0 < ε) :
    IsProbabilityMeasure (smooth σ ε) := by
  have : IsProbabilityMeasure (posterior volume ε (0 : E)) := prior_volume.prob hε 0
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private lemma smooth_integral [IsProbabilityMeasure σ] (hε : 0 < ε) (hf : BddCont f) :
    ∫ x, f x ∂smooth σ ε = noisy σ ε f := by
  have : IsProbabilityMeasure (posterior volume ε (0 : E)) := prior_volume.prob hε 0
  rw [smooth, integral_map (by fun_prop) hf.1.aestronglyMeasurable, integral_prod]
  · simp only [noisy, avg_volume_shift]
  · obtain ⟨M, hM⟩ := hf.2
    exact Integrable.of_bound (hf.1.comp (by fun_prop)).aestronglyMeasurable M
      (ae_of_all _ fun p => hM _)

private lemma ker_int [IsProbabilityMeasure σ] (hε : 0 < ε) (x : E) :
    Integrable (fun z => ker ε (x - z)) σ := by
  have hc := ker_cont (n := n) ε
  refine Integrable.of_bound (by fun_prop)
    (1 / ∫ y : E, exp (shellTilt (ε⁻¹ • (0 : E)) ε⁻¹ y)) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (ker_pos hε _).le, ker_eq]
  refine div_le_div_of_nonneg_right (exp_le_one_iff.mpr ?_) (ker_norm_pos hε).le
  have : 0 < ε⁻¹ := inv_pos.mpr hε
  exact neg_nonpos.mpr (by positivity)

private lemma dens_eq (ε : ℝ) (x : E) :
    dens σ ε x = ker ε x * raw σ ε (fun _ => 1) (ε⁻¹ • x) := by
  unfold dens raw
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [ker_eq, ker_eq, mul_one, div_mul_eq_mul_div, ← exp_add]
  congr 2
  rw [shellTilt, real_inner_smul_left, norm_sub_sq_real]
  ring

private lemma dens_pos [IsProbabilityMeasure σ] (hσ : Prior σ) (hε : 0 < ε) (x : E) :
    0 < dens σ ε x := by
  rw [dens_eq ε]
  exact mul_pos (ker_pos hε x) (hσ.raw_pos hε _)

private lemma smooth_eq [IsProbabilityMeasure σ] (hε : 0 < ε) (hdc : Continuous (dens σ ε)) :
    smooth σ ε = volume.withDensity (fun x => ENNReal.ofReal (dens σ ε x)) := by
  have : IsProbabilityMeasure (posterior volume ε (0 : E)) := prior_volume.prob hε 0
  have hkc := ker_cont (n := n) ε
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hd : Measurable fun x => ENNReal.ofReal (dens σ ε x) :=
    hdc.measurable.ennreal_ofReal
  have hk : Measurable fun x : E => ENNReal.ofReal (ker ε x) := hkc.measurable.ennreal_ofReal
  rw [smooth, lintegral_map hF (by fun_prop),
    lintegral_prod (fun p : E × E => F (p.2 + p.1)) (hF.comp (by fun_prop)).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hd hF]
  simp only [gauss_eq, Pi.mul_apply]
  have h1 (x : E) : ENNReal.ofReal (dens σ ε x) = ∫⁻ z, ENNReal.ofReal (ker ε (x - z)) ∂σ :=
    ofReal_integral_eq_lintegral_ofReal (ker_int hε x) (ae_of_all _ fun z => (ker_pos hε _).le)
  have h2 (z : E) : (∫⁻ y, F (y + z) ∂volume.withDensity fun x => ENNReal.ofReal (ker ε x)) =
      ∫⁻ x, ENNReal.ofReal (ker ε (x - z)) * F x := by
    have hFz : Measurable fun y => F (y + z) := hF.comp (measurable_id.add_const z)
    rw [lintegral_withDensity_eq_lintegral_mul _ hk hFz,
      ← lintegral_add_right_eq_self (fun x => ENNReal.ofReal (ker ε (x - z)) * F x) z]
    simp
  simp_rw [h1, h2]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    have hkx : Measurable fun z => ENNReal.ofReal (ker ε (x - z)) :=
      hk.comp (measurable_id.const_sub x)
    rw [lintegral_mul_const _ hkx]
  · exact ((hk.comp (by fun_prop : Measurable fun p : E × E => p.2 - p.1)).mul
      (hF.comp measurable_snd)).aemeasurable

private lemma ker_logconcave (hε : 0 < ε) (x y : E) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ker ε x ^ (1 - θ) * ker ε y ^ θ ≤ ker ε ((1 - θ) • x + θ • y) := by
  have hZ := ker_norm_pos (n := n) hε
  set Z := ∫ y : E, exp (shellTilt (ε⁻¹ • (0 : E)) ε⁻¹ y) with hZd
  have hi : 0 < ε⁻¹ := inv_pos.mpr hε
  have hn : ‖(1 - θ) • x + θ • y‖ ^ 2 ≤ (1 - θ) * ‖x‖ ^ 2 + θ * ‖y‖ ^ 2 := by
    have h3 : (1 - θ) * ‖x‖ ^ 2 + θ * ‖y‖ ^ 2 - ‖(1 - θ) • x + θ • y‖ ^ 2 =
        θ * (1 - θ) * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right]
      ring
    have h4 : 0 ≤ θ * (1 - θ) * ‖x - y‖ ^ 2 := by
      have := sub_pos.mpr h1
      positivity
    linarith
  rw [ker_eq, ker_eq, ker_eq, ← hZd, div_rpow (exp_pos _).le hZ.le, div_rpow (exp_pos _).le hZ.le,
    div_mul_div_comm, ← rpow_add hZ, sub_add_cancel, rpow_one, ← exp_mul, ← exp_mul, ← exp_add]
  refine div_le_div_of_nonneg_right (exp_le_exp.mpr ?_) hZ.le
  have := mul_le_mul_of_nonneg_left hn hi.le
  linarith

/-- The smoothed density of a strongly log-concave law is log-concave, by the Prékopa–Leindler
inequality. -/
private lemma dens_logconcave (hσ : Strong σ R t) (hε : 0 < ε) (hdc : Continuous (dens σ ε)) :
    IsLogConcaveDensity (dens σ ε) := by
  have := hσ.prob
  have hpr := hσ.prior
  obtain ⟨p, hp, he⟩ := hσ.dens
  have hkc := ker_cont (n := n) ε
  have hd0 (x : E) : 0 ≤ dens σ ε x := (dens_pos hpr hε x).le
  refine ⟨hdc.measurable, hd0, fun x y θ h0 h1 => ?_⟩
  have hs : 0 < 1 - θ := sub_pos.mpr h1
  have hpm : Measurable fun z => ENNReal.ofReal (p z) := hp.1.ennreal_ofReal
  have hkm (x : E) : Measurable fun z : E => ENNReal.ofReal (ker ε (x - z)) :=
    (hkc.comp (by fun_prop)).measurable.ennreal_ofReal
  have hr (x : E) : ENNReal.ofReal (dens σ ε x) =
      ∫⁻ z, ENNReal.ofReal (p z) * ENNReal.ofReal (ker ε (x - z)) := by
    rw [dens, ofReal_integral_eq_lintegral_ofReal (ker_int hε x)
      (ae_of_all _ fun z => (ker_pos hε _).le)]
    conv_lhs => rw [he]
    exact lintegral_withDensity_eq_lintegral_mul _ hpm (hkm x)
  have hpl := MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler h0 h1
    (hpm.mul (hkm x)) (hpm.mul (hkm y)) (hpm.mul (hkm ((1 - θ) • x + θ • y))) (fun a b => ?_)
  · simp only [Pi.mul_apply, ENNReal.rpow_eq_pow] at hpl
    rw [← hr, ← hr, ← hr, ENNReal.ofReal_rpow_of_nonneg (hd0 x) hs.le,
      ENNReal.ofReal_rpow_of_nonneg (hd0 y) h0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hd0 x) _),
      ENNReal.ofReal_le_ofReal_iff (hd0 _)] at hpl
    exact hpl
  · have hk0 (u : E) := (ker_pos hε u).le
    have h2 := hp.2.2 a b θ h0 h1
    have h3 := ker_logconcave hε (x - a) (y - b) h0 h1
    have h4 : (1 - θ) • (x - a) + θ • (y - b) =
        (1 - θ) • x + θ • y - ((1 - θ) • a + θ • b) := by module
    rw [h4] at h3
    simp only [Pi.mul_apply, ENNReal.rpow_eq_pow]
    rw [← ENNReal.ofReal_mul (hp.2.1 a), ← ENNReal.ofReal_mul (hp.2.1 b),
      ← ENNReal.ofReal_mul (hp.2.1 _),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hp.2.1 a) (hk0 _)) hs.le,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hp.2.1 b) (hk0 _)) h0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (hp.2.1 a) (hk0 _)) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow (hp.2.1 a) (hk0 _), Real.mul_rpow (hp.2.1 b) (hk0 _), mul_mul_mul_comm]
    exact mul_le_mul h2 h3 (by have := Real.rpow_nonneg (hk0 (x - a)) (1 - θ)
                               have := Real.rpow_nonneg (hk0 (y - b)) θ
                               positivity) (hp.2.1 _)

private lemma smooth_prior (hσ : Strong σ R t) (hε : 0 < ε) (hdc : Continuous (dens σ ε)) :
    Prior (smooth σ ε) := by
  have := hσ.prob
  have := smooth_prob (σ := σ) hε
  refine ⟨NeZero.ne _, ⟨_, dens_logconcave hσ hε hdc, smooth_eq hε hdc⟩, fun a ha =>
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))

/-- Smoothing raises the variance of `⟪v, ·⟫` by at most `ε ‖v‖²`. -/
private lemma smooth_linear (hσ : Strong σ R t) (hε : 0 < ε) {L : ℝ}
    (hlin : ∀ v : E, Var[fun x => ⟪v, x⟫; σ] ≤ L * ‖v‖ ^ 2) (v : E) :
    MemLp (fun x => ⟪v, x⟫) 2 (smooth σ ε) ∧
      Var[fun x => ⟪v, x⟫; smooth σ ε] ≤ (L + ε) * ‖v‖ ^ 2 := by
  have := hσ.prob
  have hγ : IsProbabilityMeasure (posterior volume ε (0 : E)) := prior_volume.prob hε 0
  obtain ⟨h1, h2⟩ := linear_mem (n := n) prior_volume hε 0 v
  have h3 : MemLp (fun x => ⟪v, x⟫) 2 σ := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    exact cpt_int hσ.mem (by fun_prop)
  have h4 := linear_variance (prior_volume.midpoint ε 0) hε v h1 h2
  have hc : Continuous fun x : E => ⟪v, x⟫ := by fun_prop
  have h5 : MemLp (fun p : E × E => ⟪v, p.1⟫) 2 (σ.prod (posterior volume ε 0)) := h3.comp_fst _
  have h6 : MemLp (fun p : E × E => ⟪v, p.2⟫) 2 (σ.prod (posterior volume ε 0)) := h1.comp_snd _
  have h7 : (fun x => ⟪v, x⟫) ∘ (fun p : E × E => p.2 + p.1) =
      (fun p => ⟪v, p.1⟫) + fun p => ⟪v, p.2⟫ := by
    funext p
    simp [inner_add_right, add_comm]
  constructor
  · rw [smooth, memLp_map_measure_iff hc.aestronglyMeasurable (by fun_prop), h7]
    exact h5.add h6
  · rw [smooth, variance_map hc.aemeasurable (by fun_prop), h7, variance_add h5 h6]
    have h8 : cov[fun p : E × E => ⟪v, p.1⟫, fun p => ⟪v, p.2⟫;
        σ.prod (posterior volume ε 0)] = 0 := covariance_fst_snd_prod h3 h1
    have h9 : Var[fun p : E × E => ⟪v, p.1⟫; σ.prod (posterior volume ε 0)] =
        Var[fun x => ⟪v, x⟫; σ] := by
      have := variance_map (X := fun x : E => ⟪v, x⟫) (Y := Prod.fst)
        (μ := σ.prod (posterior volume ε (0 : E))) hc.aemeasurable (by fun_prop)
      rw [Measure.map_fst_prod, measure_univ, one_smul] at this
      exact this.symm
    have h10 : Var[fun p : E × E => ⟪v, p.2⟫; σ.prod (posterior volume ε 0)] =
        Var[fun x => ⟪v, x⟫; posterior volume ε (0 : E)] := by
      have := variance_map (X := fun x : E => ⟪v, x⟫) (Y := Prod.snd)
        (μ := σ.prod (posterior volume ε (0 : E))) hc.aemeasurable (by fun_prop)
      rw [Measure.map_snd_prod, measure_univ, one_smul] at this
      exact this.symm
    rw [h8, h9, h10]
    linarith [hlin v]

/-- The smoothed law satisfies the Poincaré inequality with constant `ε + 1 / t`, for bounded `C¹`
functions with bounded derivative. -/
private lemma smooth_poincare (hσ : Strong σ R t) (hε : 0 < ε) (hf : Nice f) :
    Var[f; smooth σ ε] ≤ (ε + t⁻¹) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂smooth σ ε := by
  have := hσ.prob
  have := smooth_prob (σ := σ) hε
  have hg := avg_nice prior_volume hε hf.bc
  have hq := avg_bc prior_volume hε hf.normSq
  have h1 : Var[f; smooth σ ε] = noisy σ ε (fun x => f x ^ 2) - noisy σ ε f ^ 2 := by
    rw [variance_eq_sub (hf.bc.memLp _), ← smooth_integral hε hf.bc, ← smooth_integral hε hf.bc.sq]
    rfl
  have h2 : Var[avg volume ε f; σ] = (∫ x, avg volume ε f x ^ 2 ∂σ) - noisy σ ε f ^ 2 :=
    variance_eq_sub (hg.bc.memLp _)
  rw [h1, smooth_integral hε hf.normSq]
  have h3 : noisy σ ε (fun x => f x ^ 2) - ∫ x, avg volume ε f x ^ 2 ∂σ ≤
      ε * noisy σ ε (fun x => ‖fderiv ℝ f x‖ ^ 2) := by
    unfold noisy
    rw [← integral_const_mul, ← integral_sub ((avg_bc prior_volume hε hf.bc.sq).integrable _)
      (hg.bc.sq.integrable _)]
    refine integral_mono (((avg_bc prior_volume hε hf.bc.sq).integrable _).sub
      (hg.bc.sq.integrable _)) ((hq.integrable _).const_mul _) fun x => ?_
    have := avg_poincare prior_volume hε hf x
    rwa [avg_var prior_volume hε hf.bc] at this
  have h4 : Var[avg volume ε f; σ] ≤ t⁻¹ * noisy σ ε (fun x => ‖fderiv ℝ f x‖ ^ 2) := by
    have hm : MidpointBound σ (t⁻¹)⁻¹ := by
      have := hσ.mid 0 0
      rw [show shellTilt (0 : E) 0 = 0 by ext; simp [shellTilt], tilted_zero, add_zero] at this
      rwa [inv_inv]
    obtain ⟨M, hM⟩ := hg.2.1
    have hgc := hg.1.continuous
    have h5 := variance_le_of_midpoint hm (inv_pos.mpr hσ.pos) hg.1 (hg.bc.memLp σ) hg.2.2
      (fun s => cpt_int hσ.mem (by fun_prop))
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hσ.pos.le))
    refine integral_mono (hg.normSq.integrable _) (hq.integrable _) fun x => ?_
    have h6 := (avg_grad prior_volume hε hf.bc).2.2 x
    exact le_of_mul_le_mul_left (h6.trans (avg_poincare prior_volume hε hf x)) hε
  linarith

end MathlibExt.Probability.ThinShell

end

/-! ### The improved Lichnerowicz inequality -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace ENNReal
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {σ : Measure (EuclideanSpace ℝ (Fin n))} {R t ε : ℝ}
  {f : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma inner_pmean {μ : Measure E} {h : ℝ} (hμ : Prior μ) (hh : 0 < h) (y v : E) :
    ⟪v, pmean μ h y⟫ = avg μ h (fun x => ⟪v, x⟫) y := by
  have := hμ.prob hh y
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have h1 : (fun x : E => ⟪v, x⟫) = fun x => ∑ i, ⟪v, e i⟫ * ⟪e i, x⟫ :=
    funext fun x => (e.sum_inner_mul_inner v x).symm
  unfold avg
  rw [h1]
  rw [integral_finsetSum _ (fun i _ =>
    ((linear_mem hμ hh y (e i)).1.integrable one_le_two).const_mul _)]
  simp only [pmean, inner_sum, real_inner_smul_right, integral_const_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The negative logarithmic gradient of the smoothed density. -/
private noncomputable def lgrad (σ : Measure E) (ε : ℝ) (x : E) : E := ε⁻¹ • (x - pmean σ ε x)

/-- The derivative of the negative logarithmic gradient at `a` in the direction `p`. -/
private noncomputable def lhess (σ : Measure E) (ε : ℝ) (a p : E) : E :=
  ε⁻¹ • (p - ε⁻¹ • ∑ i, cov[fun x => ⟪p, x⟫, fun x => ⟪EuclideanSpace.basisFun (Fin n) ℝ i, x⟫;
    posterior σ ε a] • EuclideanSpace.basisFun (Fin n) ℝ i)

private lemma inner_lgrad (hσ : Prior σ) (hε : 0 < ε) (x v : E) :
    ⟪v, lgrad σ ε x⟫ = ε⁻¹ * (⟪v, x⟫ - avg σ ε (fun z => ⟪v, z⟫) x) := by
  rw [lgrad, real_inner_smul_right, inner_sub_right, inner_pmean hσ hε]

private lemma inner_lhess (hσ : Prior σ) (hε : 0 < ε) (a p w : E) :
    ⟪lhess σ ε a p, w⟫ = ε⁻¹ * (⟪p, w⟫ - ε⁻¹ *
      cov[fun x => ⟪p, x⟫, fun x => ⟪w, x⟫; posterior σ ε a]) := by
  have := hσ.prob hε a
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hm (v : E) := (linear_mem hσ hε a v).1
  have h1 : (fun x : E => ⟪w, x⟫) = fun x => ∑ i, ⟪w, e i⟫ * ⟪e i, x⟫ :=
    funext fun x => (e.sum_inner_mul_inner w x).symm
  rw [lhess, real_inner_smul_left, inner_sub_left, real_inner_smul_left, sum_inner]
  congr 3
  conv_rhs => rw [h1]
  rw [covariance_fun_sum_right (fun i => (hm (e i)).const_mul _) (hm p)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariance_const_mul_right, real_inner_smul_left, real_inner_comm w, mul_comm]

private lemma ev_abs_le [IsFiniteMeasure σ] [NeZero σ] (hm : ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R)
    {u : E → ℝ} {A : ℝ} (hu : ∀ x ∈ Metric.closedBall (0 : E) R, |u x| ≤ A) (c : E) (s : ℝ) :
    |ev σ u c s| ≤ A := by
  have := cpt_tilted_prob hm (T := shellTilt c s) (by unfold shellTilt; fun_prop)
  have h := norm_integral_le_of_norm_le_const (μ := σ.tilted (shellTilt c s)) (f := u) (C := A)
    (by filter_upwards [tilted_mem hm (shellTilt c s)] with x hx using hu x hx)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

/-- The mean of `⟪p, ·⟫` under a tilt, as a function of the linear part of the tilt, agrees with its
first-order expansion up to an error at most `6 R³ ‖p‖ ‖b‖²`. -/
private lemma mean_expand [IsProbabilityMeasure σ] (hm : ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R)
    (hR : 0 ≤ R) (p c b : E) (s : ℝ) :
    |ev σ (fun x => ⟪p, x⟫) (c + b) s - ev σ (fun x => ⟪p, x⟫) c s -
      (ev σ (fun x => ⟪p, x⟫ * ⟪b, x⟫) c s -
        ev σ (fun x => ⟪p, x⟫) c s * ev σ (fun x => ⟪b, x⟫) c s)| ≤
      6 * R ^ 3 * ‖p‖ * ‖b‖ ^ 2 := by
  let P (r : ℝ) := ev σ (fun x => ⟪p, x⟫) (c + r • b) s
  let Q (r : ℝ) := ev σ (fun x => ⟪b, x⟫) (c + r • b) s
  let PQ (r : ℝ) := ev σ (fun x => ⟪p, x⟫ * ⟪b, x⟫) (c + r • b) s
  let QQ (r : ℝ) := ev σ (fun x => ⟪b, x⟫ * ⟪b, x⟫) (c + r • b) s
  let PQQ (r : ℝ) := ev σ (fun x => ⟪p, x⟫ * ⟪b, x⟫ * ⟪b, x⟫) (c + r • b) s
  have d1 (r) : HasDerivAt P (PQ r - P r * Q r) r := ev_line hm (by fun_prop) c b s r
  have d2 (r) : HasDerivAt Q (QQ r - Q r * Q r) r := ev_line hm (by fun_prop) c b s r
  have d3 (r) : HasDerivAt PQ (PQQ r - PQ r * Q r) r := ev_line hm (by fun_prop) c b s r
  have d4 (r) : HasDerivAt (fun r => PQ r - P r * Q r)
      (PQQ r - PQ r * Q r - ((PQ r - P r * Q r) * Q r + P r * (QQ r - Q r * Q r))) r :=
    (d3 r).sub ((d1 r).mul (d2 r))
  have hin (v x : E) (hx : x ∈ Metric.closedBall (0 : E) R) : |⟪v, x⟫| ≤ ‖v‖ * R := by
    refine (abs_real_inner_le_norm v x).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg v))
    simpa using hx
  have bP (r) : |P r| ≤ ‖p‖ * R := ev_abs_le hm (hin p) _ _
  have bQ (r) : |Q r| ≤ ‖b‖ * R := ev_abs_le hm (hin b) _ _
  have bPQ (r) : |PQ r| ≤ ‖p‖ * R * (‖b‖ * R) := ev_abs_le hm (fun x hx => by
    rw [abs_mul]; exact mul_le_mul (hin p x hx) (hin b x hx) (abs_nonneg _) (by positivity)) _ _
  have bQQ (r) : |QQ r| ≤ ‖b‖ * R * (‖b‖ * R) := ev_abs_le hm (fun x hx => by
    rw [abs_mul]; exact mul_le_mul (hin b x hx) (hin b x hx) (abs_nonneg _) (by positivity)) _ _
  have bPQQ (r) : |PQQ r| ≤ ‖p‖ * R * (‖b‖ * R) * (‖b‖ * R) := ev_abs_le hm (fun x hx => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hin p x hx) (hin b x hx) (abs_nonneg _) (by positivity))
      (hin b x hx) (abs_nonneg _) (by positivity)) _ _
  have hbd (r) : ‖PQQ r - PQ r * Q r - ((PQ r - P r * Q r) * Q r + P r * (QQ r - Q r * Q r))‖ ≤
      6 * R ^ 3 * ‖p‖ * ‖b‖ ^ 2 := by
    have hA : 0 ≤ ‖p‖ * R := by positivity
    have hB : 0 ≤ ‖b‖ * R := by positivity
    have e1 : |PQ r * Q r| ≤ ‖p‖ * R * (‖b‖ * R) * (‖b‖ * R) := by
      rw [abs_mul]; exact mul_le_mul (bPQ r) (bQ r) (abs_nonneg _) (by positivity)
    have e2 : |P r * Q r * Q r| ≤ ‖p‖ * R * (‖b‖ * R) * (‖b‖ * R) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (bP r) (bQ r) (abs_nonneg _) hA) (bQ r) (abs_nonneg _)
        (by positivity)
    have e3 : |P r * QQ r| ≤ ‖p‖ * R * (‖b‖ * R * (‖b‖ * R)) := by
      rw [abs_mul]; exact mul_le_mul (bP r) (bQQ r) (abs_nonneg _) hA
    have e4 := bPQQ r
    rw [Real.norm_eq_abs]
    rw [abs_le] at e1 e2 e3 e4 ⊢
    constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope P (fun r => PQ r - P r * Q r) zero_lt_one
    (fun r _ => (d1 r).continuousAt.continuousWithinAt) (fun r _ => d1 r)
  have h1 := (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (d4 r).hasDerivWithinAt) (fun r _ => hbd r) (mem_univ (0 : ℝ)) (mem_univ ξ)
  rw [hs] at h1
  simp only [P, Q, PQ, one_smul, zero_smul, add_zero, sub_zero, div_one] at h1
  refine h1.trans ?_
  rw [Real.norm_of_nonneg hξ.1.le]
  exact mul_le_of_le_one_right (by positivity) hξ.2.le

private lemma hasFDerivAt_ker (ε : ℝ) (x : E) : HasFDerivAt (ker (n := n) ε)
    (-(ε⁻¹ * ker ε x) • InnerProductSpace.toDual ℝ E x) x := by
  have h1 : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := (((h1.const_mul ε⁻¹).mul_const (2 : ℝ)⁻¹).neg.exp).mul_const
    (∫ y : E, exp (shellTilt (ε⁻¹ • (0 : E)) ε⁻¹ y))⁻¹
  have h3 : ker (n := n) ε = fun x => exp (-(ε⁻¹ * ‖x‖ ^ 2 * (2 : ℝ)⁻¹)) *
      (∫ y : E, exp (shellTilt (ε⁻¹ • (0 : E)) ε⁻¹ y))⁻¹ := by
    funext x
    rw [ker_eq, div_eq_mul_inv, div_eq_mul_inv]
  rw [h3]
  refine h2.congr_fderiv ?_
  ext v
  simp
  ring

/-- The smoothed density is `C¹`, with the stated logarithmic gradient. -/
private lemma dens_deriv (hσ : Strong σ R t) (hε : 0 < ε) :
    ContDiff ℝ 1 (dens σ ε) ∧
      ∀ x v, fderiv ℝ (dens σ ε) x v = -(dens σ ε x * ⟪v, lgrad σ ε x⟫) := by
  have := hσ.prob
  have hp := hσ.prior
  obtain ⟨hr, hr'⟩ := hp.raw_smooth hε (f := fun _ => 1) continuous_const ⟨1, by simp⟩
  have he : dens σ ε = fun x => ker ε x * raw σ ε (fun _ => 1) (ε⁻¹ • x) :=
    funext fun x => dens_eq ε x
  have hk : ContDiff ℝ 1 (ker (n := n) ε) := by
    have hi : ContDiff ℝ 1 fun x : E => ⟪ε⁻¹ • (0 : E), x⟫ := contDiff_const.inner ℝ contDiff_id
    have hq : ContDiff ℝ 1 fun x : E => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
    unfold ker shellTilt
    fun_prop
  have hs : ContDiff ℝ 1 fun x : E => raw σ ε (fun _ => 1) (ε⁻¹ • x) := hr.comp (by fun_prop)
  refine ⟨he ▸ hk.mul hs, fun x v => ?_⟩
  have h1 : HasFDerivAt (fun x : E => raw σ ε (fun _ => 1) (ε⁻¹ • x))
      (ε⁻¹ • fderiv ℝ (raw σ ε fun _ => 1) (ε⁻¹ • x)) x := by
    have h2 := (hr.differentiable_one (ε⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul ε⁻¹)
    refine h2.congr_fderiv ?_
    ext v
    simp
  have h3 := (hasFDerivAt_ker ε x).mul h1
  rw [he]
  change fderiv ℝ (ker ε * fun x => raw σ ε (fun _ => 1) (ε⁻¹ • x)) x v = _
  have h4 : avg σ ε (fun z => ⟪v, z⟫) x * raw σ ε (fun _ => 1) (ε⁻¹ • x) =
      raw σ ε (fun z => ⟪v, z⟫) (ε⁻¹ • x) := by
    rw [avg_eq_div, div_mul_cancel₀ _ (hp.raw_pos hε (ε⁻¹ • x)).ne']
  rw [h3.fderiv, inner_lgrad hp hε]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hr',
    InnerProductSpace.toDual_apply_apply, one_mul, real_inner_comm v x, ← h4]
  ring

private lemma lgrad_cont (hσ : Strong σ R t) : Continuous (lgrad σ ε) := by
  have := hσ.prob
  have h (v : E) : Continuous fun y : E => ∫ x, ⟪v, x⟫ ∂posterior σ ε y := by
    have hp : Continuous fun y : E => (ε⁻¹ • y, ε⁻¹) :=
      (continuous_id.const_smul ε⁻¹).prodMk continuous_const
    have he : (fun y : E => ∫ x, ⟪v, x⟫ ∂posterior σ ε y) =
        (fun p : E × ℝ => ev σ (fun x => ⟪v, x⟫) p.1 p.2) ∘ fun y : E => (ε⁻¹ • y, ε⁻¹) := rfl
    rw [he]
    exact (ev_cont hσ.mem (continuous_const.inner continuous_id)).comp hp
  have hm : Continuous (pmean σ ε) := by
    unfold pmean
    exact continuous_finsetSum _ fun i _ =>
      (h (EuclideanSpace.basisFun (Fin n) ℝ i)).smul continuous_const
  unfold lgrad
  exact (continuous_id.sub hm).const_smul ε⁻¹

/-- Integration by parts for the posterior laws of the smoothed law, for bounded `C¹` functions with
bounded derivative. -/
private lemma smooth_parts (hσ : Strong σ R t) (hε : 0 < ε) {h : ℝ} (hh : 0 < h) (hf : Nice f)
    (y v : E) :
    ∫ x, fderiv ℝ f x v ∂posterior (smooth σ ε) h y =
      h⁻¹ * cov[f, fun x => ⟪v, x⟫; posterior (smooth σ ε) h y] +
        cov[f, fun x => ⟪v, lgrad σ ε x⟫; posterior (smooth σ ε) h y] := by
  have := hσ.prob
  have hp := hσ.prior
  obtain ⟨hdC, hd'⟩ := dens_deriv hσ hε
  have hdc := hdC.continuous
  have hν := smooth_prior hσ hε hdc
  have hνp := smooth_prob (σ := σ) hε
  have hτ := hν.prob hh y
  let τ := posterior (smooth σ ε) h y
  let T := shellTilt (h⁻¹ • y) h⁻¹
  let W (x : E) := dens σ ε x * exp (T x)
  let Z := ∫ x, exp (T x) ∂smooth σ ε
  have hZ : 0 < Z := integral_exp_pos (hν.integrable_tilt hh _)
  have hTc : Continuous T := by unfold T shellTilt; fun_prop
  have hGc := lgrad_cont (ε := ε) hσ
  -- expectations as weighted Lebesgue integrals
  have hint (u : E → ℝ) (hu : Integrable u τ) : Integrable (fun x => W x * u x) volume := by
    have h1 := (integrable_tilted_iff (hν.integrable_tilt hh (h⁻¹ • y)) u).mp hu
    rw [smooth_eq hε hdc, integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (dens_pos hp hε x).le, W, T]
    ring
  have hval (u : E → ℝ) : ∫ x, W x * u x = Z * ∫ x, u x ∂τ := by
    have h1 : ∫ x, u x ∂τ = ∫ x, (exp (T x) / Z) • u x ∂smooth σ ε := integral_tilted _ _
    rw [h1, ← integral_const_mul]
    conv_rhs => rw [smooth_eq hε hdc]
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (dens_pos hp hε x).le, W]
    field_simp
  -- the logarithmic derivative of the weight
  let ψ (x : E) := h⁻¹ * ⟪v, x⟫ + ⟪v, lgrad σ ε x⟫ - h⁻¹ * ⟪v, y⟫
  have hWd (x : E) : DifferentiableAt ℝ W x ∧ fderiv ℝ W x v = -(W x * ψ x) := by
    have h1 : HasFDerivAt T (h⁻¹ • InnerProductSpace.toDual ℝ E y -
        h⁻¹ • InnerProductSpace.toDual ℝ E x) x := by
      have e1 : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      have e2 : HasFDerivAt (fun x : E => ⟪h⁻¹ • y, x⟫)
          (InnerProductSpace.toDual ℝ E (h⁻¹ • y)) x :=
        (InnerProductSpace.toDual ℝ E (h⁻¹ • y)).hasFDerivAt
      have e3 := e2.sub ((e1.const_mul h⁻¹).mul_const (2 : ℝ)⁻¹)
      have e4 : T = fun x : E => ⟪h⁻¹ • y, x⟫ - h⁻¹ * ‖x‖ ^ 2 * (2 : ℝ)⁻¹ := by
        funext x
        simp only [T, shellTilt, div_eq_mul_inv]
      rw [e4]
      refine e3.congr_fderiv ?_
      ext v
      simp
      ring
    have h2 := (hdC.differentiable_one x).hasFDerivAt.mul h1.exp
    refine ⟨h2.differentiableAt, ?_⟩
    change fderiv ℝ (dens σ ε * fun x => exp (T x)) x v = _
    rw [h2.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hd',
      _root_.sub_apply, InnerProductSpace.toDual_apply_apply, W, ψ,
      real_inner_comm v x, real_inner_comm v y]
    ring
  have hfc := hf.1.continuous
  have hlin : MemLp (fun x => ⟪v, x⟫) 2 τ := (linear_mem hν hh y v).1
  have hG₂ : MemLp (fun x => ⟪v, lgrad σ ε x⟫) 2 τ := by
    simp_rw [inner_lgrad hp hε]
    refine (hlin.sub (MemLp.of_bound ?_ (‖v‖ * R) (ae_of_all _ fun x => ?_))).const_mul _
    · exact ((ev_cont hσ.mem (f := fun x => ⟪v, x⟫) (by fun_prop)).comp
        (show Continuous fun y : E => (ε⁻¹ • y, ε⁻¹) by fun_prop)).aestronglyMeasurable
    · refine ev_abs_le hσ.mem (fun z hz => ?_) _ _
      refine (abs_real_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg v))
      simpa using hz
  have hψ₂ : MemLp ψ 2 τ := ((hlin.const_mul _).add hG₂).sub (memLp_const _)
  have hψi : Integrable ψ τ := hψ₂.integrable one_le_two
  have hfm : MemLp f 2 τ := hf.bc.memLp τ
  have key (u : E → ℝ) (hu : Nice u) : ∫ x, fderiv ℝ u x v ∂τ = ∫ x, u x * ψ x ∂τ := by
    have hum : MemLp u 2 τ := hu.bc.memLp τ
    have huψ : Integrable (fun x => u x * ψ x) τ := hum.integrable_mul hψ₂
    have e1 := hint _ ((hu.dir v).integrable τ)
    have e2 : Integrable (fun x => fderiv ℝ W x v * u x) volume := by
      refine ((hint _ huψ).neg).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.neg_apply, (hWd x).2]
      ring
    have e3 := hint _ (hu.bc.integrable τ)
    have e4 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable e2 e1 e3
      (fun x _ => (hWd x).1) (fun x _ => hu.1.differentiable_one x)
    have e5 : (∫ x, fderiv ℝ W x v * u x) = -(Z * ∫ x, u x * ψ x ∂τ) := by
      rw [← hval, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [(hWd x).2]
      ring
    rw [hval, e5, neg_neg] at e4
    exact mul_left_cancel₀ hZ.ne' e4
  have h0 : ∫ x, ψ x ∂τ = 0 := by
    have h1 := key (fun _ => 1) ⟨contDiff_const, ⟨1, by simp⟩, 0, by simp⟩
    simpa using h1.symm
  have h1 : cov[f, ψ; τ] = ∫ x, f x * ψ x ∂τ := by
    rw [covariance_eq_sub hfm hψ₂, h0, mul_zero, sub_zero]
    rfl
  change ∫ x, fderiv ℝ f x v ∂τ = _
  rw [key f hf, ← h1]
  have h2 : ψ = fun x => ((fun x => h⁻¹ * ⟪v, x⟫) + fun x => ⟪v, lgrad σ ε x⟫) x +
      -(h⁻¹ * ⟪v, y⟫) := by
    funext x
    simp only [ψ, Pi.add_apply]
    ring
  rw [h2, covariance_add_const_right (((hlin.const_mul _).add hG₂).integrable one_le_two),
    covariance_add_right hfm (hlin.const_mul _) hG₂, covariance_const_mul_right]

/-- The smoothed law satisfies the curvature hypotheses with lower bound `t / (1 + t ε)`. -/
private lemma smooth_curv (hσ : Strong σ R t) (hR : 0 ≤ R) (hε : 0 < ε) :
    Curv (smooth σ ε) (t / (1 + t * ε)) (6 * R ^ 3 * ε⁻¹ ^ 3) (lgrad σ ε) (lhess σ ε) := by
  have := hσ.prob
  have hp := hσ.prior
  have ht := hσ.pos
  have hi : 0 < ε⁻¹ := inv_pos.mpr hε
  refine ⟨by positivity, by positivity, lgrad_cont hσ, fun a p => ?_, fun a p x => ?_,
    fun h hh f hf y v => smooth_parts hσ hε hh hf y v⟩
  · have hτ := hp.prob hε a
    obtain ⟨h1, h2⟩ := linear_mem hp hε a p
    have h3 : MidpointBound (posterior σ ε a) ((t + ε⁻¹)⁻¹)⁻¹ := by
      rw [inv_inv]
      exact hσ.mid _ _
    have h4 := linear_variance h3 (by positivity) p h1 h2
    rw [real_inner_comm, inner_lhess hp hε, covariance_self h1.aemeasurable,
      real_inner_self_eq_norm_sq]
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hi.le) hi.le
    have h6 : t / (1 + t * ε) * ‖p‖ ^ 2 =
        ε⁻¹ * (‖p‖ ^ 2 - ε⁻¹ * ((t + ε⁻¹)⁻¹ * ‖p‖ ^ 2)) := by
      field_simp
      ring
    rw [h6]
    linarith
  · have h1 := mean_expand hσ.mem hR p (ε⁻¹ • a) (ε⁻¹ • (x - a)) ε⁻¹
    rw [← smul_add, add_sub_cancel, norm_smul, Real.norm_of_nonneg hi.le] at h1
    rw [inner_sub_right, inner_lgrad hp hε, inner_lgrad hp hε, inner_lhess hp hε]
    have hτ := hp.prob hε a
    have h2 : cov[fun z => ⟪p, z⟫, fun z => ⟪x - a, z⟫; posterior σ ε a] =
        ev σ (fun z => ⟪p, z⟫ * ⟪x - a, z⟫) (ε⁻¹ • a) ε⁻¹ -
          ev σ (fun z => ⟪p, z⟫) (ε⁻¹ • a) ε⁻¹ * ev σ (fun z => ⟪x - a, z⟫) (ε⁻¹ • a) ε⁻¹ :=
      covariance_eq_sub (linear_mem hp hε a p).1 (linear_mem hp hε a (x - a)).1
    have h3 : ev σ (fun z => ⟪p, z⟫ * ⟪ε⁻¹ • (x - a), z⟫) (ε⁻¹ • a) ε⁻¹ =
        ε⁻¹ * ev σ (fun z => ⟪p, z⟫ * ⟪x - a, z⟫) (ε⁻¹ • a) ε⁻¹ := by
      rw [ev, ev, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [real_inner_smul_left]
      ring
    have h4 : ev σ (fun z => ⟪ε⁻¹ • (x - a), z⟫) (ε⁻¹ • a) ε⁻¹ =
        ε⁻¹ * ev σ (fun z => ⟪x - a, z⟫) (ε⁻¹ • a) ε⁻¹ := by
      rw [ev, ev, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [real_inner_smul_left]
    rw [h3, h4] at h1
    change |ε⁻¹ * (⟪p, x⟫ - ev σ (fun z => ⟪p, z⟫) (ε⁻¹ • x) ε⁻¹) -
      ε⁻¹ * (⟪p, a⟫ - ev σ (fun z => ⟪p, z⟫) (ε⁻¹ • a) ε⁻¹) -
      ε⁻¹ * (⟪p, x - a⟫ - ε⁻¹ * _)| ≤ _
    rw [h2, inner_sub_right]
    have h5 := mul_le_mul_of_nonneg_left h1 hi.le
    rw [← abs_of_pos hi, ← abs_mul, abs_of_pos hi] at h5
    rw [← abs_neg]
    refine (le_of_eq (congrArg abs ?_)).trans (h5.trans (le_of_eq ?_)) <;> ring

private lemma noisy_tendsto [IsProbabilityMeasure σ] (hf : BddCont f) :
    Tendsto (fun ε => noisy σ ε f) (𝓝[>] 0) (𝓝 (∫ x, f x ∂σ)) := by
  obtain ⟨M, hM⟩ := hf.2
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ (integrable_const _)
    (ae_of_all _ fun x => tendsto_gaussian_avg hf.1 hf.2 x)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (avg_bc prior_volume hε hf).1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine ae_of_all _ fun x => ?_
    have := (prior_volume (n := n)).prob hε x
    simpa [avg] using norm_integral_le_of_norm_le_const (μ := posterior volume ε x)
      (ae_of_all _ hM)

/-- **Improved Lichnerowicz inequality.** Let `σ` be a strongly log-concave law with parameter `t`,
supported in a ball, such that every linear function `⟪v, ·⟫` has variance at most `L ‖v‖²`.
Then `σ` satisfies the Poincaré inequality with constant `√(L / t)`, for bounded `C¹` functions with
bounded derivative. -/
private theorem improved (hσ : Strong σ R t) (hR : 0 ≤ R) {L : ℝ} (hL : 0 ≤ L)
    (hlin : ∀ v : E, Var[fun x => ⟪v, x⟫; σ] ≤ L * ‖v‖ ^ 2) (hf : Nice f) :
    Var[f; σ] ≤ √(L / t) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂σ := by
  have := hσ.prob
  have ht := hσ.pos
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), noisy σ ε (fun x => f x ^ 2) - noisy σ ε f ^ 2 ≤
      √((L + ε) / (t / (1 + t * ε))) * noisy σ ε (fun x => ‖fderiv ℝ f x‖ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    have hdc := (dens_deriv hσ hε).1.continuous
    have := smooth_prob (σ := σ) hε
    have h2 := improved_smooth (smooth_prior hσ hε hdc) (smooth_curv hσ hR hε)
      (L := L + ε) (C₀ := ε + t⁻¹) (by positivity) (smooth_linear hσ hε hlin) (by positivity)
      (fun g hg => smooth_poincare hσ hε hg) hf
    rw [smooth_integral hε hf.normSq, variance_eq_sub (hf.bc.memLp _)] at h2
    rw [← smooth_integral hε hf.bc, ← smooth_integral hε hf.bc.sq]
    exact h2
  have h3 : Tendsto (fun ε => √((L + ε) / (t / (1 + t * ε)))) (𝓝[>] (0 : ℝ)) (𝓝 √(L / t)) := by
    have hc : ContinuousAt (fun ε => √((L + ε) / (t / (1 + t * ε)))) 0 := by
      refine ContinuousAt.sqrt (ContinuousAt.div (by fun_prop)
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)) (by simpa using ht.ne'))
    have := hc.tendsto
    simp only [add_zero, mul_zero, div_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [variance_eq_sub (hf.bc.memLp _)]
  exact le_of_tendsto_of_tendsto ((noisy_tendsto hf.bc.sq).sub ((noisy_tendsto hf.bc).pow 2))
    (h3.mul (noisy_tendsto hf.normSq)) h1

end MathlibExt.Probability.ThinShell

end

/-! ### Jets along lines and a maximum principle on a region -/

section

open MeasureTheory Real Set Filter Finset
open scoped Topology RealInnerProductSpace

namespace MathlibExt.Probability.ThinShell

variable {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
  {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {c : EuclideanSpace ℝ (Fin n)} {t τ τ' : ℝ}
  {g q g' q' : Fin n → ℝ}

/-- The function `u` has time derivative `τ` at `(c, t)`. For each `k` it is differentiable on the
line through `c` in the direction `b k`,
    with first and second derivatives `g k` and `q k` at `c`. -/
private structure Jet (b : OrthonormalBasis (Fin n) ℝ E) (u : E → ℝ → ℝ) (c : E) (t τ : ℝ)
    (g q : Fin n → ℝ) : Prop where
  time : HasDerivAt (u c) τ t
  space : ∀ k, ∃ u' : ℝ → ℝ, (∀ s, HasDerivAt (fun r => u (c + r • b k) t) (u' s) s) ∧
    u' 0 = g k ∧ HasDerivAt u' (q k) 0

/-- The value of the generator with drift `β` on a function with these derivatives. -/
private noncomputable def generator (β : Fin n → ℝ) (τ : ℝ) (g q : Fin n → ℝ) : ℝ :=
  τ + ∑ k, (q k / 2 + β k * g k)

private lemma Jet.mul (hu : Jet b u c t τ g q) (hv : Jet b v c t τ' g' q') :
    Jet b (fun x s => u x s * v x s) c t (τ * v c t + u c t * τ')
      (fun k => g k * v c t + u c t * g' k)
      (fun k => q k * v c t + 2 * (g k * g' k) + u c t * q' k) := by
  refine ⟨hu.time.mul hv.time, fun k => ?_⟩
  obtain ⟨u', h1, h2, h3⟩ := hu.space k
  obtain ⟨v', h4, h5, h6⟩ := hv.space k
  refine ⟨_, fun s => (h1 s).mul (h4 s), by simp [h2, h5], ?_⟩
  have h7 := (h3.mul (h4 0)).add ((h1 0).mul h6)
  refine h7.congr_deriv ?_
  simp only [zero_smul, add_zero, h2, h5]
  ring

private lemma Jet.sub (hu : Jet b u c t τ g q) (hv : Jet b v c t τ' g' q') :
    Jet b (fun x s => u x s - v x s) c t (τ - τ') (fun k => g k - g' k) (fun k => q k - q' k) := by
  refine ⟨hu.time.sub hv.time, fun k => ?_⟩
  obtain ⟨u', h1, h2, h3⟩ := hu.space k
  obtain ⟨v', h4, h5, h6⟩ := hv.space k
  exact ⟨_, fun s => (h1 s).sub (h4 s), by simp [h2, h5], h3.sub h6⟩

private lemma Jet.timeFn (b : OrthonormalBasis (Fin n) ℝ E) (c : E) {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d t) : Jet b (fun _ s => f s) c t d 0 0 :=
  ⟨hf, fun _ => ⟨0, fun s => hasDerivAt_const s _, rfl, hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩⟩

private lemma Jet.comp {F F' : ℝ → ℝ} {F'' : ℝ} (hu : Jet b u c t τ g q) (hpos : ∀ x s, 0 < u x s)
    (hF : ∀ z, 0 < z → HasDerivAt F (F' z) z) (hF' : HasDerivAt F' F'' (u c t)) :
    Jet b (fun x s => F (u x s)) c t (F' (u c t) * τ) (fun k => F' (u c t) * g k)
      (fun k => F'' * g k ^ 2 + F' (u c t) * q k) := by
  refine ⟨(hF _ (hpos _ _)).comp t hu.time, fun k => ?_⟩
  obtain ⟨u', h1, h2, h3⟩ := hu.space k
  refine ⟨fun s => F' (u (c + s • b k) t) * u' s, fun s =>
    HasDerivAt.comp s (h := fun r => u (c + r • b k) t) (hF _ (hpos _ _)) (h1 s),
    by simp [h2], ?_⟩
  have h4 : HasDerivAt F' F'' (u (c + (0 : ℝ) • b k) t) := by simpa using hF'
  have h5 := (HasDerivAt.comp (0 : ℝ) (h := fun r => u (c + r • b k) t) h4 (h1 0)).mul h3
  refine h5.congr_deriv ?_
  simp only [Function.comp_apply, zero_smul, add_zero, h2]
  ring

private lemma gen_mul (β : Fin n → ℝ) (x y : ℝ) :
    generator β (τ * y + x * τ') (fun k => g k * y + x * g' k)
      (fun k => q k * y + 2 * (g k * g' k) + x * q' k) =
    generator β τ g q * y + x * generator β τ' g' q' + ∑ k, g k * g' k := by
  have h : ∑ k, ((q k * y + 2 * (g k * g' k) + x * q' k) / 2 + β k * (g k * y + x * g' k)) =
      (∑ k, (q k / 2 + β k * g k)) * y + x * ∑ k, (q' k / 2 + β k * g' k) + ∑ k, g k * g' k := by
    rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  change τ * y + x * τ' + ∑ k, ((q k * y + 2 * (g k * g' k) + x * q' k) / 2 +
    β k * (g k * y + x * g' k)) = _
  rw [h]
  unfold generator
  ring

private lemma gen_sub (β : Fin n → ℝ) :
    generator β (τ - τ') (fun k => g k - g' k) (fun k => q k - q' k) =
        generator β τ g q - generator β τ' g' q' := by
  have h : ∑ k, ((q k - q' k) / 2 + β k * (g k - g' k)) =
      ∑ k, (q k / 2 + β k * g k) - ∑ k, (q' k / 2 + β k * g' k) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  change τ - τ' + ∑ k, ((q k - q' k) / 2 + β k * (g k - g' k)) = _
  rw [h]
  unfold generator
  ring

private lemma gen_comp (β : Fin n → ℝ) (d e : ℝ) :
    generator β (d * τ) (fun k => d * g k) (fun k => e * g k ^ 2 + d * q k) =
      d * generator β τ g q + e / 2 * ∑ k, g k ^ 2 := by
  have h : ∑ k, ((e * g k ^ 2 + d * q k) / 2 + β k * (d * g k)) =
      d * ∑ k, (q k / 2 + β k * g k) + e / 2 * ∑ k, g k ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  change d * τ + ∑ k, ((e * g k ^ 2 + d * q k) / 2 + β k * (d * g k)) = _
  rw [h]
  unfold generator
  ring

/-- The first and second derivative conditions at a local maximum. -/
private lemma second_nonpos_of_localMax {f f' : ℝ → ℝ} {d : ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hd : HasDerivAt f' d 0) (hm : ∀ᶠ s in 𝓝 0, f s ≤ f 0) : f' 0 = 0 ∧ d ≤ 0 := by
  have h0 : f' 0 = 0 := IsLocalMax.hasDerivAt_eq_zero hm (hf 0)
  refine ⟨h0, ?_⟩
  by_contra! hpos
  have h1 := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ≤ f 0 := nhdsWithin_le_nhds hm
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h1
  have hδ : 0 < δ := hδ
  obtain ⟨r, ⟨hr, hrδ⟩, hr0⟩ := ((h2.and (nhdsWithin_le_nhds
    (gt_mem_nhds hδ : ∀ᶠ s in 𝓝 (0 : ℝ), s < δ))).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope f f' hr0
    (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun s _ => hf s)
  have h3 : 0 < ξ⁻¹ • (f' (0 + ξ) - f' 0) := hs ⟨hξ.1, hξ.2.trans hrδ⟩
  rw [zero_add, h0, sub_zero, smul_eq_mul, he, sub_zero] at h3
  exact h3.not_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hξ.1.le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hr0.le))

private lemma jet_norm_sq (b : OrthonormalBasis (Fin n) ℝ E) (c : E) (t : ℝ) :
    Jet b (fun x _ => 1 + ‖x‖ ^ 2) c t 0 (fun k => 2 * ⟪c, b k⟫) (fun _ => 2) := by
  refine ⟨hasDerivAt_const _ _, fun k => ⟨fun s => 2 * ⟪c, b k⟫ + 2 * s, fun s => ?_, by simp, ?_⟩⟩
  · have h1 : (fun r : ℝ => 1 + ‖c + r • b k‖ ^ 2) =
        fun r => 1 + (‖c‖ ^ 2 + 2 * ⟪c, b k⟫ * r + r ^ 2) := by
      funext r
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, b.norm_eq_one, mul_one,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [h1]
    have h2 := ((((hasDerivAt_id' s).const_mul (2 * ⟪c, b k⟫)).const_add (‖c‖ ^ 2)).add
      ((hasDerivAt_id' s).pow 2)).const_add 1
    refine h2.congr_deriv ?_
    simp
  · simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add (2 * ⟪c, b k⟫)

/-- **A maximum principle on a region.** Let `G` and `y` be continuous. Suppose that, for times in
`[t₀, T]`, `G` is bounded above where `1 / 2 ≤ y`, that `G ≤ L` where `y = 1 / 2` and, where
`1 / 2 ≤ y`, at time `T`, and that where `1 / 2 < y` before time `T` some generator with drift of
squared norm at most `M` is nonnegative on `G`. Then `G ≤ L` at time `t₀` where `1 / 2 ≤ y`. -/
private theorem region_max {G y : E → ℝ → ℝ} {t₀ T A M L : ℝ} (h0 : t₀ < T) (hM : 0 ≤ M)
    (hGc : Continuous fun p : E × ℝ => G p.1 p.2) (hyc : Continuous fun p : E × ℝ => y p.1 p.2)
    (hA : ∀ x, ∀ s ∈ Icc t₀ T, 1 / 2 ≤ y x s → G x s ≤ A)
    (hb : ∀ x, ∀ s ∈ Icc t₀ T, y x s = 1 / 2 → G x s ≤ L)
    (hT : ∀ x, 1 / 2 ≤ y x T → G x T ≤ L)
    (hin : ∀ x, ∀ s ∈ Ico t₀ T, 1 / 2 < y x s → ∃ b β τ g q, Jet b G x s τ g q ∧
      ∑ k, β k ^ 2 ≤ M ∧ 0 ≤ generator β τ g q) (x₀ : E) (hx₀ : 1 / 2 ≤ y x₀ t₀) :
    G x₀ t₀ ≤ L := by
  by_contra! hgt
  let a := (n : ℝ) + M + 1
  have ha : 0 < a := by unfold a; positivity
  let w (x : E) (s : ℝ) := exp (-a * s) * (1 + ‖x‖ ^ 2)
  have hw (x s) : 0 < w x s := by unfold w; positivity
  have hwc : Continuous fun p : E × ℝ => w p.1 p.2 := by unfold w; fun_prop
  let η := (G x₀ t₀ - L) / (2 * w x₀ t₀)
  have hη : 0 < η := div_pos (sub_pos.mpr hgt) (mul_pos two_pos (hw _ _))
  let F (x : E) (s : ℝ) := G x s - η * w x s
  have hFc : Continuous fun p : E × ℝ => F p.1 p.2 := hGc.sub (hwc.const_mul η)
  have hF0 : L < F x₀ t₀ := by
    have h1 : η * w x₀ t₀ = (G x₀ t₀ - L) / 2 := by
      have := (hw x₀ t₀).ne'
      unfold η
      field_simp
    change L < G x₀ t₀ - η * w x₀ t₀
    rw [h1]
    linarith
  let Z := {p : E × ℝ | p.2 ∈ Icc t₀ T ∧ 1 / 2 ≤ y p.1 p.2}
  have hZc : IsClosed Z := (isClosed_Icc.preimage continuous_snd).inter
    (isClosed_le continuous_const hyc)
  let ρ := √(max (A - F x₀ t₀) 0 / (η * exp (-a * T))) + ‖x₀‖
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  let Z' := Z ∩ (Metric.closedBall (0 : E) ρ ×ˢ Icc t₀ T)
  have hZ' : IsCompact Z' :=
    ((isCompact_closedBall (0 : E) ρ).prod isCompact_Icc).inter_left hZc
  have hmem : (x₀, t₀) ∈ Z' := ⟨⟨left_mem_Icc.mpr h0.le, hx₀⟩,
    mem_closedBall_zero_iff.mpr (le_add_of_nonneg_left (sqrt_nonneg _)), left_mem_Icc.mpr h0.le⟩
  obtain ⟨⟨x, s⟩, hxs, hmax⟩ := hZ'.exists_isMaxOn ⟨_, hmem⟩ hFc.continuousOn
  have hall (z : E) (r : ℝ) (hz : (z, r) ∈ Z) : F z r ≤ F x s := by
    by_cases hn : ‖z‖ ≤ ρ
    · exact hmax (show (z, r) ∈ Z' from ⟨hz, by simpa using hn, hz.1⟩)
    · refine le_trans ?_ (hmax hmem)
      push Not at hn
      have h1 := hA z r hz.1 hz.2
      have h2 : exp (-a * T) ≤ exp (-a * r) :=
        exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz.1.2 (neg_nonpos.mpr ha.le))
      have h3 : √(max (A - F x₀ t₀) 0 / (η * exp (-a * T))) < ‖z‖ :=
        lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) hn
      rw [sqrt_lt' ((sqrt_nonneg _).trans_lt h3), div_lt_iff₀ (by positivity)] at h3
      have h4 : η * exp (-a * T) * ‖z‖ ^ 2 ≤ η * w z r := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hη.le
        exact mul_le_mul h2 (by linarith) (sq_nonneg _) (exp_pos _).le
      have h5 := le_max_left (A - F x₀ t₀) 0
      change G z r - η * w z r ≤ F x₀ t₀
      linarith
  have hsI : s ∈ Icc t₀ T := hxs.1.1
  have hy : 1 / 2 ≤ y x s := hxs.1.2
  have hGL : L < G x s := by
    have h1 : F x₀ t₀ ≤ F x s := hmax hmem
    have h2 : F x s = G x s - η * w x s := rfl
    linarith [mul_pos hη (hw x s)]
  have hy' : 1 / 2 < y x s := lt_of_le_of_ne hy fun h => (hb x s hsI h.symm).not_gt hGL
  have hsT : s < T := lt_of_le_of_ne hsI.2 fun h => by
    subst h
    exact (hT x hy).not_gt hGL
  obtain ⟨b, β, τ, g, q, hJ, hβ, hop⟩ := hin x s ⟨hsI.1, hsT⟩ hy'
  have hwd : HasDerivAt (fun r => η * exp (-a * r)) (-a * (η * exp (-a * s))) s := by
    refine (((hasDerivAt_id' s).const_mul (-a)).exp.const_mul η).congr_deriv ?_
    ring
  have hJw := (Jet.timeFn b x hwd).mul (jet_norm_sq b x s)
  have hJF := hJ.sub hJw
  have hFeq : (fun z r => G z r - η * exp (-a * r) * (1 + ‖z‖ ^ 2)) = F := by
    funext z r
    simp only [F, w]
    ring
  rw [hFeq] at hJF
  obtain ⟨τF, gF, qF, hJF, hgen⟩ : ∃ τF gF qF, Jet b F x s τF gF qF ∧
      generator β τF gF qF = generator β τ g q - generator β _ _ _ := ⟨_, _, _, hJF, gen_sub β⟩
  -- first and second order conditions
  have hsp (k : Fin n) : gF k = 0 ∧ qF k ≤ 0 := by
    obtain ⟨u', h1, h2, h3⟩ := hJF.space k
    have hc : Continuous fun r : ℝ => y (x + r • b k) s :=
      hyc.comp (show Continuous fun r : ℝ => (x + r • b k, s) by fun_prop)
    have h4 : ∀ᶠ r in 𝓝 (0 : ℝ), 1 / 2 < y (x + r • b k) s :=
      (hc.tendsto 0).eventually (lt_mem_nhds (by simpa using hy'))
    have h5 := second_nonpos_of_localMax h1 h3 (by
      filter_upwards [h4] with r hr
      simpa using hall (x + r • b k) s ⟨hsI, hr.le⟩)
    rw [h2] at h5
    exact h5
  have htime : τF ≤ 0 := by
    have hc : Continuous fun r : ℝ => y x (s + r) :=
      hyc.comp (show Continuous fun r : ℝ => (x, s + r) by fun_prop)
    have h4 : ∀ᶠ r in 𝓝 (0 : ℝ), 1 / 2 < y x (s + r) :=
      (hc.tendsto 0).eventually (lt_mem_nhds (by simpa using hy'))
    refine le_of_tendsto hJF.time.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h4,
      nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr hsT))] with r hr h5 h6
    have hr : 0 < r := hr
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le) (sub_nonpos.mpr
      (hall x (s + r) ⟨⟨by linarith [hsI.1], by linarith⟩, h5.le⟩))
  have hneg : generator β τF gF qF ≤ 0 := add_nonpos htime (sum_nonpos fun k _ => by
    rw [(hsp k).1, mul_zero, add_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hsp k).2 zero_le_two)
  rw [hgen, gen_mul] at hneg
  -- the weight is a strict supersolution
  have hsum : ∑ k, β k * (2 * ⟪x, b k⟫) ≤ M + ‖x‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_left x]
    refine le_trans ?_ (add_le_add_left hβ _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (β k - ⟪x, b k⟫)]
  have hW : generator β 0 (fun k => 2 * ⟪x, b k⟫) (fun _ : Fin n => (2 : ℝ)) ≤ n + M + ‖x‖ ^ 2 := by
    unfold generator
    simp only [sum_add_distrib]
    simp only [zero_add, div_self (two_ne_zero (α := ℝ)), sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    linarith
  have h0' : generator β (-a * (η * exp (-a * s))) (0 : Fin n → ℝ) 0 = -a * (η * exp (-a * s)) := by
    simp [generator]
  rw [h0'] at hneg
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at hneg
  have he : 0 < η * exp (-a * s) := by positivity
  have h7 := mul_le_mul_of_nonneg_left hW he.le
  have h8 : η * exp (-a * s) * (n + M + ‖x‖ ^ 2) < η * exp (-a * s) * (a * (1 + ‖x‖ ^ 2)) := by
    refine mul_lt_mul_of_pos_left ?_ he
    have : 0 ≤ ((n : ℝ) + M) * ‖x‖ ^ 2 := by positivity
    unfold a
    linarith
  linarith

/-! ### Jets of tilted expectations -/

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {R : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  [IsFiniteMeasure μ] [NeZero μ]

/-- The mean of the coordinate `⟪b k, ·⟫` under the tilt. -/
private noncomputable def mean (b : OrthonormalBasis (Fin n) ℝ E) (μ : Measure E) (c : E) (t : ℝ)
    (k : Fin n) : ℝ := ev μ (fun x => ⟪b k, x⟫) c t

/-- For a nonzero finite measure supported in a ball, the generator whose drift is the tilted mean
vanishes on tilted expectations of continuous functions. -/
private lemma jet_ev (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) (hf : Continuous f)
    (b : OrthonormalBasis (Fin n) ℝ E) (c : E) (t : ℝ) :
    ∃ τ q, Jet b (ev μ f) c t τ
      (fun k => ev μ (fun x => f x * ⟪b k, x⟫) c t - ev μ f c t * mean b μ c t k) q ∧
      generator (mean b μ c t) τ
        (fun k => ev μ (fun x => f x * ⟪b k, x⟫) c t - ev μ f c t * mean b μ c t k) q = 0 := by
  let q (k : Fin n) := (ev μ (fun x => f x * ⟪b k, x⟫ * ⟪b k, x⟫) c t -
      ev μ (fun x => f x * ⟪b k, x⟫) c t * mean b μ c t k) -
    ((ev μ (fun x => f x * ⟪b k, x⟫) c t - ev μ f c t * mean b μ c t k) * mean b μ c t k +
      ev μ f c t * (ev μ (fun x => ⟪b k, x⟫ * ⟪b k, x⟫) c t - mean b μ c t k * mean b μ c t k))
  refine ⟨_, q, ⟨ev_time ha hf c t, fun k => ?_⟩, ?_⟩
  · refine ⟨_, fun s => ev_line ha hf c (b k) t s, by simp [mean], ?_⟩
    have h1 := ev_line ha (f := fun x => f x * ⟪b k, x⟫) (by fun_prop) c (b k) t 0
    have h2 := ev_line ha hf c (b k) t 0
    have h3 := ev_line ha (f := fun x => ⟪b k, x⟫) (by fun_prop) c (b k) t 0
    refine (h1.sub (h2.mul h3)).congr_deriv ?_
    simp only [zero_smul, add_zero, q, mean]
  · have hp := cpt_tilted_prob ha (T := shellTilt c t) (by unfold shellTilt; fun_prop)
    have hi {u : E → ℝ} (hu : Continuous u) : Integrable u (μ.tilted (shellTilt c t)) :=
      cpt_int (tilted_mem ha _) hu
    have h1 : ev μ (fun x => f x * ‖x‖ ^ 2) c t =
        ∑ k, ev μ (fun x => f x * ⟪b k, x⟫ * ⟪b k, x⟫) c t := by
      unfold ev
      rw [← integral_finsetSum _ (fun k _ => hi (by fun_prop))]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [← b.sum_sq_norm_inner_right x, mul_sum]
      exact sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]; ring
    have h2 : ev μ (fun x => ‖x‖ ^ 2) c t =
        ∑ k, ev μ (fun x => ⟪b k, x⟫ * ⟪b k, x⟫) c t := by
      unfold ev
      rw [← integral_finsetSum _ (fun k _ => hi (by fun_prop))]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [← b.sum_sq_norm_inner_right x]
      exact sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]; ring
    unfold generator
    rw [h1, h2, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib, sum_div, ← sum_add_distrib]
    exact sum_eq_zero fun k _ => by simp only [q]; ring

end MathlibExt.Probability.ThinShell

end

/-! ### Power traces of a matrix-valued function -/

section

open Real Finset

namespace MathlibExt.Probability.ThinShell


private lemma pow_deriv {M : ℝ → Mat} {N : Mat} {s : ℝ}
    (h : ∀ i j, HasDerivAt (fun r => M r i j) (N i j) s) (k : ℕ) (i j : Fin n) :
    HasDerivAt (fun r => (M r ^ k) i j)
      ((∑ l ∈ range k, M s ^ l * N * M s ^ (k - 1 - l)) i j) s := by
  induction k generalizing i j with
  | zero => simpa using hasDerivAt_const s ((1 : Mat) i j)
  | succ k ih =>
    have h1 : (∑ l ∈ range (k + 1), M s ^ l * N * M s ^ (k + 1 - 1 - l)) =
        (∑ l ∈ range k, M s ^ l * N * M s ^ (k - 1 - l)) * M s + M s ^ k * N := by
      rw [sum_range_succ, Finset.sum_mul]
      congr 1
      · refine sum_congr rfl fun l hl => ?_
        have hl := mem_range.mp hl
        rw [Matrix.mul_assoc _ _ (M s), ← pow_succ]
        congr 2
        omega
      · simp
    rw [h1, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← sum_add_distrib]
    simp_rw [pow_succ, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun a _ => (ih i a).mul (h a j)

private lemma trace_cycle (X H : Mat) (l m : ℕ) :
    Matrix.trace (X ^ l * H * X ^ m) = Matrix.trace (X ^ (l + m) * H) := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add, add_comm]

private lemma trace_deriv {M : ℝ → Mat} {N : Mat} {s : ℝ}
    (h : ∀ i j, HasDerivAt (fun r => M r i j) (N i j) s) (k : ℕ) :
    HasDerivAt (fun r => Matrix.trace (M r ^ (k + 1)))
      ((k + 1 : ℕ) * Matrix.trace (M s ^ k * N)) s := by
  have h1 : HasDerivAt (fun r => ∑ i, (M r ^ (k + 1)) i i) _ s :=
    HasDerivAt.fun_sum fun i _ => pow_deriv h (k + 1) i i
  refine h1.congr_deriv ?_
  change Matrix.trace (∑ l ∈ range (k + 1), M s ^ l * N * M s ^ (k + 1 - 1 - l)) = _
  rw [Matrix.trace_sum, sum_congr rfl fun l hl => (trace_cycle (M s) N l _).trans
    (by rw [show l + (k + 1 - 1 - l) = k by have := mem_range.mp hl; omega]), sum_const,
    card_range, nsmul_eq_mul]

private lemma trace_deriv₂ {M M' : ℝ → Mat} {M'' : Mat}
    (h : ∀ s i j, HasDerivAt (fun r => M r i j) (M' s i j) s)
    (h' : ∀ i j, HasDerivAt (fun r => M' r i j) (M'' i j) 0) (k : ℕ) :
    HasDerivAt (fun r => Matrix.trace (M r ^ k * M' r))
      (∑ l ∈ range k, Matrix.trace (M 0 ^ l * M' 0 * M 0 ^ (k - 1 - l) * M' 0) +
        Matrix.trace (M 0 ^ k * M'')) 0 := by
  have h1 : HasDerivAt (fun r => ∑ i, ∑ a, (M r ^ k) i a * M' r a i) _ 0 :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun a _ =>
      (pow_deriv (h 0) k i a).mul (h' a i)
  have h2 : (fun r => Matrix.trace (M r ^ k * M' r)) =
      fun r => ∑ i, ∑ a, (M r ^ k) i a * M' r a i := by
    funext r
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [h2]
  refine h1.congr_deriv ?_
  rw [← Matrix.trace_sum, ← Finset.sum_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sum_add_distrib]

private lemma trace_diag (l : Fin n → ℝ) (X : Mat) (k : ℕ) :
    Matrix.trace (Matrix.diagonal l ^ k * X) = ∑ i, l i ^ k * X i i := by
  rw [Matrix.diagonal_pow]
  simp [Matrix.trace, Matrix.diagonal_mul]

private lemma trace_quad_le {l : Fin n → ℝ} (hl : ∀ i, 0 ≤ l i) {H : Mat}
    (hH : ∀ i j, H i j = H j i) (a c : ℕ) :
    Matrix.trace (Matrix.diagonal l ^ a * H * Matrix.diagonal l ^ c * H) ≤
      2 * ∑ i, ∑ j, l i ^ (a + c) * H i j ^ 2 := by
  have h1 : Matrix.trace (Matrix.diagonal l ^ a * H * Matrix.diagonal l ^ c * H) =
      ∑ i, ∑ j, l i ^ a * l j ^ c * H i j ^ 2 := by
    rw [Matrix.diagonal_pow, Matrix.diagonal_pow]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := _ * _ * _), Matrix.mul_diagonal,
      Matrix.diagonal_mul, Pi.pow_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hH j i]; ring
  have h2 : ∑ i, ∑ j, l j ^ (a + c) * H i j ^ 2 = ∑ i, ∑ j, l i ^ (a + c) * H i j ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hH j i]
  have h3 : 2 * ∑ i, ∑ j, l i ^ (a + c) * H i j ^ 2 =
      ∑ i, ∑ j, (l i ^ (a + c) + l j ^ (a + c)) * H i j ^ 2 := by
    simp only [add_mul, sum_add_distrib, h2]
    ring
  rw [h1, h3]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rcases le_total (l i) (l j) with h | h
  · calc l i ^ a * l j ^ c ≤ l j ^ a * l j ^ c :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hl i) h a) (pow_nonneg (hl j) c)
      _ ≤ _ := by rw [← pow_add]; exact le_add_of_nonneg_left (pow_nonneg (hl i) _)
  · calc l i ^ a * l j ^ c ≤ l i ^ a * l i ^ c :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl j) h c) (pow_nonneg (hl i) a)
      _ ≤ _ := by rw [← pow_add]; exact le_add_of_nonneg_right (pow_nonneg (hl j) _)

variable {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
  {c : EuclideanSpace ℝ (Fin n)} {t : ℝ}

/-- The derivatives of the trace of a power of a matrix-valued function that is diagonal with
nonnegative entries at the base point and has symmetric first derivatives there. For the second
derivatives only an upper bound is stated. -/
private lemma jet_trace {A : Fin n → Fin n → E → ℝ → ℝ} {l : Fin n → ℝ} {τ : Fin n → Fin n → ℝ}
    {g q : Fin n → Fin n → Fin n → ℝ} (hJ : ∀ i j, Jet b (A i j) c t (τ i j) (g i j) (q i j))
    (hd : ∀ i j, A i j c t = if i = j then l i else 0) (hl : ∀ i, 0 ≤ l i)
    (hs : ∀ i j k, g i j k = g j i k) (m : ℕ) :
    ∃ Q, Jet b (fun x s => Matrix.trace ((Matrix.of fun i j => A i j x s) ^ (m + 2))) c t
        ((m + 2 : ℕ) * ∑ i, l i ^ (m + 1) * τ i i)
        (fun k => (m + 2 : ℕ) * ∑ i, l i ^ (m + 1) * g i i k) Q ∧
      ∀ k, Q k ≤ (m + 2 : ℕ) * ∑ i, l i ^ (m + 1) * q i i k +
        2 * ((m + 2 : ℕ) * (m + 1 : ℕ)) * ∑ i, ∑ j, l i ^ m * g i j k ^ 2 := by
  have hdiag : (Matrix.of fun i j => A i j c t) = Matrix.diagonal l := by
    ext i j
    rw [Matrix.of_apply, hd, Matrix.diagonal_apply]
  have htime : HasDerivAt (fun s => Matrix.trace ((Matrix.of fun i j => A i j c s) ^ (m + 2)))
      ((m + 2 : ℕ) * ∑ i, l i ^ (m + 1) * τ i i) t := by
    have h1 := trace_deriv (M := fun s => Matrix.of fun i j => A i j c s) (N := Matrix.of τ)
      (fun i j => (hJ i j).time) (m + 1)
    rwa [hdiag, trace_diag] at h1
  have hline (k : Fin n) := fun i j => (hJ i j).space k
  choose u' hu1 hu2 hu3 using hline
  let M (k : Fin n) (s : ℝ) : Mat := Matrix.of fun i j => A i j (c + s • b k) t
  let M' (k : Fin n) (s : ℝ) : Mat := Matrix.of fun i j => u' k i j s
  have hM0 (k) : M k 0 = Matrix.diagonal l := by
    rw [← hdiag]
    simp only [M, zero_smul, add_zero]
  have hM'0 (k) : M' k 0 = Matrix.of fun i j => g i j k := by
    ext i j
    exact hu2 k i j
  have hd1 (k : Fin n) := fun s => trace_deriv (M := M k) (N := M' k s) (s := s)
    (fun i j => hu1 k i j s) (m + 1)
  have hd2 (k : Fin n) := (trace_deriv₂ (M := M k) (M' := M' k)
    (M'' := Matrix.of fun i j => q i j k) (fun s i j => hu1 k i j s) (fun i j => hu3 k i j)
    (m + 1)).const_mul ((m + 1 + 1 : ℕ) : ℝ)
  refine ⟨_, ⟨htime, fun k => ⟨_, hd1 k, ?_, hd2 k⟩⟩, fun k => ?_⟩
  · rw [hM0, hM'0, trace_diag]
    rfl
  · rw [hM0, hM'0, trace_diag, mul_add, add_comm]
    refine add_le_add_right ?_ _
    have hsym : ∀ i j, (Matrix.of fun i j => g i j k) i j = (Matrix.of fun i j => g i j k) j i :=
      fun i j => hs i j k
    have h1 : ∑ a ∈ range (m + 1), Matrix.trace (Matrix.diagonal l ^ a *
        (Matrix.of fun i j => g i j k) * Matrix.diagonal l ^ (m + 1 - 1 - a) *
        (Matrix.of fun i j => g i j k)) ≤
        ∑ a ∈ range (m + 1), 2 * ∑ i, ∑ j, l i ^ m * g i j k ^ 2 := by
      refine sum_le_sum fun a ha => ?_
      have h2 := trace_quad_le hl hsym a (m + 1 - 1 - a)
      rw [show a + (m + 1 - 1 - a) = m by have := mem_range.mp ha; omega] at h2
      exact h2
    rw [sum_const, card_range, nsmul_eq_mul] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (m + 1 + 1))
    refine h3.trans (le_of_eq ?_)
    push_cast
    ring

end MathlibExt.Probability.ThinShell

end

/-! ### The covariance in an eigenbasis -/

section

open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped Topology ProbabilityTheory RealInnerProductSpace
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {σ : Measure (EuclideanSpace ℝ (Fin n))} {R t L : ℝ}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}

/-- The covariance matrix of `σ` in an orthonormal basis. -/
private noncomputable def covMat (b : OrthonormalBasis (Fin n) ℝ E) (σ : Measure E) : Mat :=
  Matrix.of fun i j => cov[fun x => ⟪b i, x⟫, fun x => ⟪b j, x⟫; σ]

private lemma cpt_memLp [IsFiniteMeasure σ] (ha : ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R)
    (hf : Continuous f) : MemLp f 2 σ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact cpt_int ha (by fun_prop)

private lemma cov_expand [IsFiniteMeasure σ] (ha : ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R)
    (b : OrthonormalBasis (Fin n) ℝ E) (v w : E) :
    cov[fun x => ⟪v, x⟫, fun x => ⟪w, x⟫; σ] =
      ∑ i, ∑ j, ⟪v, b i⟫ * ⟪w, b j⟫ * covMat b σ i j := by
  have h1 (v : E) : (fun x : E => ⟪v, x⟫) = fun x => ∑ i, ⟪v, b i⟫ * ⟪b i, x⟫ :=
    funext fun x => (b.sum_inner_mul_inner v x).symm
  have hm (v : E) : MemLp (fun x => ⟪v, x⟫) 2 σ := cpt_memLp ha (by fun_prop)
  rw [h1 v, h1 w, covariance_fun_sum_fun_sum (fun i => (hm (b i)).const_mul _)
    (fun i => (hm (b i)).const_mul _)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, covMat, Matrix.of_apply]
  ring

/-- The trace of a power of the covariance matrix does not depend on the orthonormal basis. -/
private lemma trace_basis [IsFiniteMeasure σ] (ha : ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R)
    (b e : OrthonormalBasis (Fin n) ℝ E) (p : ℕ) :
    Matrix.trace (covMat b σ ^ p) = Matrix.trace (covMat e σ ^ p) := by
  let U : Mat := Matrix.of fun i j => ⟪e i, b j⟫
  have h1 : covMat b σ = U.transpose * covMat e σ * U := by
    ext i j
    change cov[fun x => ⟪b i, x⟫, fun x => ⟪b j, x⟫; σ] = _
    rw [cov_expand ha e, sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul, U, Matrix.of_apply]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [real_inner_comm (b i), real_inner_comm (b j)]
    ring
  have h2 : U * U.transpose = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    simp_rw [real_inner_comm (b _) (e j)]
    rw [b.sum_inner_mul_inner, orthonormal_iff_ite.mp e.orthonormal]
  have h3 (p : ℕ) : (U.transpose * covMat e σ * U) ^ p * U.transpose =
      U.transpose * covMat e σ ^ p := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ, Matrix.mul_assoc _ _ U.transpose, Matrix.mul_assoc _ U, h2, Matrix.mul_one,
        ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have h4 : (U.transpose * covMat e σ * U) ^ p = U.transpose * covMat e σ ^ p * U := by
    have h5 : U.transpose * U = 1 := mul_eq_one_comm.mp h2
    rw [← h3, Matrix.mul_assoc (_ ^ p), h5, Matrix.mul_one]
  rw [h1, h4, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- Some orthonormal basis diagonalises the covariance matrix, with nonnegative entries. -/
private lemma exists_diag [IsFiniteMeasure σ] (ha : ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ E) (l : Fin n → ℝ), (∀ i, 0 ≤ l i) ∧
      ∀ i j, covMat b σ i j = if i = j then l i else 0 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hH : (covMat e σ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, covMat, Matrix.of_apply]
    exact covariance_comm _ _
  let b := hH.eigenvectorBasis
  have h1 : ∀ i j, covMat b σ i j = if i = j then hH.eigenvalues i else 0 := by
    intro i j
    have h2 : covMat b σ i j = ∑ k, ⟪b i, e k⟫ * ∑ l, covMat e σ k l * ⟪b j, e l⟫ := by
      change cov[fun x => ⟪b i, x⟫, fun x => ⟪b j, x⟫; σ] = _
      rw [cov_expand ha e]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    have h3 (k : Fin n) : ∑ l, covMat e σ k l * ⟪b j, e l⟫ = hH.eigenvalues j * ⟪b j, e k⟫ := by
      have h4 := congrFun (hH.mulVec_eigenvectorBasis j) k
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h4
      simpa [e, EuclideanSpace.inner_single_right, b] using h4
    simp_rw [h2, h3]
    have h5 : ∑ k, ⟪b i, e k⟫ * (hH.eigenvalues j * ⟪b j, e k⟫) =
        hH.eigenvalues j * ⟪b i, b j⟫ := by
      rw [← e.sum_inner_mul_inner, mul_sum]
      exact sum_congr rfl fun k _ => by rw [real_inner_comm (b j)]; ring
    rw [h5, orthonormal_iff_ite.mp b.orthonormal]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  refine ⟨b, hH.eigenvalues, fun i => ?_, h1⟩
  have h2 := h1 i i
  rw [ite_eq_left rfl] at h2
  rw [← h2, covMat, Matrix.of_apply, covariance_self (by fun_prop)]
  exact variance_nonneg _ _

/-- The variance of a linear function in a basis that diagonalises the covariance matrix. -/
private lemma var_diag [IsFiniteMeasure σ] (ha : ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R) {l : Fin n → ℝ}
    (hd : ∀ i j, covMat b σ i j = if i = j then l i else 0) (v : E) :
    Var[fun x => ⟪v, x⟫; σ] = ∑ i, l i * ⟪v, b i⟫ ^ 2 := by
  rw [← covariance_self (by fun_prop), cov_expand ha b]
  refine sum_congr rfl fun i _ => ?_
  simp only [hd, mul_ite, mul_zero, sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private lemma var_diag_le [IsFiniteMeasure σ] (ha : ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R)
    {l : Fin n → ℝ}
    (hd : ∀ i j, covMat b σ i j = if i = j then l i else 0) (hL : ∀ i, l i ≤ L) (v : E) :
    Var[fun x => ⟪v, x⟫; σ] ≤ L * ‖v‖ ^ 2 := by
  rw [var_diag ha hd, ← b.sum_sq_norm_inner_left v, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hL i) (sq_nonneg _)

/-- The improved Lichnerowicz inequality for every `C¹` function, by cutting off outside the
support. -/
private lemma improved_C1 (hσ : Strong σ R t) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hlin : ∀ v : E, Var[fun x => ⟪v, x⟫; σ] ≤ L * ‖v‖ ^ 2) (hf : ContDiff ℝ 1 f) :
    Var[f; σ] ≤ √(L / t) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂σ := by
  let χ : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let u (x : E) := χ x * f x
  have hu : ContDiff ℝ 1 u := χ.contDiff.mul hf
  have hs : HasCompactSupport u := χ.hasCompactSupport.mul_right
  have hun : Nice u := by
    refine ⟨hu, hu.continuous.bounded_above_of_compact_support hs, ?_⟩
    exact (hu.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hs.fderiv ℝ)
  have he : ∀ x ∈ Metric.closedBall (0 : E) R, u =ᶠ[𝓝 x] f := by
    intro x hx
    have h1 : Metric.ball (0 : E) (R + 1) ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by linarith) hx)
    filter_upwards [h1] with y hy
    change χ y * f y = f y
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  have h1 := improved hσ hR hL hlin hun
  have h2 : Var[u; σ] = Var[f; σ] := variance_congr (by
    filter_upwards [hσ.mem] with x hx using (he x hx).self_of_nhds)
  have h3 : ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂σ = ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂σ := integral_congr_ae (by
    filter_upwards [hσ.mem] with x hx
    rw [(he x hx).fderiv_eq])
  rwa [h2, h3] at h1

/-- The squared covariances of a continuous function with the coordinates sum to at most `L` times
its variance, when every linear function `⟪v, ·⟫` has variance at most `L ‖v‖²`. -/
private lemma cov_coord_le [IsFiniteMeasure σ] (ha : ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R)
    (hL : 0 ≤ L)
    (hlin : ∀ v : E, Var[fun x => ⟪v, x⟫; σ] ≤ L * ‖v‖ ^ 2) (b : OrthonormalBasis (Fin n) ℝ E)
    (hf : Continuous f) : ∑ k, cov[f, fun x => ⟪b k, x⟫; σ] ^ 2 ≤ L * Var[f; σ] := by
  let v : E := ∑ k, cov[f, fun x => ⟪b k, x⟫; σ] • b k
  have hm (w : E) : MemLp (fun x => ⟪w, x⟫) 2 σ := cpt_memLp ha (by fun_prop)
  have h1 : ‖v‖ ^ 2 = ∑ k, cov[f, fun x => ⟪b k, x⟫; σ] ^ 2 := by
    rw [← b.sum_sq_norm_inner_left v]
    refine sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs, b.orthonormal.inner_left_fintype]
    simp
  have h2 : cov[f, fun x => ⟪v, x⟫; σ] = ‖v‖ ^ 2 := by
    have h3 : (fun x : E => ⟪v, x⟫) = fun x => ∑ k, cov[f, fun x => ⟪b k, x⟫; σ] * ⟪b k, x⟫ := by
      funext x
      simp only [v, sum_inner, real_inner_smul_left]
    rw [h3, covariance_fun_sum_right (fun k => (hm (b k)).const_mul _) (cpt_memLp ha hf), h1]
    exact sum_congr rfl fun k _ => by rw [covariance_const_mul_right, sq]
  have h4 := cov_sq_le (cpt_memLp ha hf) (hm v)
  rw [h2] at h4
  have h5 := mul_le_mul_of_nonneg_left (hlin v) (variance_nonneg f σ)
  rw [← h1]
  rcases (sq_nonneg ‖v‖).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hL (variance_nonneg _ _)
  · refine le_of_mul_le_mul_right ?_ h0
    linarith

end MathlibExt.Probability.ThinShell

end

/-! ### Third moments and the evolution of the covariance -/

section

open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped Topology ProbabilityTheory RealInnerProductSpace
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {σ : Measure (EuclideanSpace ℝ (Fin n))} {R t L : ℝ}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}

/-- The coordinate `⟪b i, ·⟫` minus its mean under `σ`. -/
private noncomputable def centered (b : OrthonormalBasis (Fin n) ℝ E) (σ : Measure E) (i : Fin n)
    (x : E) : ℝ :=
  ⟪b i, x⟫ - ∫ y, ⟪b i, y⟫ ∂σ

@[fun_prop] private lemma centered_cont (b : OrthonormalBasis (Fin n) ℝ E) (σ : Measure E)
    (i : Fin n) :
    Continuous (centered b σ i) := by unfold centered; fun_prop

/-- The third central moments of `σ` in an orthonormal basis. -/
private noncomputable def third (b : OrthonormalBasis (Fin n) ℝ E) (σ : Measure E) (i j k : Fin n) :
    ℝ :=
  ∫ x, centered b σ i x * centered b σ j x * centered b σ k x ∂σ

private lemma third_swap (i j k : Fin n) : third b σ i j k = third b σ j i k := by
  unfold third
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

private lemma third_swap' (i j k : Fin n) : third b σ i j k = third b σ i k j := by
  unfold third
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

section
variable [IsProbabilityMeasure σ] (ha : ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R)
include ha

private lemma centered_mean (i : Fin n) : ∫ x, centered b σ i x ∂σ = 0 := by
  unfold centered
  rw [integral_sub (cpt_int ha (by fun_prop)) (integrable_const _)]
  simp

private lemma cov_coord (hf : Continuous f) (k : Fin n) :
    cov[f, fun x => ⟪b k, x⟫; σ] = ∫ x, f x * centered b σ k x ∂σ := by
  have h1 : cov[f, centered b σ k; σ] = cov[f, fun x => ⟪b k, x⟫; σ] :=
    covariance_sub_const_right (cpt_int ha (by fun_prop)) _
  rw [← h1, covariance_eq_sub (cpt_memLp ha hf) (cpt_memLp ha (by fun_prop)), centered_mean ha,
    mul_zero, sub_zero]
  rfl

omit [IsProbabilityMeasure σ] ha in
private lemma covMat_eq (i j : Fin n) : covMat b σ i j = ∫ x,
    centered b σ i x * centered b σ j x ∂σ := rfl

/-- In a basis that diagonalises the covariance, the squared third central moments with first index
`a` sum to at most `4 √(L / t) L l a`, where `L` bounds the eigenvalues `l`. -/
private lemma third_row_le (hσ : Strong σ R t) (hR : 0 ≤ R) {l : Fin n → ℝ}
    (hd : ∀ i j, covMat b σ i j = if i = j then l i else 0) (hl : ∀ i, 0 ≤ l i)
    (hL : ∀ i, l i ≤ L) (hL0 : 0 ≤ L) (a : Fin n) :
    ∑ j, ∑ k, third b σ a j k ^ 2 ≤ 4 * √(L / t) * L * l a := by
  let S := ∑ j, ∑ k, third b σ a j k ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  let F (x : E) := ∑ j, ∑ k, third b σ a j k * (centered b σ j x * centered b σ k x)
  have hcd (i : Fin n) (x : E) :
      HasFDerivAt (centered b σ i) (InnerProductSpace.toDual ℝ E (b i)) x := by
    have h1 : HasFDerivAt (fun x : E => ⟪b i, x⟫) (InnerProductSpace.toDual ℝ E (b i)) x :=
      (InnerProductSpace.toDual ℝ E (b i)).hasFDerivAt
    exact h1.sub_const _
  have hcs (i : Fin n) : ContDiff ℝ 1 (centered b σ i) := by
    have hi : ContDiff ℝ 1 fun x : E => ⟪b i, x⟫ := contDiff_const.inner ℝ contDiff_id
    exact hi.sub contDiff_const
  have hFs : ContDiff ℝ 1 F := ContDiff.sum fun j _ => ContDiff.sum fun k _ =>
    contDiff_const.mul ((hcs j).mul (hcs k))
  have hFc := hFs.continuous
  -- the derivative in a basis direction
  have hFd (x : E) (k : Fin n) : fderiv ℝ F x (b k) =
      2 * ∑ j, third b σ a j k * centered b σ j x := by
    have h1 : HasFDerivAt F (∑ j, ∑ k, third b σ a j k •
        (centered b σ j x • InnerProductSpace.toDual ℝ E (b k) +
          centered b σ k x • InnerProductSpace.toDual ℝ E (b j))) x :=
      HasFDerivAt.fun_sum fun j _ => HasFDerivAt.fun_sum fun k _ =>
        ((hcd j x).mul (hcd k x)).const_mul _
    rw [h1.fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply, _root_.add_apply,
      InnerProductSpace.toDual_apply_apply, orthonormal_iff_ite.mp b.orthonormal, smul_eq_mul,
      mul_ite, mul_one, mul_zero, mul_add, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true]
    have h2 : ∑ i, ∑ j, (if i = k then third b σ a i j * centered b σ j x else 0) =
        ∑ j, third b σ a j k * centered b σ j x := by
      rw [sum_comm]
      simp only [sum_ite_eq', Finset.mem_univ, ite_true]
      exact sum_congr rfl fun j _ => by rw [third_swap']
    rw [h2, two_mul]
  have hen : ∫ x, ‖fderiv ℝ F x‖ ^ 2 ∂σ ≤ 4 * L * S := by
    have h1 : ∀ x, ‖fderiv ℝ F x‖ ^ 2 = ∑ k, 4 * (∑ j, third b σ a j k * centered b σ j x) ^ 2 := by
      intro x
      rw [← sum_basis_sq b]
      exact sum_congr rfl fun k _ => by rw [hFd]; ring
    simp_rw [h1]
    rw [integral_finsetSum _ (fun k _ => cpt_int ha (by fun_prop))]
    have h2 : 4 * L * S = ∑ k, 4 * (L * ∑ j, third b σ a j k ^ 2) := by
      simp only [S, ← mul_sum]
      rw [sum_comm]
      ring
    rw [h2]
    refine sum_le_sum fun k _ => ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    let w : E := ∑ j, third b σ a j k • b j
    have h3 : ‖w‖ ^ 2 = ∑ j, third b σ a j k ^ 2 := by
      rw [← b.sum_sq_norm_inner_left w]
      refine sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs, b.orthonormal.inner_left_fintype]
      simp
    have h4 := var_diag_le ha hd hL w
    rw [h3] at h4
    refine le_trans (le_of_eq ?_) h4
    rw [variance_eq_integral (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    congr 1
    have h5 : ∫ y, ⟪w, y⟫ ∂σ = ∑ j, third b σ a j k * ∫ y, ⟪b j, y⟫ ∂σ := by
      simp only [w, sum_inner, real_inner_smul_left]
      rw [integral_finsetSum _ (fun j _ => cpt_int ha (by fun_prop))]
      exact sum_congr rfl fun j _ => integral_const_mul _ _
    rw [h5]
    simp only [w, sum_inner, real_inner_smul_left, centered, mul_sub, sum_sub_distrib]
  have hcov : cov[F, fun x => ⟪b a, x⟫; σ] = S := by
    rw [cov_coord ha hFc]
    simp only [F, sum_mul]
    rw [integral_finsetSum _ (fun j _ => cpt_int ha (by fun_prop))]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun k _ => cpt_int ha (by fun_prop))]
    refine sum_congr rfl fun k _ => ?_
    rw [sq]
    nth_rewrite 3 [third]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h6 := cov_sq_le (cpt_memLp ha hFc) (cpt_memLp ha (f := fun x => ⟪b a, x⟫) (by fun_prop))
  have h7 : Var[fun x => ⟪b a, x⟫; σ] = l a := by
    have := hd a a
    rw [ite_eq_left rfl, covMat, Matrix.of_apply, covariance_self (by fun_prop)] at this
    exact this
  have h8 := improved_C1 hσ hR hL0 (fun v => var_diag_le ha hd hL v) hFs
  rw [hcov, h7] at h6
  have h9 : Var[F; σ] ≤ √(L / t) * (4 * L * S) :=
    h8.trans (mul_le_mul_of_nonneg_left hen (sqrt_nonneg _))
  have h10 := mul_le_mul_of_nonneg_right h9 (hl a)
  change S ≤ _
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (by positivity) (hl a)
  · refine le_of_mul_le_mul_right ?_ h0
    linarith

/-- In a basis that diagonalises the covariance, a bound for the third central moments contracted
with a power of the covariance, from the comparison of moments of quadratic forms. -/
private lemma third_trace_le (hm : MidpointBound σ t) (ht : 0 ≤ t) {l : Fin n → ℝ}
    (hd : ∀ i j, covMat b σ i j = if i = j then l i else 0) (hl : ∀ i, 0 ≤ l i)
    (hL : ∀ i, l i ≤ L) (hL0 : 0 ≤ L) (m : ℕ) :
    ∑ k, (∑ i, l i ^ m * third b σ i i k) ^ 2 ≤ 576 * L * (∑ i, l i ^ (m + 1)) ^ 2 := by
  let ψ (x : E) := ∑ i, l i ^ m * centered b σ i x ^ 2
  have hψc : Continuous ψ := by unfold ψ; fun_prop
  have hψ0 (x : E) : 0 ≤ ψ x := sum_nonneg fun i _ => mul_nonneg (pow_nonneg (hl i) m) (sq_nonneg _)
  have h1 (k : Fin n) : cov[ψ, fun x => ⟪b k, x⟫; σ] = ∑ i, l i ^ m * third b σ i i k := by
    rw [cov_coord ha hψc]
    simp only [ψ, sum_mul]
    rw [integral_finsetSum _ (fun j _ => cpt_int ha (by fun_prop))]
    refine sum_congr rfl fun i _ => ?_
    rw [third, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h2 := cov_coord_le ha hL0 (fun v => var_diag_le ha hd hL v) b hψc
  simp_rw [h1] at h2
  have h3 : ∫ x, ψ x ∂σ = ∑ i, l i ^ (m + 1) := by
    simp only [ψ]
    rw [integral_finsetSum _ (fun j _ => cpt_int ha (by fun_prop))]
    refine sum_congr rfl fun i _ => ?_
    have h4 := hd i i
    rw [ite_eq_left rfl, covMat_eq] at h4
    rw [integral_const_mul, pow_succ, ← h4]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h5 : Var[ψ; σ] ≤ ∫ x, ψ x ^ 2 ∂σ := variance_le_expectation_sq hψc.aestronglyMeasurable
  have h6 := hm.integral_sq_le ht hψc hψ0 (cpt_int ha hψc) (cpt_int ha (by fun_prop)) fun x y => by
    simp only [ψ]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h7 : centered b σ i x = 2 * centered b σ i ((1 / 2 : ℝ) • (x + y)) - centered b σ i y := by
      simp only [centered, inner_smul_right, inner_add_right]
      ring
    have h8 : centered b σ i x ^ 2 ≤
        8 * centered b σ i ((1 / 2 : ℝ) • (x + y)) ^ 2 + 2 * centered b σ i y ^ 2 := by
      rw [h7]
      nlinarith [sq_nonneg (2 * centered b σ i ((1 / 2 : ℝ) • (x + y)) + centered b σ i y)]
    have h9 := mul_le_mul_of_nonneg_left h8 (pow_nonneg (hl i) m)
    linarith
  rw [h3] at h6
  have h10 := mul_le_mul_of_nonneg_left (h5.trans h6) hL0
  linarith

/-- The variance of a `C¹` function whose derivative is bounded by `Λ` is at most `Λ² n L`, where
`L` bounds the eigenvalues of the covariance. -/
private lemma lip_variance_trace {l : Fin n → ℝ}
    (hd : ∀ i j, covMat b σ i j = if i = j then l i else 0) (hL : ∀ i, l i ≤ L)
    (hf : ContDiff ℝ 1 f) {Λ : ℝ} (hΛ : ∀ x, ‖fderiv ℝ f x‖ ≤ Λ) :
    Var[f; σ] ≤ Λ ^ 2 * (n * L) := by
  let a : E := ∑ i, (∫ y, ⟪b i, y⟫ ∂σ) • b i
  have hc := hf.continuous
  have h1 : Var[f; σ] = Var[fun x : E => f x - f a; σ] :=
    (variance_sub_const (by fun_prop) _).symm
  have h2 : Var[fun x : E => f x - f a; σ] ≤ ∫ x, (f x - f a) ^ 2 ∂σ :=
    variance_le_expectation_sq (by fun_prop)
  have h3 (x : E) : (f x - f a) ^ 2 ≤ Λ ^ 2 * ∑ i, centered b σ i x ^ 2 := by
    have h4 : ∑ i, centered b σ i x ^ 2 = ‖x - a‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right (x - a)]
      refine sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs, inner_sub_right, b.orthonormal.inner_right_fintype]
      rfl
    have h5 : ‖f x - f a‖ ≤ Λ * ‖x - a‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hf.differentiable_one z) (fun z _ => hΛ z) (Set.mem_univ a) (Set.mem_univ x)
    rw [h4, ← mul_pow, ← sq_abs (f x - f a), ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) h5 2
  have h5 : ∫ x, (f x - f a) ^ 2 ∂σ ≤ Λ ^ 2 * ∑ i, l i := by
    refine (integral_mono (cpt_int ha (by fun_prop)) (cpt_int ha (by fun_prop)) h3).trans ?_
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => cpt_int ha (by fun_prop))]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => le_of_eq ?_) (sq_nonneg _)
    have h4 := hd i i
    rw [ite_eq_left rfl, covMat_eq] at h4
    rw [← h4]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  calc _ ≤ Λ ^ 2 * ∑ i, l i := h1 ▸ h2.trans h5
    _ ≤ Λ ^ 2 * ∑ _i : Fin n, L :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hL i) (sq_nonneg _)
    _ = _ := by simp

end

/-! ### Jets of covariance entries -/

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [NeZero μ]

/-- The entries of the covariance matrix of the tilted laws. -/
private noncomputable def covEntry (b : OrthonormalBasis (Fin n) ℝ E) (μ : Measure E) (i j : Fin n)
    (c : E)
    (t : ℝ) : ℝ :=
  ev μ (fun x => ⟪b i, x⟫ * ⟪b j, x⟫) c t - ev μ (fun x => ⟪b i, x⟫) c t *
    ev μ (fun x => ⟪b j, x⟫) c t

private lemma covEntry_eq (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) (i j : Fin n) (c : E) (t : ℝ) :
    covEntry b μ i j c t = covMat b (μ.tilted (shellTilt c t)) i j := by
  have := cpt_tilted_prob ha (T := shellTilt c t) (by unfold shellTilt; fun_prop)
  have ha' := tilted_mem ha (shellTilt c t)
  exact (covariance_eq_sub (cpt_memLp ha' (by fun_prop)) (cpt_memLp ha' (by fun_prop))).symm

/-- The first derivatives of the covariance entries are third central moments, and the generator
maps the covariance matrix to minus its square. -/
private lemma jet_covEntry (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    (b : OrthonormalBasis (Fin n) ℝ E)
    (c : E) (t : ℝ) (i j : Fin n) :
    ∃ τ q, Jet b (covEntry b μ i j) c t τ (third b (μ.tilted (shellTilt c t)) i j) q ∧
      generator (mean b μ c t) τ (third b (μ.tilted (shellTilt c t)) i j) q =
        -∑ k, covMat b (μ.tilted (shellTilt c t)) i k * covMat b (μ.tilted (shellTilt c t)) j k :=
            by
  have hp := cpt_tilted_prob ha (T := shellTilt c t) (by unfold shellTilt; fun_prop)
  have ha' := tilted_mem ha (shellTilt c t)
  obtain ⟨τ₁, q₁, J₁, g₁⟩ := jet_ev ha (f := fun x => ⟪b i, x⟫ * ⟪b j, x⟫) (by fun_prop) b c t
  obtain ⟨τ₂, q₂, J₂, g₂⟩ := jet_ev ha (f := fun x => ⟪b i, x⟫) (by fun_prop) b c t
  obtain ⟨τ₃, q₃, J₃, g₃⟩ := jet_ev ha (f := fun x => ⟪b j, x⟫) (by fun_prop) b c t
  have J := J₁.sub (J₂.mul J₃)
  have hg := gen_sub (mean b μ c t) (τ := τ₁) (q := q₁)
    (g := fun k => ev μ (fun x => ⟪b i, x⟫ * ⟪b j, x⟫ * ⟪b k, x⟫) c t -
      ev μ (fun x => ⟪b i, x⟫ * ⟪b j, x⟫) c t * mean b μ c t k)
    (τ' := τ₂ * ev μ (fun x => ⟪b j, x⟫) c t + ev μ (fun x => ⟪b i, x⟫) c t * τ₃)
    (g' := fun k => (ev μ (fun x => ⟪b i, x⟫ * ⟪b k, x⟫) c t - ev μ (fun x => ⟪b i, x⟫) c t *
        mean b μ c t k) * ev μ (fun x => ⟪b j, x⟫) c t + ev μ (fun x => ⟪b i, x⟫) c t *
      (ev μ (fun x => ⟪b j, x⟫ * ⟪b k, x⟫) c t - ev μ (fun x => ⟪b j, x⟫) c t * mean b μ c t k))
    (q' := fun k => q₂ k * ev μ (fun x => ⟪b j, x⟫) c t +
      2 * ((ev μ (fun x => ⟪b i, x⟫ * ⟪b k, x⟫) c t - ev μ (fun x => ⟪b i, x⟫) c t *
        mean b μ c t k) * (ev μ (fun x => ⟪b j, x⟫ * ⟪b k, x⟫) c t -
      ev μ (fun x => ⟪b j, x⟫) c t * mean b μ c t k)) + ev μ (fun x => ⟪b i, x⟫) c t * q₃ k)
  rw [gen_mul, g₁, g₂, g₃] at hg
  have hthird (k : Fin n) : ev μ (fun x => ⟪b i, x⟫ * ⟪b j, x⟫ * ⟪b k, x⟫) c t -
      ev μ (fun x => ⟪b i, x⟫ * ⟪b j, x⟫) c t * mean b μ c t k -
      ((ev μ (fun x => ⟪b i, x⟫ * ⟪b k, x⟫) c t - ev μ (fun x => ⟪b i, x⟫) c t *
        mean b μ c t k) * ev μ (fun x => ⟪b j, x⟫) c t + ev μ (fun x => ⟪b i, x⟫) c t *
      (ev μ (fun x => ⟪b j, x⟫ * ⟪b k, x⟫) c t - ev μ (fun x => ⟪b j, x⟫) c t * mean b μ c t k)) =
      third b (μ.tilted (shellTilt c t)) i j k := by
    let σ := μ.tilted (shellTilt c t)
    have hi {u : E → ℝ} (hu : Continuous u) : Integrable u σ := cpt_int ha' hu
    set mi := ev μ (fun x => ⟪b i, x⟫) c t with hmi
    set mj := ev μ (fun x => ⟪b j, x⟫) c t with hmj
    set mk := mean b μ c t k with hmk
    have h1 : third b σ i j k = ∫ x, (⟪b i, x⟫ * ⟪b j, x⟫ * ⟪b k, x⟫ - mk * (⟪b i, x⟫ * ⟪b j, x⟫) -
        mj * (⟪b i, x⟫ * ⟪b k, x⟫) - mi * (⟪b j, x⟫ * ⟪b k, x⟫) + mj * mk * ⟪b i, x⟫ +
        mi * mk * ⟪b j, x⟫ + mi * mj * ⟪b k, x⟫ - mi * mj * mk) ∂σ :=
      integral_congr_ae (ae_of_all _ fun x => by
        change (⟪b i, x⟫ - mi) * (⟪b j, x⟫ - mj) * (⟪b k, x⟫ - mk) = _
        ring)
    rw [h1, integral_sub (hi (by fun_prop)) (integrable_const _),
      integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
      integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
      integral_sub (hi (by fun_prop)) (hi (by fun_prop))]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
    change _ = ev μ (fun x => ⟪b i, x⟫ * ⟪b j, x⟫ * ⟪b k, x⟫) c t -
      mk * ev μ (fun x => ⟪b i, x⟫ * ⟪b j, x⟫) c t - mj * ev μ (fun x => ⟪b i, x⟫ * ⟪b k, x⟫) c t -
      mi * ev μ (fun x => ⟪b j, x⟫ * ⟪b k, x⟫) c t + mj * mk * mi + mi * mk * mj + mi * mj * mk -
      mi * mj * mk
    ring
  simp_rw [hthird] at J hg
  refine ⟨_, _, J, hg.trans ?_⟩
  have hc (i k : Fin n) : ev μ (fun x => ⟪b i, x⟫ * ⟪b k, x⟫) c t - ev μ (fun x => ⟪b i, x⟫) c t *
      mean b μ c t k = covMat b (μ.tilted (shellTilt c t)) i k := covEntry_eq ha i k c t
  simp_rw [hc]
  ring

/-- The variance of `f` under the tilted laws. -/
private noncomputable def flowVar (μ : Measure E) (f : E → ℝ) (c : E) (t : ℝ) : ℝ :=
  ev μ (fun x => f x ^ 2) c t - ev μ f c t * ev μ f c t

private lemma flowVar_eq (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) (hf : Continuous f) (c : E)
    (t : ℝ) :
    flowVar μ f c t = Var[f; μ.tilted (shellTilt c t)] := by
  have := cpt_tilted_prob ha (T := shellTilt c t) (by unfold shellTilt; fun_prop)
  have ha' := tilted_mem ha (shellTilt c t)
  rw [variance_eq_sub (cpt_memLp ha' hf), sq (∫ x, f x ∂_)]
  rfl

private lemma jet_flowVar (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) (hf : Continuous f)
    (b : OrthonormalBasis (Fin n) ℝ E) (c : E) (t : ℝ) (hL : 0 ≤ L)
    (hlin : ∀ v : E, Var[fun x => ⟪v, x⟫; μ.tilted (shellTilt c t)] ≤ L * ‖v‖ ^ 2) :
    ∃ τ g q, Jet b (flowVar μ f) c t τ g q ∧ -(L * flowVar μ f c t) ≤
        generator (mean b μ c t) τ g q := by
  have hp := cpt_tilted_prob ha (T := shellTilt c t) (by unfold shellTilt; fun_prop)
  have ha' := tilted_mem ha (shellTilt c t)
  obtain ⟨τ₁, q₁, J₁, g₁⟩ := jet_ev ha (f := fun x => f x ^ 2) (by fun_prop) b c t
  obtain ⟨τ₂, q₂, J₂, g₂⟩ := jet_ev ha hf b c t
  refine ⟨_, _, _, J₁.sub (J₂.mul J₂), ?_⟩
  rw [gen_sub, gen_mul, g₁, g₂]
  have h1 := cov_coord_le ha' hL hlin b hf
  rw [← flowVar_eq ha hf] at h1
  have h2 (k : Fin n) : cov[f, fun x => ⟪b k, x⟫; μ.tilted (shellTilt c t)] =
      ev μ (fun x => f x * ⟪b k, x⟫) c t - ev μ f c t * mean b μ c t k :=
    covariance_eq_sub (cpt_memLp ha' hf) (cpt_memLp ha' (by fun_prop))
  simp_rw [h2, sq] at h1
  linarith

end MathlibExt.Probability.ThinShell

end

/-! ### The flow at one point -/

section

open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped Topology ProbabilityTheory RealInnerProductSpace
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {R t Λ : ℝ}
  {p f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- For `t > 0`, the tilt of a compactly supported law with log-concave density by
`⟪c, x⟫ - t ‖x‖² / 2` is strongly log-concave with parameter `t`. -/
private lemma strong_tilt [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    (hp : IsLogConcaveDensity p) (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (c : E) (ht : 0 < t) : Strong (μ.tilted (shellTilt c t)) R t := by
  have hTc (c : E) (t : ℝ) : Continuous (shellTilt c t) := by unfold shellTilt; fun_prop
  have hi : Integrable (fun x => exp (shellTilt c t x)) μ :=
    cpt_int ha (by have := hTc c t; fun_prop)
  have hZ := integral_exp_pos hi
  set Z := ∫ x, exp (shellTilt c t x) ∂μ with hZd
  refine ⟨cpt_tilted_prob ha (hTc c t), tilted_mem ha _,
    ⟨fun x => p x * (exp (shellTilt c t x) / Z), ⟨?_, fun x => ?_, fun x y θ h0 h1 => ?_⟩, ?_⟩, ht,
    fun c' s => ?_⟩
  · have := (hTc c t).measurable
    exact hp.1.mul (by fun_prop)
  · exact mul_nonneg (hp.2.1 x) (by positivity)
  · have hs : 0 < 1 - θ := sub_pos.mpr h1
    have h2 := hp.2.2 x y θ h0 h1
    simp only [Real.rpow_eq_pow] at h2 ⊢
    have h3 (x : E) : 0 ≤ exp (shellTilt c t x) / Z := by positivity
    rw [Real.mul_rpow (hp.2.1 x) (h3 x), Real.mul_rpow (hp.2.1 y) (h3 y), mul_mul_mul_comm]
    refine mul_le_mul h2 ?_ (by have := Real.rpow_nonneg (h3 x) (1 - θ)
                                have := Real.rpow_nonneg (h3 y) θ
                                positivity) (hp.2.1 _)
    rw [div_rpow (exp_pos _).le hZ.le, div_rpow (exp_pos _).le hZ.le, div_mul_div_comm,
      ← rpow_add hZ, sub_add_cancel, rpow_one, ← exp_mul, ← exp_mul, ← exp_add]
    refine div_le_div_of_nonneg_right (exp_le_exp.mpr ?_) hZ.le
    have h4 : shellTilt c t ((1 - θ) • x + θ • y) -
        (shellTilt c t x * (1 - θ) + shellTilt c t y * θ) =
        t / 2 * (θ * (1 - θ)) * ‖x - y‖ ^ 2 := by
      simp only [shellTilt]
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    have h5 : 0 ≤ t / 2 * (θ * (1 - θ)) * ‖x - y‖ ^ 2 := by positivity
    linarith
  · have h2 : μ.tilted (shellTilt c t) =
        μ.withDensity fun x => ENNReal.ofReal (exp (shellTilt c t x) / Z) := rfl
    have h3 : Measurable fun x => ENNReal.ofReal (p x) := hp.1.ennreal_ofReal
    have h4 : Measurable fun x => ENNReal.ofReal (exp (shellTilt c t x) / Z) := by
      have := (hTc c t).measurable
      fun_prop
    rw [h2]
    conv_lhs => rw [hd]
    rw [← withDensity_mul _ h3 h4]
    congr 1
    funext x
    rw [Pi.mul_apply, ENNReal.ofReal_mul (hp.2.1 x)]
  · rw [tilted_tilted hi]
    have h2 : shellTilt c t + shellTilt c' s = shellTilt (c + c') (t + s) := by
      funext x
      simp only [Pi.add_apply, shellTilt, inner_add_left]
      ring
    rw [h2]
    exact hp.midpointBound_tilted hd _ _

/-- One plus the trace of the power `m + 2` of the covariance matrix of the tilted laws. -/
private noncomputable def powerTrace (μ : Measure E) (m : ℕ) (c : E) (t : ℝ) : ℝ :=
  Matrix.trace ((Matrix.of fun i j => covEntry (EuclideanSpace.basisFun (Fin n) ℝ) μ i j c t) ^
    (m + 2)) + 1

private lemma young_pow (q : ℕ) {z : ℝ} (hz : 0 ≤ z) : (q + 1) * z ^ q ≤ q * z ^ (q + 1) + 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 := mul_le_mul_of_nonneg_right ih hz
    have h2 : 0 ≤ (z ^ (q + 1) - 1) * (z - 1) := by
      rcases le_total 1 z with h | h
      · exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ h)) (sub_nonneg.mpr h)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hz h))
          (sub_nonpos.mpr h)
    push_cast
    have e1 : (↑q + 1) * z ^ q * z = (↑q + 1) * z ^ (q + 1) := by ring
    have e2 : (↑q * z ^ (q + 1) + 1) * z = ↑q * z ^ (q + 1 + 1) + z := by ring
    have e3 : (z ^ (q + 1) - 1) * (z - 1) = z ^ (q + 1 + 1) - z ^ (q + 1) - z + 1 := by ring
    rw [e1, e2] at h1
    rw [e3] at h2
    linarith

/-- A comparison of consecutive power sums of at most `2 ^ (q + 1)` nonnegative terms. -/
private lemma power_sum_le {l : Fin n → ℝ} (hl : ∀ i, 0 ≤ l i) {u : ℝ} (hu : 0 < u) (q : ℕ)
    (hn : (n : ℝ) ≤ 2 ^ (q + 1)) (hs : ∑ i, l i ^ (q + 1) ≤ u ^ (q + 1)) :
    ∑ i, l i ^ q ≤ 2 * u ^ q := by
  have h1 (i : Fin n) : (q + 1) * (2 ^ q * l i ^ q) * u ≤
      q * (2 ^ (q + 1) * l i ^ (q + 1)) + u ^ (q + 1) := by
    have h2 := mul_le_mul_of_nonneg_right (young_pow q (div_nonneg (mul_nonneg zero_le_two (hl i))
      hu.le)) (pow_nonneg hu.le (q + 1))
    rw [div_pow, div_pow, mul_pow, mul_pow] at h2
    have h3 : (↑q + 1) * (2 ^ q * l i ^ q / u ^ q) * u ^ (q + 1) =
        (q + 1) * (2 ^ q * l i ^ q) * u := by
      rw [pow_succ u q]
      field_simp
    have h4 : (↑q * (2 ^ (q + 1) * l i ^ (q + 1) / u ^ (q + 1)) + 1) * u ^ (q + 1) =
        q * (2 ^ (q + 1) * l i ^ (q + 1)) + u ^ (q + 1) := by field_simp
    rwa [h3, h4] at h2
  have h5 := sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [← sum_mul, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at h5
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  have h6 : (0 : ℝ) < (q + 1) * 2 ^ q * u := by positivity
  refine le_of_mul_le_mul_left ?_ h6
  have h7 : (q : ℝ) * (2 ^ (q + 1) * ∑ i, l i ^ (q + 1)) ≤ q * (2 ^ (q + 1) * u ^ (q + 1)) := by
    gcongr
  have h8 : (n : ℝ) * u ^ (q + 1) ≤ 2 ^ (q + 1) * u ^ (q + 1) := by gcongr
  calc _ = (q + 1) * (2 ^ q * ∑ i, l i ^ q) * u := by ring
    _ ≤ q * (2 ^ (q + 1) * u ^ (q + 1)) + 2 ^ (q + 1) * u ^ (q + 1) := by linarith
    _ = _ := by ring

/-- The shifted power trace in a basis that diagonalises the covariance at a given point. -/
private lemma powerTrace_diag [IsFiniteMeasure μ] [NeZero μ]
    (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) (m : ℕ)
    (c : E) (t : ℝ) : ∃ (b : OrthonormalBasis (Fin n) ℝ E) (l : Fin n → ℝ), (∀ i, 0 ≤ l i) ∧
      (∀ i j, covMat b (μ.tilted (shellTilt c t)) i j = if i = j then l i else 0) ∧
      (∀ x s, powerTrace μ m x s =
        Matrix.trace ((Matrix.of fun i j => covEntry b μ i j x s) ^ (m + 2)) + 1) ∧
      powerTrace μ m c t = ∑ i, l i ^ (m + 2) + 1 := by
  have hpr := cpt_tilted_prob ha (T := shellTilt c t) (by unfold shellTilt; fun_prop)
  obtain ⟨b, l, hl, hdl⟩ := exists_diag (tilted_mem ha (shellTilt c t))
  have hptr (x : E) (s : ℝ) : powerTrace μ m x s =
      Matrix.trace ((Matrix.of fun i j => covEntry b μ i j x s) ^ (m + 2)) + 1 := by
    have := cpt_tilted_prob ha (T := shellTilt x s) (by unfold shellTilt; fun_prop)
    have h1 := trace_basis (tilted_mem ha (shellTilt x s))
      (EuclideanSpace.basisFun (Fin n) ℝ) b (m + 2)
    have h2 (b : OrthonormalBasis (Fin n) ℝ E) : (Matrix.of fun i j => covEntry b μ i j x s) =
        covMat b (μ.tilted (shellTilt x s)) := by
      ext i j
      exact covEntry_eq ha i j x s
    rw [powerTrace, h2, h2, h1]
  refine ⟨b, l, hl, hdl, hptr, ?_⟩
  have h1 : (Matrix.of fun i j => covEntry b μ i j c t) = Matrix.diagonal l := by
    ext i j
    rw [Matrix.of_apply, covEntry_eq ha, Matrix.diagonal_apply]
    exact hdl i j
  have h2 := trace_diag l 1 (m + 2)
  rw [Matrix.mul_one] at h2
  rw [hptr, h1, h2]
  simp

private lemma one_le_powerTrace [IsFiniteMeasure μ] [NeZero μ]
    (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) (m : ℕ)
    (c : E) (t : ℝ) : 1 ≤ powerTrace μ m c t := by
  obtain ⟨b, l, hl, -, -, h⟩ := powerTrace_diag ha m c t
  have := sum_nonneg fun i (_ : i ∈ Finset.univ) => pow_nonneg (hl i) (m + 2)
  rw [h]
  linarith

/-- The estimates needed at one point `(c, t)` with `t > 0`, in terms of the root `u` of order
`m + 2` of the shifted power trace: two bounds for the variance of a `C¹` function whose derivative
is bounded by `Λ`, a lower bound for the generator on it, an upper bound for the generator on the
shifted power trace, and a bound for the gradient of the latter. -/
private lemma flow_point [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    (hR : 0 ≤ R) (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) (m : ℕ)
    (hn : (n : ℝ) ≤ 2 ^ (m + 2)) (hf : ContDiff ℝ 1 f) (hΛ : ∀ x, ‖fderiv ℝ f x‖ ≤ Λ)
    (c : E) (ht : 0 < t) :
    ∀ u, 0 < u → u ^ (m + 2) = powerTrace μ m c t →
      flowVar μ f c t ≤ √(u / t) * ev μ (fun x => ‖fderiv ℝ f x‖ ^ 2) c t ∧
      flowVar μ f c t ≤ Λ ^ 2 * (n * u) ∧
      ∃ b : OrthonormalBasis (Fin n) ℝ E,
        (∃ τ g q, Jet b (flowVar μ f) c t τ g q ∧
          -(u * flowVar μ f c t) ≤ generator (mean b μ c t) τ g q) ∧
        ∃ τ g q, Jet b (powerTrace μ m) c t τ g q ∧
          generator (mean b μ c t) τ g q ≤ 8 * (m + 2 : ℕ) ^ 2 * √(u / t) * powerTrace μ m c t ∧
          ∑ k, g k ^ 2 ≤ 576 * (m + 2 : ℕ) ^ 2 * u * powerTrace μ m c t ^ 2 := by
  let σ := μ.tilted (shellTilt c t)
  have hσ : Strong σ R t := strong_tilt ha hp hd c ht
  have hpr : IsProbabilityMeasure σ := hσ.prob
  have ha' : ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R := hσ.mem
  obtain ⟨b, l, hl, hdl, hptr, hval⟩ := powerTrace_diag ha m c t
  have hsum : 0 ≤ ∑ i, l i ^ (m + 2) := sum_nonneg fun i _ => pow_nonneg (hl i) _
  intro u hu hup
  have hlu (i : Fin n) : l i ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := m + 2) (by omega) hu.le ?_
    rw [hup, hval]
    have := single_le_sum (f := fun i => l i ^ (m + 2)) (fun i _ => pow_nonneg (hl i) _)
      (Finset.mem_univ i)
    linarith
  have hlin : ∀ v : E, Var[fun x => ⟪v, x⟫; σ] ≤ u * ‖v‖ ^ 2 := var_diag_le ha' hdl hlu
  have hsum' : ∑ i, l i ^ (m + 2) ≤ powerTrace μ m c t := by rw [hval]; linarith
  refine ⟨?_, ?_, b, jet_flowVar ha hf.continuous b c t hu.le hlin, ?_⟩
  · rw [flowVar_eq ha hf.continuous]
    exact improved_C1 hσ hR hu.le hlin hf
  · rw [flowVar_eq ha hf.continuous]
    exact lip_variance_trace ha' hdl hlu hf hΛ
  have hjet := fun i j => jet_covEntry ha b c t i j
  choose τ q hJ hgen using hjet
  obtain ⟨Q, hQ, hQle⟩ := jet_trace (A := covEntry b μ) (l := l) hJ
    (fun i j => (covEntry_eq ha i j c t).trans (hdl i j)) hl (fun i j k => third_swap i j k) m
  have hJone : Jet b (fun (_ : E) (_ : ℝ) => (-1 : ℝ)) c t 0 0 0 :=
    Jet.timeFn b c (hasDerivAt_const t (-1 : ℝ))
  have hJ' := hQ.sub hJone
  have hfe : (fun x s => Matrix.trace ((Matrix.of fun i j => covEntry b μ i j x s) ^ (m + 2)) - -1)
      =
      powerTrace μ m := by
    funext x s
    rw [hptr]
    ring
  rw [hfe] at hJ'
  refine ⟨_, _, _, hJ', ?_, ?_⟩
  · -- the generator
    let β := mean b μ c t
    let N : ℝ := (m + 2 : ℕ)
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have h1 : generator β ((m + 2 : ℕ) * ∑ i, l i ^ (m + 1) * τ i i - 0)
        (fun k => (m + 2 : ℕ) * ∑ i, l i ^ (m + 1) * third b σ i i k - (0 : Fin n → ℝ) k)
        (fun k => Q k - (0 : Fin n → ℝ) k) ≤
        N * ∑ i, l i ^ (m + 1) * generator β (τ i i) (third b σ i i) (q i i) +
          N * (m + 1 : ℕ) * ∑ i, l i ^ m * ∑ j, ∑ k, third b σ i j k ^ 2 := by
      have h2 : N * ∑ i, l i ^ (m + 1) * generator β (τ i i) (third b σ i i) (q i i) =
          N * ∑ i, l i ^ (m + 1) * τ i i + ∑ k, ((N * ∑ i, l i ^ (m + 1) * q i i k) / 2 +
            β k * (N * ∑ i, l i ^ (m + 1) * third b σ i i k)) := by
        have e1 (k : Fin n) : (N * ∑ i, l i ^ (m + 1) * q i i k) / 2 +
            β k * (N * ∑ i, l i ^ (m + 1) * third b σ i i k) =
            N * ∑ i, l i ^ (m + 1) * (q i i k / 2 + β k * third b σ i i k) := by
          rw [mul_left_comm, mul_div_assoc, ← mul_add]
          congr 1
          rw [sum_div, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
        simp_rw [e1]
        rw [← mul_sum, sum_comm, ← mul_add, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [generator, mul_add, mul_sum]
      have h3 : N * (m + 1 : ℕ) * ∑ i, l i ^ m * ∑ j, ∑ k, third b σ i j k ^ 2 =
          ∑ k, (2 * (N * (m + 1 : ℕ)) * ∑ i, ∑ j, l i ^ m * third b σ i j k ^ 2) / 2 := by
        have e1 (k : Fin n) :
            (2 * (N * (m + 1 : ℕ)) * ∑ i, ∑ j, l i ^ m * third b σ i j k ^ 2) / 2 =
            N * (m + 1 : ℕ) * ∑ i, ∑ j, l i ^ m * third b σ i j k ^ 2 := by ring
        simp_rw [e1]
        rw [← mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm, mul_sum]
        exact sum_congr rfl fun j _ => by rw [mul_sum]
      rw [h2, h3, add_assoc, ← sum_add_distrib]
      unfold generator
      simp only [Pi.zero_apply, sub_zero]
      refine add_le_add_right (sum_le_sum fun k _ => ?_) _
      have := hQle k
      change Q k ≤ N * _ + 2 * (N * _) * _ at this
      change Q k / 2 + β k * (N * _) ≤ _
      linarith
    refine h1.trans ?_
    have h4 (i : Fin n) : l i ^ (m + 1) * generator β (τ i i) (third b σ i i) (q i i) ≤ 0 := by
      rw [hgen]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (hl i) _)
        (neg_nonpos.mpr (sum_nonneg fun k _ => mul_self_nonneg _))
    have h5 (i : Fin n) : l i ^ m * ∑ j, ∑ k, third b σ i j k ^ 2 ≤
        4 * √(u / t) * u * l i ^ (m + 1) := by
      have h6 := mul_le_mul_of_nonneg_left (third_row_le ha' hσ hR hdl hl hlu hu.le i)
        (pow_nonneg (hl i) m)
      refine h6.trans (le_of_eq ?_)
      ring
    have h7 : ∑ i, l i ^ (m + 1) ≤ 2 * u ^ (m + 1) :=
      power_sum_le hl hu (m + 1) hn (by rw [hup]; exact hsum')
    have h8 : ∑ i, l i ^ m * ∑ j, ∑ k, third b σ i j k ^ 2 ≤ 8 * √(u / t) * powerTrace μ m c t := by
      refine (sum_le_sum fun i _ => h5 i).trans ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq ?_)
      rw [← hup]
      ring
    have h9 : N * ∑ i, l i ^ (m + 1) * generator β (τ i i) (third b σ i i) (q i i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hN (sum_nonpos fun i _ => h4 i)
    have hP : 0 ≤ powerTrace μ m c t := by rw [hval]; linarith
    have h10 : N * (m + 1 : ℕ) ≤ N ^ 2 := by
      rw [sq]
      refine mul_le_mul_of_nonneg_left ?_ hN
      unfold N
      exact_mod_cast Nat.le_succ _
    have h11 : N * (m + 1 : ℕ) * ∑ i, l i ^ m * ∑ j, ∑ k, third b σ i j k ^ 2 ≤
        N ^ 2 * (8 * √(u / t) * powerTrace μ m c t) :=
      (mul_le_mul_of_nonneg_left h8 (by positivity)).trans
        (mul_le_mul_of_nonneg_right h10 (by positivity))
    change _ ≤ 8 * N ^ 2 * √(u / t) * powerTrace μ m c t
    linarith
  · have h1 := third_trace_le ha' (t := t) (by simpa [σ] using hp.midpointBound_tilted hd c t)
      ht.le hdl hl hlu hu.le (m + 1)
    simp only [Pi.zero_apply, sub_zero, mul_pow, ← mul_sum]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ((m + 2 : ℕ) : ℝ))
    have h3 := pow_le_pow_left₀ hsum hsum' 2
    have h4 := mul_le_mul_of_nonneg_left h3
      (show 0 ≤ ((m + 2 : ℕ) : ℝ) ^ 2 * (576 * u) by positivity)
    change _ ≤ _ * (576 * u * (∑ i, l i ^ (m + 2)) ^ 2) at h2
    linarith

end MathlibExt.Probability.ThinShell

end

/-! ### Scalar estimates for the barrier -/

section

open Real

namespace MathlibExt.Probability.ThinShell

/-- The first two derivatives of `w ↦ exp (-β w ^ (-r))` at `w > 0`. -/
private lemma profile_deriv (β r : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun w => exp (-β * w ^ (-r))) (β * r * (w ^ (-r) / w) * exp (-β * w ^ (-r))) w ∧
    HasDerivAt (fun w => β * r * (w ^ (-r) / w) * exp (-β * w ^ (-r)))
      ((β * r * (-(r + 1) * (w ^ (-r) / w ^ 2)) + (β * r * (w ^ (-r) / w)) ^ 2) *
        exp (-β * w ^ (-r))) w := by
  have h1 : HasDerivAt (fun w : ℝ => w ^ (-r)) (-r * (w ^ (-r) / w)) w := by
    refine (Real.hasDerivAt_rpow_const (p := -r) (Or.inl hw.ne')).congr_deriv ?_
    rw [rpow_sub_one hw.ne']
  have h2 : HasDerivAt (fun w => exp (-β * w ^ (-r)))
      (β * r * (w ^ (-r) / w) * exp (-β * w ^ (-r))) w := by
    refine ((h1.const_mul (-β)).exp).congr_deriv ?_
    ring
  refine ⟨h2, ?_⟩
  refine ((((h1.div (hasDerivAt_id' w) hw.ne').const_mul (β * r)).mul h2)).congr_deriv ?_
  have := hw.ne'
  simp only [Pi.div_apply]
  field_simp
  ring

/-- The scalar estimate that makes the barrier a supersolution. -/
private lemma barrier_scalar {β P r K z u s Ψ θ e γ S : ℝ} (hβ : 0 < β) (hP : 0 < P)
    (hr : r * P = 1 / 2)
    (hK : K = 8 * P) (hz : 0 < z) (hu : 0 < u) (hzu : z ^ 2 * u = 1) (hs : 0 < s) (hΨ : 0 < Ψ)
    (hθ : 0 ≤ θ) (he : 0 < e) (hγ : γ ≤ 8 * P ^ 2 * √(u / s) * Ψ)
    (hS0 : 0 ≤ S) (hS : S ≤ 576 * P ^ 2 * u * Ψ ^ 2) :
    θ * (-β * (K * (1 / (2 * √s))) - 72 * β ^ 2) * e +
      θ * (β * r * (z / Ψ) * e * γ +
        (β * r * (-(r + 1) * (z / Ψ ^ 2)) + (β * r * (z / Ψ)) ^ 2) * e / 2 * S) ≤ 0 := by
  have hr0 : 0 < r := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hP.le
    linarith
  have hsq : 0 < √s := sqrt_pos.mpr hs
  have hzs : z * √(u / s) = 1 / √s := by
    rw [sqrt_div hu.le, ← mul_div_assoc]
    congr 1
    rw [← sqrt_sq hz.le, ← sqrt_mul (sq_nonneg z), hzu, sqrt_one]
  have h1 : β * r * (z / Ψ) * e * γ ≤ 4 * β * P * (1 / √s) * e := by
    have h2 := mul_le_mul_of_nonneg_left hγ (show 0 ≤ β * r * (z / Ψ) * e by positivity)
    refine h2.trans (le_of_eq ?_)
    calc _ = 8 * β * (r * P) * P * (z * √(u / s)) * e * (Ψ / Ψ) := by ring
      _ = _ := by rw [hr, hzs, div_self hΨ.ne']; ring
  have h3 : (β * r * (-(r + 1) * (z / Ψ ^ 2)) + (β * r * (z / Ψ)) ^ 2) * e / 2 * S ≤
      72 * β ^ 2 * e := by
    have h4 : β * r * (-(r + 1) * (z / Ψ ^ 2)) ≤ 0 := by
      have : 0 ≤ β * r * ((r + 1) * (z / Ψ ^ 2)) := by positivity
      linarith
    have h5 : (β * r * (-(r + 1) * (z / Ψ ^ 2)) + (β * r * (z / Ψ)) ^ 2) * e / 2 * S ≤
        (β * r * (z / Ψ)) ^ 2 * e / 2 * S := by
      refine mul_le_mul_of_nonneg_right ?_ hS0
      have := mul_le_mul_of_nonneg_right (add_le_add_left h4 ((β * r * (z / Ψ)) ^ 2)) he.le
      rw [zero_add] at this
      linarith
    have h6 := mul_le_mul_of_nonneg_left hS (show 0 ≤ (β * r * (z / Ψ)) ^ 2 * e / 2 by positivity)
    refine h5.trans (h6.trans (le_of_eq ?_))
    calc _ = 288 * β ^ 2 * (r * P) ^ 2 * (z ^ 2 * u) * e * (Ψ / Ψ) ^ 2 := by ring
      _ = _ := by rw [hr, hzu, div_self hΨ.ne']; ring
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h1 h3) hθ
  have h8 : θ * (-β * (K * (1 / (2 * √s))) - 72 * β ^ 2) * e =
      -(θ * (4 * β * P * (1 / √s) * e + 72 * β ^ 2 * e)) := by
    rw [hK]
    field_simp
    ring
  rw [h8]
  linarith

end MathlibExt.Probability.ThinShell

end

/-! ### The barrier -/

section

open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped Topology ProbabilityTheory RealInnerProductSpace
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {R t Λ : ℝ}
  {p f : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma powerTrace_cont [IsFiniteMeasure μ] [NeZero μ]
    (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) (m : ℕ) :
    Continuous fun p : E × ℝ => powerTrace μ m p.1 p.2 := by
  have h : Continuous fun p : E × ℝ => (Matrix.of fun i j =>
      covEntry (EuclideanSpace.basisFun (Fin n) ℝ) μ i j p.1 p.2 : Matrix (Fin n) (Fin n) ℝ) := by
    refine continuous_matrix fun i j => ?_
    exact (ev_cont ha (by fun_prop)).sub ((ev_cont ha (by fun_prop)).mul (ev_cont ha (by fun_prop)))
  exact ((h.pow (m + 2)).matrix_trace).add continuous_const

private lemma flowVar_cont [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    (hf : Continuous f) : Continuous fun p : E × ℝ => flowVar μ f p.1 p.2 :=
  (ev_cont ha (by fun_prop)).sub ((ev_cont ha hf).mul (ev_cont ha hf))

/-- The squared norm of the derivative of `f`. -/
private noncomputable def gradSq (f : E → ℝ) (x : E) : ℝ := ‖fderiv ℝ f x‖ ^ 2

private lemma gradSq_cont (hf : ContDiff ℝ 1 f) : Continuous (gradSq f) :=
  (hf.continuous_fderiv one_ne_zero).norm.pow 2

private lemma ev_gradSq_nonneg (μ : Measure E) (f : E → ℝ) (x : E) (s : ℝ) :
    0 ≤ ev μ (gradSq f) x s :=
  integral_nonneg fun _ => sq_nonneg _

/-- The factor of the barrier that depends only on time. -/
private noncomputable def weight (D β K s : ℝ) : ℝ :=
    D * exp (-β * (K * √s - 1 / 2) - 72 * β ^ 2 * s)

/-- The function to which the maximum principle is applied: the variance of `f` under the tilted
law, times an exponential of time, minus `Q` times the energy of `f` under the tilted law, minus
the barrier. -/
private noncomputable def barrier (μ : Measure E) (f : E → ℝ) (m : ℕ) (D β K r Q : ℝ) (x : E)
    (s : ℝ) : ℝ :=
  exp (16 * s) * flowVar μ f x s - Q * ev μ (gradSq f) x s - weight D β K s * exp
      (-β * powerTrace μ m x s ^ (-r))

private lemma weight_deriv (D β K : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (weight D β K) (weight D β K s * (-β * (K * (1 / (2 * √s))) - 72 * β ^ 2)) s := by
  have e1 := (((hasDerivAt_sqrt hs.ne').const_mul K).sub_const (1 / 2)).const_mul (-β)
  have e2 := ((e1.sub ((hasDerivAt_id' s).const_mul (72 * β ^ 2))).exp).const_mul D
  refine e2.congr_deriv ?_
  simp only [weight, Pi.sub_apply]
  ring

/-- The root `u` of order `m + 2` of `Ψ > 0`, and its relation to `Ψ ^ (-r)`, where
`r = 1 / (2 (m + 2))`. -/
private lemma root_facts (m : ℕ) {Ψ r : ℝ} (hΨ : 0 < Ψ) (hr : r = 1 / (2 * ((m + 2 : ℕ) : ℝ))) :
    ∃ u, 0 < u ∧ u ^ (m + 2) = Ψ ∧ (Ψ ^ (-r)) ^ 2 * u = 1 := by
  have hP : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  refine ⟨Ψ ^ (((m + 2 : ℕ) : ℝ)⁻¹), rpow_pos_of_pos hΨ _,
    Real.rpow_inv_natCast_pow hΨ.le (by omega), ?_⟩
  rw [← Real.rpow_natCast, ← rpow_mul hΨ.le, ← rpow_add hΨ]
  have h1 : -r * ((2 : ℕ) : ℝ) + ((m + 2 : ℕ) : ℝ)⁻¹ = 0 := by
    rw [hr, one_div, mul_inv]
    push_cast
    ring
  rw [h1, rpow_zero]

/-- Where `u ≤ 16`, some generator with bounded drift is nonnegative on the function to which the
maximum principle is applied. -/
private lemma barrier_gen [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    (hR : 0 ≤ R) (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) (m : ℕ)
    (hn : (n : ℝ) ≤ 2 ^ (m + 2)) (hf : ContDiff ℝ 1 f) (hΛ : ∀ x, ‖fderiv ℝ f x‖ ≤ Λ)
    {β D r u s Q : ℝ} (hβ : 0 < β) (hD : 0 ≤ D)
    (hr : r = 1 / (2 * ((m + 2 : ℕ) : ℝ))) (x : E) (hs : 0 < s) (hu : 0 < u)
    (hup : u ^ (m + 2) = powerTrace μ m x s) (hzu : (powerTrace μ m x s ^ (-r)) ^ 2 * u = 1)
        (hu16 : u ≤ 16) :
    ∃ b β' τ g q, Jet b (barrier μ f m D β (8 * ((m + 2 : ℕ) : ℝ)) r Q) x s τ g q ∧
      ∑ k, β' k ^ 2 ≤ n * R ^ 2 ∧ 0 ≤ generator β' τ g q := by
  have hP : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hrP : r * ((m + 2 : ℕ) : ℝ) = 1 / 2 := by rw [hr]; field_simp
  have hΨ (x : E) (s : ℝ) : 0 < powerTrace μ m x s :=
      zero_lt_one.trans_le (one_le_powerTrace ha m x s)
  have hv0 : 0 ≤ flowVar μ f x s := by
    rw [flowVar_eq ha hf.continuous]
    exact variance_nonneg _ _
  obtain ⟨-, -, b, ⟨τ₁, g₁, q₁, J₁, hg₁⟩, τ₂, g₂, q₂, J₂, hg₂, hS⟩ :=
    flow_point ha hR hp hd m hn hf hΛ x hs u hu hup
  obtain ⟨τ₃, q₃, J₃, hg₃⟩ := jet_ev ha (gradSq_cont hf) b x s
  have d1 : HasDerivAt (fun s : ℝ => exp (16 * s)) (16 * exp (16 * s)) s := by
    refine (((hasDerivAt_id' s).const_mul 16).exp).congr_deriv ?_
    ring
  have JV := ((Jet.timeFn b x d1).mul J₁).sub
    ((Jet.timeFn b x (hasDerivAt_const s Q)).mul J₃)
  have JE := J₂.comp (F := fun w => exp (-β * w ^ (-r)))
    (F' := fun w => β * r * (w ^ (-r) / w) * exp (-β * w ^ (-r))) hΨ
    (fun w hw => (profile_deriv β r hw).1) (profile_deriv β r (hΨ x s)).2
  have JW := (Jet.timeFn b x (weight_deriv D β (8 * ((m + 2 : ℕ) : ℝ)) hs)).mul JE
  refine ⟨b, mean b μ x s, _, _, _, JV.sub JW, ?_, ?_⟩
  · have h4 (k : Fin n) : mean b μ x s k ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) (ev_abs_le ha (fun z hz => ?_) _ _) 2
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [b.norm_eq_one, one_mul]
      simpa using hz
    calc _ ≤ ∑ _k : Fin n, R ^ 2 := sum_le_sum fun k _ => h4 k
      _ = _ := by simp
  · rw [gen_sub, gen_sub, gen_mul, gen_mul, gen_mul, gen_comp, hg₃]
    have e0 (d : ℝ) : generator (mean b μ x s) d (0 : Fin n → ℝ) 0 = d := by simp [generator]
    rw [e0, e0, e0]
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero, mul_zero, sub_zero]
    have h4 := barrier_scalar (e := exp (-β * powerTrace μ m x s ^ (-r)))
      (θ := weight D β (8 * ((m + 2 : ℕ) : ℝ)) s) hβ hP hrP rfl (rpow_pos_of_pos (hΨ x s) _) hu
      hzu hs (hΨ x s) (by unfold weight; positivity) (exp_pos _) hg₂
      (sum_nonneg fun k _ => sq_nonneg _) hS
    have h5 : 0 ≤ 16 * exp (16 * s) * flowVar μ f x s +
        exp (16 * s) * generator (mean b μ x s) τ₁ g₁ q₁ := by
      have h6 := mul_le_mul_of_nonneg_left hg₁ (exp_pos (16 * s)).le
      have h7 := mul_nonneg (exp_pos (16 * s)).le (mul_nonneg (sub_nonneg.mpr hu16) hv0)
      linarith
    exact sub_nonneg.mpr (h4.trans h5)

/-- The conditions met by the terminal time `1 / (1024 P² + 72 β²)`. -/
private lemma time_facts {P β : ℝ} (hP : 1 ≤ P) :
    0 < 1024 * P ^ 2 + 72 * β ^ 2 ∧ 16 * (1024 * P ^ 2 + 72 * β ^ 2)⁻¹ ≤ 1 ∧
      72 * β ^ 2 * (1024 * P ^ 2 + 72 * β ^ 2)⁻¹ ≤ 1 ∧
      ∀ s ≤ (1024 * P ^ 2 + 72 * β ^ 2)⁻¹, 8 * P * √s ≤ 1 / 4 := by
  have hX : 0 < 1024 * P ^ 2 + 72 * β ^ 2 := by positivity
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hβ2 := sq_nonneg β
  refine ⟨hX, ?_, ?_, fun s hs => ?_⟩
  · rw [← div_eq_mul_inv, div_le_one hX]
    linarith
  · rw [← div_eq_mul_inv, div_le_one hX]
    linarith
  · have hP0 : 0 < P := by linarith
    have h1 : √s ≤ 1 / (32 * P) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, hs.trans ?_⟩
      rw [div_pow, one_pow, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [mul_pow]
      linarith
    calc 8 * P * √s ≤ 8 * P * (1 / (32 * P)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 4 := by field_simp; norm_num

private lemma barrier_cont [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    (hf : ContDiff ℝ 1 f) (m : ℕ)
    (D β K r Q : ℝ) : (Continuous fun p : E × ℝ => barrier μ f m D β K r Q p.1 p.2) ∧
      Continuous fun p : E × ℝ => powerTrace μ m p.1 p.2 ^ (-r) + K * √p.2 := by
  have h1 : Continuous fun p : E × ℝ => powerTrace μ m p.1 p.2 ^ (-r) :=
    (powerTrace_cont ha m).rpow_const fun p =>
      Or.inl (zero_lt_one.trans_le (one_le_powerTrace ha m p.1 p.2)).ne'
  have h2 := flowVar_cont ha hf.continuous
  have h3 := ev_cont ha (gradSq_cont hf)
  constructor
  · unfold barrier weight
    fun_prop
  · fun_prop

/-- Suppose that the origin lies in the region at a positive initial time before the terminal time
`1 / X`. Then the function to which the maximum principle is applied, with `Q = 12 √X`, is
nonpositive at the origin at the initial time. -/
private lemma barrier_max [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    (hR : 0 ≤ R) (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) (m : ℕ)
    (hn : (n : ℝ) ≤ 2 ^ (m + 2)) (hf : ContDiff ℝ 1 f) (hΛ : ∀ x, ‖fderiv ℝ f x‖ ≤ Λ)
    {β r K X t₀ : ℝ} (hβ : 0 < β)
    (hr : r = 1 / (2 * ((m + 2 : ℕ) : ℝ))) (hK : K = 8 * ((m + 2 : ℕ) : ℝ)) (hX : 0 < X)
    (hX16 : 16 * X⁻¹ ≤ 1) (hXβ : 72 * β ^ 2 * X⁻¹ ≤ 1) (hKX : ∀ s ≤ X⁻¹, K * √s ≤ 1 / 4)
    (h1 : 0 < t₀) (h2 : t₀ < X⁻¹) (h3 : 1 / 2 ≤ powerTrace μ m 0 t₀ ^ (-r) + K * √t₀) :
    barrier μ f m (128 * (Λ ^ 2 * n)) β K r (12 * √X) 0 t₀ ≤ 0 := by
  have hΨ (x : E) (s : ℝ) : 0 < powerTrace μ m x s :=
      zero_lt_one.trans_le (one_le_powerTrace ha m x s)
  have hD : (0 : ℝ) ≤ 128 * (Λ ^ 2 * n) := by positivity
  obtain ⟨hGc, hyc⟩ := barrier_cont ha hf m (128 * (Λ ^ 2 * n)) β K r (12 * √X)
  have hv0 (x : E) (s : ℝ) : 0 ≤ flowVar μ f x s := by
    rw [flowVar_eq ha hf.continuous]
    exact variance_nonneg _ _
  have hQ0 (x : E) (s : ℝ) : 0 ≤ 12 * √X * ev μ (gradSq f) x s :=
    mul_nonneg (by positivity) (ev_gradSq_nonneg _ _ _ _)
  have hW0 (x : E) (s : ℝ) :
      0 ≤ weight (128 * (Λ ^ 2 * n)) β K s * exp (-β * powerTrace μ m x s ^ (-r)) := by
    unfold weight
    positivity
  have he : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp (s : ℝ) (hs : s ≤ X⁻¹) : exp (16 * s) ≤ exp 1 := exp_le_exp.mpr (by linarith)
  have hreg (x : E) (s : ℝ) (hsT : s ≤ X⁻¹) (hy : 1 / 2 ≤ powerTrace μ m x s ^ (-r) + K * √s) :
      ∃ u, 0 < u ∧ u ^ (m + 2) = powerTrace μ m x s ∧ (powerTrace μ m x s ^ (-r)) ^ 2 * u = 1 ∧ u ≤
          16 := by
    obtain ⟨u, hu, hup, hzu⟩ := root_facts m (hΨ x s) hr
    refine ⟨u, hu, hup, hzu, ?_⟩
    have h2 : 1 / 4 ≤ powerTrace μ m x s ^ (-r) := by linarith [hKX s hsT]
    have h4 : (1 / 4 : ℝ) ^ 2 ≤ (powerTrace μ m x s ^ (-r)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h2 2
    have h5 := mul_le_mul_of_nonneg_right h4 hu.le
    rw [hzu] at h5
    linarith
  have hbound (x : E) (s : ℝ) (hs0 : 0 < s) (hsT : s ≤ X⁻¹)
      (hy : 1 / 2 ≤ powerTrace μ m x s ^ (-r) + K * √s) :
      exp (16 * s) * flowVar μ f x s ≤ exp 1 * (Λ ^ 2 * n * 16) := by
    obtain ⟨u, hu, hup, -, hu16⟩ := hreg x s hsT hy
    have h4 := (flow_point ha hR hp hd m hn hf hΛ x hs0 u hu hup).2.1
    have h5 : Λ ^ 2 * ((n : ℝ) * u) ≤ Λ ^ 2 * n * 16 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hu16 (by positivity)
    exact mul_le_mul (hexp s hsT) (h4.trans h5) (hv0 x s) (exp_pos _).le
  refine region_max (y := fun x s => powerTrace μ m x s ^ (-r) + K * √s)
      (A := exp 1 * (Λ ^ 2 * n * 16))
    (M := n * R ^ 2) h2 (by positivity) hGc hyc ?_ ?_ ?_ ?_ 0 h3
  · intro x s hs hy
    have h4 := hbound x s (h1.trans_le hs.1) hs.2 hy
    have h5 := hW0 x s
    have h6 := hQ0 x s
    unfold barrier
    linarith
  · intro x s hs hy
    have h6 := hbound x s (h1.trans_le hs.1) hs.2 hy.ge
    have h7 : weight (128 * (Λ ^ 2 * n)) β K s * exp (-β * powerTrace μ m x s ^ (-r)) =
        128 * (Λ ^ 2 * n) * exp (-72 * β ^ 2 * s) := by
      unfold weight
      rw [mul_assoc, ← exp_add]
      congr 2
      have h8 : powerTrace μ m x s ^ (-r) = 1 / 2 - K * √s := eq_sub_of_add_eq hy
      rw [h8]
      ring
    have h8 : exp (-1) ≤ exp (-72 * β ^ 2 * s) := by
      refine exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ 72 * β ^ 2 by positivity)
      linarith
    have h9 : exp 1 * (Λ ^ 2 * n * 16) ≤ 128 * (Λ ^ 2 * n) * exp (-1) := by
      have h10 : exp 1 * exp 1 ≤ 8 := by
        have := mul_le_mul he.le he.le (exp_pos 1).le (by norm_num)
        norm_num at this ⊢
        linarith
      have h11 : exp (-1) * exp 1 = 1 := by rw [← exp_add]; simp
      refine le_of_mul_le_mul_right ?_ (exp_pos 1)
      have h12 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ Λ ^ 2 * (n : ℝ) * 16 by positivity)
      calc _ = Λ ^ 2 * (n : ℝ) * 16 * (exp 1 * exp 1) := by ring
        _ ≤ Λ ^ 2 * n * 16 * 8 := h12
        _ = 128 * (Λ ^ 2 * n) * (exp (-1) * exp 1) := by rw [h11]; ring
        _ = _ := by ring
    have h13 := mul_le_mul_of_nonneg_left h8 hD
    have h14 := hQ0 x s
    unfold barrier
    rw [h7]
    linarith
  · intro x hy
    have hT : 0 < X⁻¹ := inv_pos.mpr hX
    obtain ⟨u, hu, hup, -, hu16⟩ := hreg x X⁻¹ le_rfl hy
    have h4 := (flow_point ha hR hp hd m hn hf hΛ x hT u hu hup).1
    have h5 := hW0 x X⁻¹
    have h6 : √(u / X⁻¹) ≤ 4 * √X := by
      rw [div_inv_eq_mul]
      calc √(u * X) ≤ √(4 ^ 2 * X) :=
            sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hX.le)
        _ = 4 * √X := by rw [sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
    have h7 : exp (16 * X⁻¹) * flowVar μ f x X⁻¹ ≤ 3 * (4 * √X * ev μ (gradSq f) x X⁻¹) :=
      mul_le_mul ((hexp X⁻¹ le_rfl).trans (by linarith))
        (h4.trans (mul_le_mul_of_nonneg_right h6 (ev_gradSq_nonneg _ _ _ _))) (hv0 x X⁻¹)
        (by norm_num)
    unfold barrier
    linarith
  · intro x s hs hy
    obtain ⟨u, hu, hup, hzu, hu16⟩ := hreg x s hs.2.le hy.le
    rw [hK]
    exact barrier_gen ha hR hp hd m hn hf hΛ hβ hD hr x (h1.trans_le hs.1) hu hup hzu hu16

/-- The bound for the variance of a `C¹` function `f`, whose derivative is bounded by `Λ`, under a
normalised nonzero finite measure with log-concave density and bounded support, when
`n ≤ 2 ^ (m + 2)` and the shifted power trace `Ψ` of its covariance satisfies
`3 / 5 ≤ Ψ ^ (-(1 / (2 (m + 2))))`. -/
private theorem bounded_case [IsFiniteMeasure μ] [NeZero μ]
    (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    (hR : 0 ≤ R) (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) (m : ℕ)
    (hn : (n : ℝ) ≤ 2 ^ (m + 2)) (hf : ContDiff ℝ 1 f) (hΛ : ∀ x, ‖fderiv ℝ f x‖ ≤ Λ)
    {β : ℝ} (hβ : 0 < β)
    (h0 : 3 / 5 ≤ powerTrace μ m 0 0 ^ (-(1 / (2 * ((m + 2 : ℕ) : ℝ))))) :
    flowVar μ f 0 0 ≤ 12 * √(1024 * ((m + 2 : ℕ) : ℝ) ^ 2 + 72 * β ^ 2) * ev μ (gradSq f) 0 0 +
      128 * n * exp (-(β / 10)) * Λ ^ 2 := by
  have hP1 : 1 ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
  obtain ⟨hX, hX16, hXβ, hKX⟩ := time_facts (β := β) hP1
  set r := 1 / (2 * ((m + 2 : ℕ) : ℝ)) with hr
  set X := 1024 * ((m + 2 : ℕ) : ℝ) ^ 2 + 72 * β ^ 2
  obtain ⟨hGc, hyc⟩ := barrier_cont ha hf m (128 * (Λ ^ 2 * n)) β (8 * ((m + 2 : ℕ) : ℝ)) r
      (12 * √X)
  have hline : Continuous fun s : ℝ => ((0 : E), s) := by fun_prop
  have hy0 : 1 / 2 < powerTrace μ m 0 0 ^ (-r) + 8 * ((m + 2 : ℕ) : ℝ) * √0 := by
    rw [sqrt_zero, mul_zero, add_zero]
    exact lt_of_lt_of_le (by norm_num) h0
  have hlim : barrier μ f m (128 * (Λ ^ 2 * n)) β (8 * ((m + 2 : ℕ) : ℝ)) r (12 * √X) 0 0 ≤ 0 := by
    refine le_of_tendsto (((hGc.comp hline).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (inv_pos.mpr hX)),
      nhdsWithin_le_nhds (((hyc.comp hline).tendsto 0).eventually (lt_mem_nhds hy0))]
      with s h1 h2 h3
    exact barrier_max ha hR hp hd m hn hf hΛ hβ hr rfl hX hX16 hXβ hKX h1 h2 h3.le
  have h4 : weight (128 * (Λ ^ 2 * n)) β (8 * ((m + 2 : ℕ) : ℝ)) 0 *
      exp (-β * powerTrace μ m 0 0 ^ (-r)) ≤ 128 * (Λ ^ 2 * n) * exp (-(β / 10)) := by
    unfold weight
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    have := mul_le_mul_of_nonneg_left h0 hβ.le
    rw [sqrt_zero]
    linarith
  unfold barrier at hlim
  rw [mul_zero, exp_zero, one_mul] at hlim
  linarith

end MathlibExt.Probability.ThinShell

end

/-! ### Entropy from the Prékopa–Leindler inequality -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace ENNReal
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {h G : ℝ}
  {f g u : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma BddCont.const (a : ℝ) : BddCont (fun _ : E => a) :=
    ⟨continuous_const, |a|, fun _ => le_rfl⟩

private lemma BddCont.const_mul (a : ℝ) (hf : BddCont f) : BddCont (fun x => a * f x) :=
    (BddCont.const a).mul hf

private lemma BddCont.add (hf : BddCont f) (hg : BddCont g) : BddCont (fun x => f x + g x) := by
  obtain ⟨M, hM⟩ := hf.2
  obtain ⟨N, hN⟩ := hg.2
  exact ⟨hf.1.add hg.1, M + N, fun x => (norm_add_le _ _).trans (add_le_add (hM x) (hN x))⟩

private lemma BddCont.neg (hf : BddCont f) : BddCont (fun x => -f x) := by
  obtain ⟨M, hM⟩ := hf.2
  exact ⟨hf.1.neg, M, fun x => (norm_neg _).trans_le (hM x)⟩

private lemma BddCont.sub (hf : BddCont f) (hg : BddCont g) : BddCont (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private lemma tilt_interp (c : E) (t θ : ℝ) (x y : E) :
    shellTilt c t ((1 - θ) • x + θ • y) =
      (1 - θ) * shellTilt c t x + θ * shellTilt c t y + t * (θ * (1 - θ) * ‖x - y‖ ^ 2 / 2) := by
  simp only [shellTilt]
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- The posterior laws given an observation with noise `h > 0` satisfy the quadratic
Prékopa–Leindler inequality at scale `h`. -/
private lemma posterior_quadraticPL (hμ : Prior μ) (hh : 0 < h) (y : E) :
    QuadraticPrekopaLeindler (posterior μ h y) h := by
  intro t ht ht' u v w hu hv hw H
  obtain ⟨p, hp, hd⟩ := hμ.2.1
  have hZ := hμ.raw_pos hh (h⁻¹ • y)
  let T := shellTilt (h⁻¹ • y) h⁻¹
  have hTc : Continuous T := by unfold T shellTilt; fun_prop
  let Z := ∫ x, exp (T x) ∂μ
  have hZ' : 0 < Z := by simpa [raw, Z, T] using hZ
  let r (x : E) := ENNReal.ofReal (p x) * ENNReal.ofReal (exp (T x) / Z)
  have hr : Measurable r := hp.1.ennreal_ofReal.mul
    (by have := hTc.measurable; fun_prop)
  have he (a : E → ℝ≥0∞) (ha : Measurable a) :
      ∫⁻ x, a x ∂posterior μ h y = ∫⁻ x, r x * a x := by
    have h0 : ∫⁻ x, a x ∂posterior μ h y = ∫⁻ x, ENNReal.ofReal (exp (T x) / Z) * a x ∂μ :=
      lintegral_tilted _ _
    have hq : Measurable fun x => ENNReal.ofReal (exp (T x) / Z) := by
      have := hTc.measurable
      fun_prop
    rw [h0]
    clear_value Z
    have h1 := lintegral_withDensity_eq_lintegral_mul (volume : Measure E)
      hp.1.ennreal_ofReal (hq.mul ha)
    simp only [Pi.mul_apply, ← hd] at h1
    rw [h1]
    exact lintegral_congr fun x => by simp only [r, mul_assoc]
  rw [he u hu, he v hv, he w hw]
  refine MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler ht ht'
    (hr.mul hu) (hr.mul hv) (hr.mul hw) fun x z => ?_
  have hs : 0 < 1 - t := sub_pos.mpr ht'
  simp only [ENNReal.rpow_eq_pow]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.mul_rpow_of_nonneg _ _ ht.le,
    mul_mul_mul_comm]
  have h1 : r x ^ (1 - t) * r z ^ t ≤ r ((1 - t) • x + t • z) *
      ENNReal.ofReal (exp (-(t * (1 - t) * ‖x - z‖ ^ 2 / (2 * h)))) := by
    have hw0 (x : E) : 0 ≤ exp (T x) / Z := by positivity
    simp only [r, ← ENNReal.ofReal_mul (hp.2.1 _)]
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hp.2.1 _) (hw0 _)) hs.le,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hp.2.1 _) (hw0 _)) ht.le,
      ← ENNReal.ofReal_mul (by have := hp.2.1 x; have := hw0 x; positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (hp.2.1 _) (hw0 _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow (hp.2.1 x) (hw0 x), Real.mul_rpow (hp.2.1 z) (hw0 z), mul_mul_mul_comm,
      mul_assoc (p _)]
    refine mul_le_mul (hp.2.2 x z t ht ht') (le_of_eq ?_) (by
      have := Real.rpow_nonneg (hw0 x) (1 - t)
      have := Real.rpow_nonneg (hw0 z) t
      positivity) (hp.2.1 _)
    rw [div_rpow (exp_pos _).le hZ'.le, div_rpow (exp_pos _).le hZ'.le, div_mul_div_comm,
      ← rpow_add hZ', sub_add_cancel, rpow_one, ← exp_mul, ← exp_mul, ← exp_add,
      div_mul_eq_mul_div, ← exp_add]
    congr 2
    unfold T
    rw [tilt_interp]
    field_simp
    ring
  calc _ ≤ r ((1 - t) • x + t • z) *
        ENNReal.ofReal (exp (-(t * (1 - t) * ‖x - z‖ ^ 2 / (2 * h)))) *
          (u x ^ (1 - t) * v z ^ t) := mul_le_mul_left h1 _
    _ = r ((1 - t) • x + t • z) * (u x ^ (1 - t) * v z ^ t *
        ENNReal.ofReal (exp (-(t * (1 - t) * ‖x - z‖ ^ 2 / (2 * h))))) := by ring
    _ ≤ _ := mul_le_mul_right (H x z) _

/-- The Prékopa–Leindler inequality for the exponentials of a bounded continuous function, in terms
of its cumulant generating function. -/
private lemma cgf_interpolation {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : QuadraticPrekopaLeindler ν h)
    {X : E → ℝ} (hX : Continuous X) {B : ℝ} (hB : ∀ x, |X x| ≤ B) {t c s : ℝ} (ht : 0 < t)
    (ht' : t < 1) (H : ∀ x y, X x ≤ s * X ((1 - t) • x + t • y) + c +
      t * (1 - t) * ‖x - y‖ ^ 2 / (2 * h)) :
    (1 - t) * cgf X ν (1 / (1 - t)) ≤ c + cgf X ν s := by
  have hs : 0 < 1 - t := sub_pos.mpr ht'
  have hi (q : ℝ) : Integrable (fun x => exp (q * X x)) ν := by
    refine Integrable.of_bound (by fun_prop) (exp (|q| * B)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg q)
  have hm (q : ℝ) : ∫⁻ x, ENNReal.ofReal (exp (q * X x)) ∂ν = ENNReal.ofReal (mgf X ν q) :=
    (ofReal_integral_eq_lintegral_ofReal (hi q) (ae_of_all _ fun _ => (exp_pos _).le)).symm
  have hp (q : ℝ) : 0 < mgf X ν q := mgf_pos (hi q)
  have h1 := hν ht ht' (u := fun x => ENNReal.ofReal (exp (1 / (1 - t) * X x)))
    (v := fun _ => 1) (w := fun x => ENNReal.ofReal (exp c) * ENNReal.ofReal (exp (s * X x)))
    (by fun_prop) (by fun_prop) (by fun_prop) fun x y => by
      rw [ENNReal.one_rpow, mul_one, ENNReal.ofReal_rpow_of_pos (exp_pos _),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← exp_mul, ← exp_add, ← exp_add, exp_le_exp]
      have h2 : 1 / (1 - t) * X x * (1 - t) = X x := by field_simp
      rw [h2]
      linarith [H x y]
  rw [lintegral_const_mul _ (by fun_prop), hm, hm, lintegral_const, measure_univ, mul_one,
    ENNReal.one_rpow, mul_one, ENNReal.ofReal_rpow_of_pos (hp _),
    ← ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (exp_pos _).le (hp _).le)] at h1
  have h2 := log_le_log (rpow_pos_of_pos (hp _) _) h1
  rwa [log_rpow (hp _), log_mul (exp_pos _).ne' (hp _).ne', log_exp] at h2

/-- The integral of `u log u` minus `U log U`, where `U` is the integral of `u`. -/
private noncomputable def entropy (ν : Measure E) (u : E → ℝ) : ℝ :=
  (∫ x, u x * log (u x) ∂ν) - (∫ x, u x ∂ν) * log (∫ x, u x ∂ν)

/-- The derivative at `t = 0` of an inequality between cumulant generating functions of a bounded
continuous function `X` bounds the entropy of `exp X`. -/
private lemma entropy_of_cgf {ν : Measure E} [IsProbabilityMeasure ν] {X : E → ℝ}
    (hX : Continuous X)
    {B : ℝ} (hB : ∀ x, |X x| ≤ B) {c s : ℝ → ℝ} {c' s' : ℝ} (hc : HasDerivAt c c' 0)
    (hs : HasDerivAt s s' 0) (hc0 : c 0 = 0) (hs0 : s 0 = 1)
    (H : ∀ t, 0 < t → t < 1 → (1 - t) * cgf X ν (1 / (1 - t)) ≤ c t + cgf X ν (s t)) :
    entropy ν (fun x => exp (X x)) ≤ c' * (∫ x, exp (X x) ∂ν) + s' * ∫ x, exp (X x) * X x ∂ν := by
  have hi (q : ℝ) : Integrable (fun x => exp (q * X x)) ν := by
    refine Integrable.of_bound (by fun_prop) (exp (|q| * B)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg q)
  have hin (q : ℝ) : q ∈ interior (integrableExpSet X ν) :=
    mem_interior_iff_mem_nhds.mpr (Filter.Eventually.of_forall hi)
  have hp (q : ℝ) : 0 < mgf X ν q := mgf_pos (hi q)
  let D := (∫ x, X x * exp (1 * X x) ∂ν) / mgf X ν 1
  have hL : HasDerivAt (cgf X ν) D 1 := (hasDerivAt_mgf (hin 1)).log (hp 1).ne'
  have h1 : HasDerivAt (fun t : ℝ => 1 / (1 - t)) 1 0 := by
    refine (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div
      ((hasDerivAt_id' (0 : ℝ)).const_sub 1) (by norm_num))).congr_deriv ?_
    norm_num
  have hL1 : HasDerivAt (fun t : ℝ => cgf X ν (1 / (1 - t))) (D * 1) 0 :=
    HasDerivAt.comp (0 : ℝ) (h₂ := cgf X ν) (h := fun t : ℝ => 1 / (1 - t)) (by simpa using hL) h1
  have hL2 : HasDerivAt (fun t : ℝ => cgf X ν (s t)) (D * s') 0 :=
    HasDerivAt.comp (0 : ℝ) (h₂ := cgf X ν) (h := s) (by rw [hs0]; exact hL) hs
  have h2 := (hc.add hL2).sub (((hasDerivAt_id' (0 : ℝ)).const_sub 1).mul hL1)
  have h3 : 0 ≤ c' + D * s' - (-1 * cgf X ν (1 / (1 - 0)) + (1 - 0) * (D * 1)) := by
    refine ge_of_tendsto h2.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with t ht ht'
    have ht : 0 < t := ht
    refine smul_nonneg (inv_nonneg.mpr ht.le) ?_
    simp only [zero_add, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, hc0, hs0, sub_zero, div_one,
      one_mul, sub_self]
    exact sub_nonneg.mpr (H t ht ht')
  have hM : mgf X ν 1 = ∫ x, exp (X x) ∂ν := by simp [mgf]
  have hDe : D * mgf X ν 1 = ∫ x, exp (X x) * X x ∂ν := by
    unfold D
    rw [div_mul_cancel₀ _ (hp 1).ne']
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [one_mul, mul_comm])
  have h4 := mul_nonneg h3 (hp 1).le
  simp only [sub_zero, div_one, mul_one, one_mul] at h4
  unfold entropy
  simp only [log_exp]
  rw [← hDe, ← hM]
  change _ ≤ _
  have h5 : cgf X ν 1 = log (mgf X ν 1) := rfl
  rw [h5] at h4
  linarith

end MathlibExt.Probability.ThinShell

end

/-! ### Entropy and logarithmic slopes -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace ENNReal
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {h G k m : ℝ}
  {f g u : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma log_bdd (hu : Nice u) (hm : 0 < m) (hmu : ∀ x, m ≤ u x) :
    Continuous (fun x => log (u x)) ∧ ∃ B, ∀ x, |log (u x)| ≤ B := by
  obtain ⟨M, hM⟩ := hu.2.1
  refine ⟨hu.1.continuous.log fun x => (hm.trans_le (hmu x)).ne', |log m| + |log M|, fun x => ?_⟩
  have hx := hm.trans_le (hmu x)
  have h1 := log_le_log hm (hmu x)
  have h2 := log_le_log hx ((le_abs_self _).trans (hM x))
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (log m), abs_nonneg (log M)]
  · linarith [le_abs_self (log M), abs_nonneg (log m)]

private lemma log_grad (hu : Nice u) (hm : 0 < m) (hmu : ∀ x, m ≤ u x) (x : E) :
    HasFDerivAt (fun x => log (u x)) ((u x)⁻¹ • fderiv ℝ u x) x :=
  (hu.1.differentiable_one x).hasFDerivAt.log (hm.trans_le (hmu x)).ne'

/-- An inequality between the cumulants of `log u`, when `‖∇ u‖ ≤ G u` and `u` is bounded below by
a positive number. -/
private lemma cgf_slope {ν : Measure E} [IsProbabilityMeasure ν] (hν : QuadraticPrekopaLeindler ν h)
    (hh : 0 < h) (hu : Nice u) (hm : 0 < m) (hmu : ∀ x, m ≤ u x)
    (hg : ∀ x, ‖fderiv ℝ u x‖ ≤ G * u x) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (1 - t) * cgf (fun x => log (u x)) ν (1 / (1 - t)) ≤
      G ^ 2 * h / 2 * (t / (1 - t)) + cgf (fun x => log (u x)) ν 1 := by
  obtain ⟨hc, B, hB⟩ := log_bdd hu hm hmu
  have hpos (x) : 0 < u x := hm.trans_le (hmu x)
  have hL (x y : E) : log (u x) - log (u y) ≤ G * ‖x - y‖ := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (log_grad hu hm hmu z).hasFDerivWithinAt) (fun z _ => ?_) (mem_univ y)
      (mem_univ x)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hpos z).le, inv_mul_le_iff₀ (hpos z), mul_comm]
    exact hg z
  refine cgf_interpolation hν hc hB ht ht' fun x y => ?_
  have h2 := hL x ((1 - t) • x + t • y)
  have h3 : x - ((1 - t) • x + t • y) = t • (x - y) := by module
  rw [h3, norm_smul, Real.norm_of_nonneg ht.le] at h2
  have hs : 0 < 1 - t := sub_pos.mpr ht'
  have h4 : G * (t * ‖x - y‖) ≤ G ^ 2 * h / 2 * (t / (1 - t)) +
      t * (1 - t) * ‖x - y‖ ^ 2 / (2 * h) := by
    have h5 : G ^ 2 * h / 2 * (t / (1 - t)) + t * (1 - t) * ‖x - y‖ ^ 2 / (2 * h) -
        G * (t * ‖x - y‖) = t / (2 * h * (1 - t)) * (G * h - (1 - t) * ‖x - y‖) ^ 2 := by
      field_simp
      ring
    have h6 : 0 ≤ t / (2 * h * (1 - t)) * (G * h - (1 - t) * ‖x - y‖) ^ 2 := by positivity
    linarith
  linarith

/-- Under `QuadraticPrekopaLeindler ν h` (`h > 0`), if `u` is `Nice`, bounded below by `m > 0`,
and `‖∇ u‖ ≤ G u`, then the entropy of `u` is at most `h G² / 2` times its integral. -/
private lemma entropy_slope {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : QuadraticPrekopaLeindler ν h)
    (hh : 0 < h) (hu : Nice u) (hm : 0 < m) (hmu : ∀ x, m ≤ u x)
    (hg : ∀ x, ‖fderiv ℝ u x‖ ≤ G * u x) : entropy ν u ≤ h * G ^ 2 / 2 * ∫ x, u x ∂ν := by
  obtain ⟨hc, B, hB⟩ := log_bdd hu hm hmu
  have hpos (x) : 0 < u x := hm.trans_le (hmu x)
  have h1 := entropy_of_cgf (ν := ν) hc hB (c := fun t => G ^ 2 * h / 2 * (t / (1 - t)))
    (s := fun _ => 1) (c' := G ^ 2 * h / 2) (s' := 0) ?_ (hasDerivAt_const _ _) (by simp) rfl
    fun t ht ht' => cgf_slope hν hh hu hm hmu hg ht ht'
  · simp only [exp_log (hpos _), zero_mul, add_zero] at h1
    exact h1.trans (le_of_eq (by ring))
  · refine (((hasDerivAt_id' (0 : ℝ)).div ((hasDerivAt_id' (0 : ℝ)).const_sub 1)
      (by norm_num)).const_mul (G ^ 2 * h / 2)).congr_deriv ?_
    norm_num

/-- Under `QuadraticPrekopaLeindler ν h` (`h > 0`), if `u` is `Nice`, bounded below by `m > 0`,
and `‖∇ u‖ ≤ G u`, then the integral of `u²` is at most `exp (G² h)` times `(∫ u)²`. -/
private lemma sq_slope {ν : Measure E} [IsProbabilityMeasure ν] (hν : QuadraticPrekopaLeindler ν h)
    (hh : 0 < h) (hu : Nice u) (hm : 0 < m) (hmu : ∀ x, m ≤ u x)
    (hg : ∀ x, ‖fderiv ℝ u x‖ ≤ G * u x) :
    ∫ x, u x ^ 2 ∂ν ≤ exp (G ^ 2 * h) * (∫ x, u x ∂ν) ^ 2 := by
  have hpos (x) : 0 < u x := hm.trans_le (hmu x)
  have h1 := cgf_slope hν hh hu hm hmu hg (t := 1 / 2) (by norm_num) (by norm_num)
  have e2 : mgf (fun x => log (u x)) ν 2 = ∫ x, u x ^ 2 ∂ν := by
    unfold mgf
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [two_mul, exp_add, exp_log (hpos x), sq]
  have e1 : mgf (fun x => log (u x)) ν 1 = ∫ x, u x ∂ν := by
    unfold mgf
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [one_mul, exp_log (hpos x)]
  have hU : 0 < ∫ x, u x ∂ν := by
    have := integral_mono (integrable_const m) (hu.bc.integrable ν) hmu
    simp only [integral_const, probReal_univ, one_smul] at this
    exact hm.trans_le this
  have hU2 : 0 < ∫ x, u x ^ 2 ∂ν := by
    have := integral_mono (μ := ν) (integrable_const (m ^ 2)) (hu.bc.sq.integrable ν)
      fun x => pow_le_pow_left₀ hm.le (hmu x) 2
    simp only [integral_const, probReal_univ, one_smul] at this
    exact (pow_pos hm 2).trans_le this
  norm_num at h1
  rw [cgf, cgf, e1, e2] at h1
  rw [← log_le_log_iff hU2 (by positivity), log_mul (exp_pos _).ne' (by positivity), log_exp,
    log_pow]
  push_cast
  linarith

/-- Under `QuadraticPrekopaLeindler ν h` (`h > 0`), if `u` is `Nice` with values in `[m, 1 / 2]`
(`m > 0`) and `‖∇ u‖² ≤ k u² log (1 / u)` (`k > 0`), then `entropy ν u ≤ h k / 2 * ∫ u log(1/u)`.
-/
private lemma entropy_logGrad {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : QuadraticPrekopaLeindler ν h)
    (hh : 0 < h) (hu : Nice u) (hm : 0 < m) (hmu : ∀ x, m ≤ u x) (hu2 : ∀ x, u x ≤ 1 / 2)
    (hk : 0 < k) (hg : ∀ x, ‖fderiv ℝ u x‖ ^ 2 ≤ k * (u x ^ 2 * -log (u x))) :
    entropy ν u ≤ h * k / 2 * ∫ x, u x * -log (u x) ∂ν := by
  obtain ⟨hc, B, hB⟩ := log_bdd hu hm hmu
  have hpos (x) : 0 < u x := hm.trans_le (hmu x)
  have hl (x) : 0 < -log (u x) := neg_pos.mpr (log_neg (hpos x) ((hu2 x).trans_lt (by norm_num)))
  let κ := √k / 2
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ2 : κ ^ 2 = k / 4 := by unfold κ; rw [div_pow, sq_sqrt hk.le]; norm_num
  let ζ (x : E) := √(-log (u x))
  have hζ (x) : ζ x ^ 2 = -log (u x) := sq_sqrt (hl x).le
  have hζ0 (x) : 0 < ζ x := sqrt_pos.mpr (hl x)
  have hL (x y : E) : ζ x - ζ y ≤ κ * ‖x - y‖ := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => ((log_grad hu hm hmu z).neg.sqrt (hl z).ne').hasFDerivWithinAt)
      (fun z _ => ?_) (mem_univ y) (mem_univ x)
    have h1 : ‖fderiv ℝ u z‖ ≤ √k * (u z * ζ z) := by
      refine le_of_sq_le_sq ((hg z).trans (le_of_eq ?_))
        (mul_nonneg (sqrt_nonneg _) (mul_nonneg (hpos z).le (hζ0 z).le))
      rw [mul_pow, mul_pow, sq_sqrt hk.le, hζ]
    rw [norm_smul, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg (hpos z).le,
      Real.norm_of_nonneg (by positivity)]
    change 1 / (2 * ζ z) * ((u z)⁻¹ * ‖fderiv ℝ u z‖) ≤ √k / 2
    have := hpos z
    have := hζ0 z
    field_simp
    linarith
  have h1 := entropy_of_cgf (ν := ν) hc hB (c := fun _ => 0)
    (s := fun t => (1 + 2 * h * κ ^ 2 * (t / (1 - t)))⁻¹) (c' := 0) (s' := -(2 * h * κ ^ 2))
    (hasDerivAt_const _ _) ?_ rfl (by simp)
    fun t ht ht' => cgf_interpolation hν hc hB ht ht' fun x y => ?_
  · simp only [exp_log (hpos _), zero_mul, zero_add] at h1
    refine h1.trans (le_of_eq ?_)
    simp_rw [mul_neg]
    rw [integral_neg, hκ2]
    ring
  · have h2 : HasDerivAt (fun t : ℝ => t / (1 - t)) 1 0 := by
      refine ((hasDerivAt_id' (0 : ℝ)).div ((hasDerivAt_id' (0 : ℝ)).const_sub 1)
        (by norm_num)).congr_deriv ?_
      norm_num
    refine (((h2.const_mul (2 * h * κ ^ 2)).const_add 1).inv (by norm_num)).congr_deriv ?_
    norm_num
  · have hs : 0 < 1 - t := sub_pos.mpr ht'
    let z := (1 - t) • x + t • y
    let r := ‖x - y‖
    let η := 2 * h * κ ^ 2 * (t / (1 - t))
    have hη : 0 < η := by unfold η; positivity
    have h2 : ζ z ≤ ζ x + κ * (t * r) := by
      have := hL z x
      have h3 : z - x = t • (y - x) := by unfold z; module
      rw [h3, norm_smul, Real.norm_of_nonneg ht.le, norm_sub_rev] at this
      linarith
    have h3 : ζ z ^ 2 ≤ (ζ x + κ * (t * r)) ^ 2 := pow_le_pow_left₀ (hζ0 z).le h2 2
    have h4 : (ζ x + κ * (t * r)) ^ 2 ≤ (1 + η) * (ζ x ^ 2 + t * (1 - t) * r ^ 2 / (2 * h)) := by
      have h5 : (1 + η) * (ζ x ^ 2 + t * (1 - t) * r ^ 2 / (2 * h)) - (ζ x + κ * (t * r)) ^ 2 =
          η * (ζ x - (1 - t) * r / (2 * h * κ)) ^ 2 := by
        unfold η
        field_simp
        ring
      have h6 : 0 ≤ η * (ζ x - (1 - t) * r / (2 * h * κ)) ^ 2 := by positivity
      linarith
    have h7 := h3.trans h4
    have h8 : (1 + η)⁻¹ * ζ z ^ 2 ≤ ζ x ^ 2 + t * (1 - t) * r ^ 2 / (2 * h) :=
      (inv_mul_le_iff₀ (by positivity)).mpr h7
    rw [hζ, hζ] at h8
    change log (u x) ≤ (1 + η)⁻¹ * log (u z) + 0 + t * (1 - t) * r ^ 2 / (2 * h)
    linarith

/-- Under a posterior law with noise `h`, the centred linear function `⟪v, ·⟫` is subgaussian with
variance parameter `h ‖v‖²`. The bound is stated for positive arguments. -/
private lemma linear_mgf (hμ : Prior μ) (hh : 0 < h) (y v : E) {s : ℝ} (hs : 0 < s) :
    log (∫ x, exp (s * (⟪v, x⟫ - ∫ z, ⟪v, z⟫ ∂posterior μ h y)) ∂posterior μ h y) ≤
      h * ‖v‖ ^ 2 * s ^ 2 / 2 := by
  have hp := hμ.prob hh y
  obtain ⟨hv2, he⟩ := linear_mem hμ hh y v
  set ν := posterior μ h y with hν
  set a := ∫ z, ⟪v, z⟫ ∂ν
  let X (x : E) := ⟪v, x⟫ - a
  have hi (q : ℝ) : Integrable (fun x => exp (q * X x)) ν := by
    refine ((he q).mul_const (exp (-(q * a)))).congr (ae_of_all _ fun x => ?_)
    simp only [X]
    rw [← exp_add]
    ring_nf
  have hin (q : ℝ) : q ∈ interior (integrableExpSet X ν) :=
    mem_interior_iff_mem_nhds.mpr (Filter.Eventually.of_forall hi)
  have h0 : ν[X] = 0 := by
    simp only [X]
    rw [integral_sub (hv2.integrable one_le_two) (integrable_const _)]
    simp [a]
  obtain ⟨q, -, hq⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul hs h0 fun q _ => hin q
  rw [← variance_tilted_mul (hin q)] at hq
  have ht : ν.tilted (fun x => q * X x) = posterior μ h (y + (h * q) • v) := by
    have h1 : (fun x => q * X x) = fun x => (q * ⟪v, x⟫) + (-(q * a)) := by
      funext x
      simp only [X]
      ring
    have h2 : (fun x => shellTilt (h⁻¹ • y) h⁻¹ x + q * ⟪v, x⟫) =
        shellTilt (h⁻¹ • (y + (h * q) • v)) h⁻¹ := by
      funext x
      simp only [shellTilt, inner_smul_left, inner_add_left, conj_trivial]
      field_simp
      ring
    have h3 : ν.tilted (fun x => q * ⟪v, x⟫) = posterior μ h (y + (h * q) • v) := by
      rw [hν, posterior, tilted_tilted (hμ.integrable_tilt hh _), posterior, ← h2]
      rfl
    rw [← h3, h1]
    simp only [Measure.tilted, exp_add, integral_mul_const]
    congr 1
    funext x
    rw [mul_div_mul_right _ _ (exp_pos _).ne']
  have hp' := hμ.prob hh (y + (h * q) • v)
  obtain ⟨h4, h5⟩ := linear_mem hμ hh (y + (h * q) • v) v
  have h6 : Var[X; ν.tilted (fun x => q * X x)] ≤ h * ‖v‖ ^ 2 := by
    rw [ht, show X = fun x => ⟪v, x⟫ - a from rfl, variance_sub_const h4.aestronglyMeasurable]
    exact linear_variance (hμ.midpoint h _) hh v h4 h5
  change cgf X ν s ≤ _
  rw [hq]
  have := mul_le_mul_of_nonneg_right h6 (sq_nonneg s)
  linarith

/-- The Gibbs variational inequality for a bounded continuous function `u` that is bounded below by
a positive number. -/
private lemma gibbs {ν : Measure E} [IsProbabilityMeasure ν] (hu : BddCont u) (hm : 0 < m)
    (hmu : ∀ x, m ≤ u x) {ψ : E → ℝ} (hψ : Integrable (fun x => u x * ψ x) ν)
    (he : Integrable (fun x => exp (ψ x)) ν) (hl : Integrable (fun x => u x * log (u x)) ν) :
    ∫ x, u x * ψ x ∂ν ≤ entropy ν u + (∫ x, u x ∂ν) * log (∫ x, exp (ψ x) ∂ν) := by
  have hpos (x) : 0 < u x := hm.trans_le (hmu x)
  have hui := hu.integrable ν
  have hU : 0 < ∫ x, u x ∂ν := by
    have := integral_mono (integrable_const m) hui hmu
    simp only [integral_const, probReal_univ, one_smul] at this
    exact hm.trans_le this
  have hZ : 0 < ∫ x, exp (ψ x) ∂ν := integral_exp_pos he
  set U := ∫ x, u x ∂ν
  set Z := ∫ x, exp (ψ x) ∂ν
  have hx (x : E) : u x * ψ x - u x * log Z + u x * log U - u x * log (u x) + u x ≤
      U / Z * exp (ψ x) := by
    have h1 := add_one_le_exp (ψ x - log Z + log U - log (u x))
    have h2 := mul_le_mul_of_nonneg_left h1 (hpos x).le
    have h3 : u x * exp (ψ x - log Z + log U - log (u x)) = U / Z * exp (ψ x) := by
      rw [exp_sub, exp_add, exp_sub, exp_log hZ, exp_log hU, exp_log (hpos x)]
      have := hpos x
      field_simp
    rw [h3] at h2
    linarith
  have i1 : Integrable (fun x => u x * ψ x - u x * log Z) ν := hψ.sub (hui.mul_const _)
  have i2 : Integrable (fun x => u x * ψ x - u x * log Z + u x * log U) ν :=
    i1.add (hui.mul_const _)
  have i3 : Integrable (fun x => u x * ψ x - u x * log Z + u x * log U - u x * log (u x)) ν :=
    i2.sub hl
  have i4 : Integrable (fun x => u x * ψ x - u x * log Z + u x * log U - u x * log (u x) +
      u x) ν := i3.add hui
  have h4 := integral_mono i4 (he.const_mul (U / Z)) hx
  rw [integral_add i3 hui, integral_sub i2 hl, integral_add i1 (hui.mul_const _),
    integral_sub hψ (hui.mul_const _), integral_mul_const, integral_mul_const,
    integral_const_mul, div_mul_cancel₀ _ hZ.ne'] at h4
  unfold entropy
  linarith

private lemma ulog_bc (hu : BddCont u) (hm : 0 < m) (hmu : ∀ x, m ≤ u x) :
    BddCont (fun x => u x * log (u x)) := by
  obtain ⟨hc, M, hM⟩ := hu
  have hpos (x) : 0 < u x := hm.trans_le (hmu x)
  refine ⟨hc.mul (hc.log fun x => (hpos x).ne'), M * (|log m| + |log M|), fun x => ?_⟩
  have h1 := log_le_log hm (hmu x)
  have h2 := log_le_log (hpos x) ((le_abs_self _).trans (hM x))
  rw [norm_mul]
  refine mul_le_mul (hM x) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hM x))
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (log m), abs_nonneg (log M)]
  · linarith [le_abs_self (log M), abs_nonneg (log m)]

/-- The squared derivative norm of the posterior average `U` of `u`, times `h`, is at most `2 U`
times the entropy of `u` under the posterior law, when `u` is bounded, continuous and bounded below
by a positive number. -/
private lemma grad_entropy (hμ : Prior μ) (hh : 0 < h) (hu : BddCont u) (hm : 0 < m)
    (hmu : ∀ x, m ≤ u x) (y : E) :
    h * ‖fderiv ℝ (avg μ h u) y‖ ^ 2 ≤ 2 * avg μ h u y * entropy (posterior μ h y) u := by
  have hp := hμ.prob hh y
  let ν := posterior μ h y
  let U := avg μ h u y
  have hU : 0 < U := by
    have := avg_mono hμ hh (f := fun _ => m) ⟨continuous_const, |m|, fun _ => le_rfl⟩ hu hmu y
    rw [avg_const hμ hh] at this
    exact hm.trans_le this
  let v := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (avg μ h u) y)
  have hv : ‖v‖ = ‖fderiv ℝ (avg μ h u) y‖ := LinearIsometryEquiv.norm_map _ _
  have hv2 : fderiv ℝ (avg μ h u) y v = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, InnerProductSpace.toDual_symm_apply]
  have hcov := (avg_grad hμ hh hu).2.1 y v
  rw [hv2] at hcov
  obtain ⟨hl2, he⟩ := linear_mem hμ hh y v
  have hli : Integrable (fun x => ⟪v, x⟫) ν := hl2.integrable one_le_two
  let a := ∫ z, ⟪v, z⟫ ∂ν
  let s := U⁻¹
  have hs : 0 < s := inv_pos.mpr hU
  have hul : Integrable (fun x => u x * ⟪v, x⟫) ν := by
    obtain ⟨M, hM⟩ := hu.2
    exact hli.bdd_mul hu.1.aestronglyMeasurable (ae_of_all _ hM)
  have h1 := gibbs (ν := ν) hu hm hmu (ψ := fun x => s * (⟪v, x⟫ - a)) ?_ ?_
    ((ulog_bc hu hm hmu).integrable _)
  · have h2 := linear_mgf hμ hh y v hs
    have h3 : ∫ x, u x * (s * (⟪v, x⟫ - a)) ∂ν = s * (h * ‖v‖ ^ 2) := by
      rw [hcov, covariance_eq_sub (hu.memLp _) hl2]
      have h4 : ∀ x, u x * (s * (⟪v, x⟫ - a)) = s * (u x * ⟪v, x⟫) - s * a * u x := fun x => by ring
      simp_rw [h4]
      rw [integral_sub (hul.const_mul _) ((hu.integrable _).const_mul _), integral_const_mul,
        integral_const_mul]
      simp only [Pi.mul_apply, a, ν]
      ring
    rw [h3] at h1
    have h5 := mul_le_mul_of_nonneg_left h2 hU.le
    change s * (h * ‖v‖ ^ 2) ≤ entropy ν u + U * _ at h1
    have h6 := h1.trans (add_le_add_right h5 _)
    have h7 := mul_le_mul_of_nonneg_left h6 hU.le
    have h8 : U * s = 1 := mul_inv_cancel₀ hU.ne'
    have e1 : U * (s * (h * ‖v‖ ^ 2)) = h * ‖v‖ ^ 2 := by rw [← mul_assoc, h8, one_mul]
    have e2 : U * (entropy ν u + U * (h * ‖v‖ ^ 2 * s ^ 2 / 2)) =
        U * entropy ν u + (U * s) ^ 2 * (h * ‖v‖ ^ 2) / 2 := by ring
    rw [e1, e2, h8, one_pow, one_mul] at h7
    rw [← hv]
    change _ ≤ 2 * U * entropy ν u
    linarith
  · have h4 : ∀ x, u x * (s * (⟪v, x⟫ - a)) = s * (u x * ⟪v, x⟫) - s * a * u x := fun x => by ring
    simp_rw [h4]
    exact (hul.const_mul _).sub ((hu.integrable _).const_mul _)
  · refine ((he s).mul_const (exp (-(s * a)))).congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← exp_add]
    ring_nf

end MathlibExt.Probability.ThinShell

end

/-! ### Slopes of averages -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace ENNReal
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {h G k m M : ℝ}
  {f g u : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma avg_ge (hμ : Prior μ) (hh : 0 < h) (hu : BddCont u) (hmu : ∀ x, m ≤ u x) (y : E) :
    m ≤ avg μ h u y := by
  have := avg_mono hμ hh (f := fun _ => m) ⟨continuous_const, |m|, fun _ => le_rfl⟩ hu hmu y
  rwa [avg_const hμ hh] at this

private lemma avg_le (hμ : Prior μ) (hh : 0 < h) (hu : BddCont u) (hmu : ∀ x, u x ≤ M) (y : E) :
    avg μ h u y ≤ M := by
  have := avg_mono hμ hh (g := fun _ => M) hu ⟨continuous_const, |M|, fun _ => le_rfl⟩ hmu y
  rwa [avg_const hμ hh] at this

/-- The bound `‖∇ u‖ ≤ G u` passes to posterior averages, when `u` is bounded below by a positive
number. -/
private lemma slope_avg (hμ : Prior μ) (hh : 0 < h) (hu : Nice u) (hm : 0 < m) (hmu : ∀ x, m ≤ u x)
    (hG : 0 ≤ G) (hg : ∀ x, ‖fderiv ℝ u x‖ ≤ G * u x) (y : E) :
    ‖fderiv ℝ (avg μ h u) y‖ ≤ G * avg μ h u y := by
  have hp := hμ.prob hh y
  have hU : 0 < avg μ h u y := hm.trans_le (avg_ge hμ hh hu.bc hmu y)
  have h1 := grad_entropy hμ hh hu.bc hm hmu y
  have h2 := entropy_slope (posterior_quadraticPL hμ hh y) hh hu hm hmu hg
  change _ ≤ h * G ^ 2 / 2 * avg μ h u y at h2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine le_of_sq_le_sq ?_ (by positivity)
  refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hh
  ring

/-- The function `u` is bounded and `C¹` with bounded derivative, takes values in `[m, 1 / 2]`, and
satisfies `‖∇ u‖² ≤ k u² log (1 / u)`. -/
private structure LogGrad (m k : ℝ) (u : E → ℝ) : Prop where
  nice : Nice u
  lower : ∀ x, m ≤ u x
  upper : ∀ x, u x ≤ 1 / 2
  grad : ∀ x, ‖fderiv ℝ u x‖ ^ 2 ≤ k * (u x ^ 2 * -log (u x))

private lemma entropy_nonneg {ν : Measure E} [IsProbabilityMeasure ν] (hu : BddCont u) (hm : 0 < m)
    (hmu : ∀ x, m ≤ u x) : 0 ≤ entropy ν u := by
  have h1 := gibbs (ν := ν) hu hm hmu (ψ := fun _ => 0) (by simp) (by simp)
    ((ulog_bc hu hm hmu).integrable _)
  simpa using h1

private lemma logGrad_avg (hμ : Prior μ) (hh : 0 < h) (hm : 0 < m) (hk : 0 < k)
    (hu : LogGrad m k u) :
    LogGrad m k (avg μ h u) := by
  have hb := hu.nice.bc
  refine ⟨avg_nice hμ hh hb, avg_ge hμ hh hb hu.lower, avg_le hμ hh hb hu.upper, fun y => ?_⟩
  have hp := hμ.prob hh y
  let ν := posterior μ h y
  set U := avg μ h u y with hUd
  have hU : 0 < U := hm.trans_le (avg_ge hμ hh hb hu.lower y)
  have h1 := grad_entropy hμ hh hb hm hu.lower y
  have h2 := entropy_logGrad (posterior_quadraticPL hμ hh y) hh hu.nice hm hu.lower hu.upper hk
      hu.grad
  have h0 := entropy_nonneg (ν := ν) hb hm hu.lower
  have h3 : ∫ x, u x * -log (u x) ∂ν = -entropy ν u - U * log U := by
    simp_rw [mul_neg]
    rw [integral_neg, entropy]
    change -_ = -(_ - U * log U) - _
    ring
  rw [h3] at h2
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * U))
  refine le_of_mul_le_mul_left (h4.trans ?_) hh
  have h5 : 0 ≤ h * k * U * entropy ν u := by positivity
  linarith

/-- Gaussian averaging with noise `h` improves the constant `k` in the bound
`‖∇ u‖² ≤ k u² log (1 / u)` to `k / (1 + k h / 2)`. -/
private lemma logGrad_gaussian (hh : 0 < h) (hm : 0 < m) (hk : 0 < k) (hu : LogGrad m k u) :
    LogGrad m (k / (1 + k * h / 2)) (avg volume h u) := by
  have hb := hu.nice.bc
  have hV := prior_volume (n := n)
  refine ⟨avg_nice hV hh hb, avg_ge hV hh hb hu.lower, avg_le hV hh hb hu.upper, fun y => ?_⟩
  have hp := hV.prob hh y
  let ν := posterior volume h y
  set U := avg volume h u y with hUd
  have hU : 0 < U := hm.trans_le (avg_ge hV hh hb hu.lower y)
  have h1 := grad_entropy hV hh hb hm hu.lower y
  have hpos (x) : 0 < u x := hm.trans_le (hu.lower x)
  have h3 : ∫ x, u x * -log (u x) ∂ν = -entropy ν u - U * log U := by
    simp_rw [mul_neg]
    rw [integral_neg, entropy]
    change -_ = -(_ - U * log U) - _
    ring
  let D := ‖fderiv ℝ (avg volume h u) y‖
  have hD : 0 ≤ D := norm_nonneg _
  -- the slope of the average
  let a := avg volume h (fun x => ‖fderiv ℝ u x‖) y
  have hbc : BddCont (fun x => ‖fderiv ℝ u x‖) := by
    obtain ⟨L, hL⟩ := hu.nice.2.2
    exact ⟨(hu.nice.1.continuous_fderiv one_ne_zero).norm, L, fun x =>
      (norm_norm _).trans_le (hL x)⟩
  have hDa : D ≤ a := by
    refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
      fun v => ?_
    rw [fderiv_avg_volume hh hu.nice]
    refine (norm_integral_le_integral_norm _).trans ?_
    change _ ≤ (∫ x, ‖fderiv ℝ u x‖ ∂ν) * ‖v‖
    rw [← integral_mul_const]
    exact integral_mono ((hu.nice.dir v).integrable _).norm ((hbc.integrable _).mul_const _)
      fun x => (fderiv ℝ u x).le_opNorm v
  have hent : BddCont (fun x => u x * -log (u x)) := by
    simpa only [mul_neg] using (ulog_bc hb hm hu.lower).neg
  have h5 : D ^ 2 ≤ k * U * (-entropy ν u - U * log U) := by
    let t := D / U
    have ht : 0 ≤ t := by positivity
    have h6 (x : E) : 2 * t * ‖fderiv ℝ u x‖ ≤ k * (u x * -log (u x)) + t ^ 2 * u x := by
      have h7 := hu.grad x
      have h8 := hpos x
      refine le_of_mul_le_mul_right ?_ h8
      nlinarith [sq_nonneg (‖fderiv ℝ u x‖ - t * u x)]
    have h9 := integral_mono (μ := ν) ((hbc.const_mul (2 * t)).integrable _)
      (((hent.const_mul k).add (hb.const_mul (t ^ 2))).integrable _) h6
    rw [integral_const_mul, integral_add ((hent.integrable _).const_mul k)
      ((hb.integrable _).const_mul (t ^ 2)), integral_const_mul, integral_const_mul, h3] at h9
    change 2 * t * a ≤ k * _ + t ^ 2 * U at h9
    have h10 := (mul_le_mul_of_nonneg_left hDa (by positivity : 0 ≤ 2 * t)).trans h9
    have h11 : t * U = D := div_mul_cancel₀ _ hU.ne'
    have h12 := mul_le_mul_of_nonneg_right h10 hU.le
    have e1 : 2 * t * D * U = 2 * D ^ 2 := by rw [mul_right_comm, mul_assoc 2 t U, h11]; ring
    have e2 : (k * (-entropy ν u - U * log U) + t ^ 2 * U) * U =
        k * U * (-entropy ν u - U * log U) + D ^ 2 := by
      rw [add_mul, ← h11]
      ring
    rw [e1, e2] at h12
    linarith
  change h * D ^ 2 ≤ 2 * U * entropy ν u at h1
  change D ^ 2 ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h6 := mul_le_mul_of_nonneg_left h1 hk.le
  linarith

/-- The Gaussian average of a bounded continuous function with values in `[m, 1 / 2]`, where
`m > 0`, satisfies `‖∇ u‖² ≤ (2 / h) u² log (1 / u)`. -/
private lemma logGrad_first (hh : 0 < h) (hm : 0 < m) (hb : BddCont u) (hl : ∀ x, m ≤ u x)
    (hr : ∀ x, u x ≤ 1 / 2) : LogGrad m (2 / h) (avg volume h u) := by
  have hV := prior_volume (n := n)
  refine ⟨avg_nice hV hh hb, avg_ge hV hh hb hl, avg_le hV hh hb hr, fun y => ?_⟩
  have hp := hV.prob hh y
  let ν := posterior volume h y
  set U := avg volume h u y with hUd
  have hU : 0 < U := hm.trans_le (avg_ge hV hh hb hl y)
  have h1 := grad_entropy hV hh hb hm hl y
  have h2 : ∫ x, u x * log (u x) ∂ν ≤ 0 := integral_nonpos fun x =>
    mul_nonpos_of_nonneg_of_nonpos (hm.trans_le (hl x)).le
      (log_nonpos (hm.trans_le (hl x)).le ((hr x).trans (by norm_num)))
  have h3 : entropy ν u ≤ -(U * log U) := by
    unfold entropy
    change _ - U * log U ≤ _
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hh]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * U)
  linarith

private lemma step_bc (hμ : Prior μ) (hh : 0 < h) (hu : BddCont u) (j : ℕ) :
    BddCont ((step μ h)^[j] u) := by
  induction j with
  | zero => exact hu
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact avg_bc prior_volume hh (avg_bc hμ hh ih)

/-- After `j + 1` averaging steps with noise `h`, a bounded continuous function with values in
`[m, 1 / 2]`, where `m > 0`, satisfies `‖∇ u‖² ≤ (2 / ((j + 1) h)) u² log (1 / u)`. -/
private lemma logGrad_iter (hμ : Prior μ) (hh : 0 < h) (hm : 0 < m) (hb : BddCont u)
    (hl : ∀ x, m ≤ u x)
    (hr : ∀ x, u x ≤ 1 / 2) (j : ℕ) :
    LogGrad m (2 / ((j + 1 : ℕ) * h)) ((step μ h)^[j + 1] u) := by
  induction j with
  | zero =>
    simp only [zero_add, Nat.cast_one, one_mul, Function.iterate_one]
    exact logGrad_first hh hm (avg_bc hμ hh hb) (avg_ge hμ hh hb hl) (avg_le hμ hh hb hr)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h1 := logGrad_gaussian hh hm (by positivity) (logGrad_avg hμ hh hm (by positivity) ih)
    have h2 : 2 / ((j + 1 : ℕ) * h) / (1 + 2 / ((j + 1 : ℕ) * h) * h / 2) =
        2 / ((j + 1 + 1 : ℕ) * h) := by
      push_cast
      field_simp
    rwa [h2] at h1

end MathlibExt.Probability.ThinShell

end

/-! ### Averaging moves little mass -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace ENNReal
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {h G m M v K ε : ℝ}
  {f g u w : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The function `u` is bounded and `C¹` with bounded derivative, is bounded below by `m > 0`, and
satisfies `‖∇ u‖ ≤ G u`. -/
private structure LogSlope (G m : ℝ) (u : E → ℝ) : Prop where
  nice : Nice u
  pos : 0 < m
  lower : ∀ x, m ≤ u x
  grad : ∀ x, ‖fderiv ℝ u x‖ ≤ G * u x

private lemma LogSlope.up (hu : LogSlope G m u) (x : E) : 0 < u x := hu.pos.trans_le (hu.lower x)

private lemma LogSlope.avg (hu : LogSlope G m u) (hμ : Prior μ) (hh : 0 < h) (hG : 0 ≤ G) :
    LogSlope G m (avg μ h u) :=
  ⟨avg_nice hμ hh hu.nice.bc, hu.pos, avg_ge hμ hh hu.nice.bc hu.lower,
    slope_avg hμ hh hu.nice hu.pos hu.lower hG hu.grad⟩

/-- The function `v a / (a + v)` of `a`, which for positive `a` and `v` is at most `min a v`. -/
private noncomputable def softMin (v a : ℝ) : ℝ := v * a / (a + v)

private lemma softMin_pos (hv : 0 < v) {a : ℝ} (ha : 0 < a) : 0 < softMin v a :=
    by unfold softMin; positivity

private lemma softMin_le (hv : 0 < v) {a : ℝ} (ha : 0 < a) : softMin v a ≤ a := by
  unfold softMin
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg a]

private lemma softMin_le' (hv : 0 < v) {a : ℝ} (ha : 0 < a) : softMin v a ≤ v := by
  unfold softMin
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg v]

private lemma softMin_ge (hv : 0 < v) {a : ℝ} (ha : 0 < a) : a - a ^ 2 / v ≤ softMin v a := by
  unfold softMin
  rw [sub_le_iff_le_add, ← sub_nonneg]
  have : v * a / (a + v) + a ^ 2 / v - a = a ^ 3 / (v * (a + v)) := by
    field_simp
    ring
  rw [this]
  positivity

/-- For positive arguments `softMin v` lies below its tangents, with an error at most quadratic. -/
private lemma softMin_tangent (hv : 0 < v) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    softMin v b ≤ softMin v a - (v / (b + v)) ^ 2 * (a - b) + v / (b + v) ^ 2 * (a - b) ^ 2 ∧
      softMin v a - (v / (b + v)) ^ 2 * (a - b) ≤ softMin v b := by
  have h1 : softMin v b - (softMin v a - (v / (b + v)) ^ 2 * (a - b)) =
      v ^ 2 * (a - b) ^ 2 / ((a + v) * (b + v) ^ 2) := by
    unfold softMin
    field_simp
    ring
  have h2 : v ^ 2 * (a - b) ^ 2 / ((a + v) * (b + v) ^ 2) ≤ v / (b + v) ^ 2 * (a - b) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 0 ≤ a * v * ((a - b) ^ 2 * (b + v) ^ 2) := by positivity
    nlinarith
  have h4 : 0 ≤ v ^ 2 * (a - b) ^ 2 / ((a + v) * (b + v) ^ 2) := by positivity
  constructor <;> linarith

private lemma softMin_slope (hu : LogSlope G m u) (hv : 0 < v) :
    LogSlope G (softMin v m) (fun x => softMin v (u x)) ∧ ∀ x,
        ‖fderiv ℝ (fun x => softMin v (u x)) x‖ ≤
      (v / (u x + v)) ^ 2 * ‖fderiv ℝ u x‖ := by
  have hd (x : E) : HasFDerivAt (fun x => softMin v (u x))
      ((v / (u x + v)) ^ 2 • fderiv ℝ u x) x := by
    have h1 := (hu.nice.1.differentiable_one x).hasFDerivAt
    have h2 := hu.up x
    have h3 : HasDerivAt (softMin v) ((v / (u x + v)) ^ 2) (u x) := by
      refine (((hasDerivAt_id' (u x)).const_mul v).div ((hasDerivAt_id' (u x)).add_const v)
        (by positivity)).congr_deriv ?_
      field_simp
      ring
    exact h3.comp_hasFDerivAt x h1
  have hn (x : E) : ‖fderiv ℝ (fun x => softMin v (u x)) x‖ ≤
      (v / (u x + v)) ^ 2 * ‖fderiv ℝ u x‖ := by
    rw [(hd x).fderiv, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hle (x : E) : (v / (u x + v)) ^ 2 ≤ 1 := by
    have := hu.up x
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  obtain ⟨L, hL⟩ := hu.nice.2.2
  have hc := hu.nice.1.continuous
  refine ⟨⟨⟨?_, ⟨v, fun x => ?_⟩, L, fun x => ?_⟩, softMin_pos hv hu.pos, fun x => ?_, fun x => ?_⟩,
      hn⟩
  · exact (contDiff_const.mul hu.nice.1).div (hu.nice.1.add contDiff_const)
      fun x => by have := hu.up x; positivity
  · rw [Real.norm_of_nonneg (softMin_pos hv (hu.up x)).le]
    exact softMin_le' hv (hu.up x)
  · exact (hn x).trans ((mul_le_of_le_one_left (norm_nonneg _) (hle x)).trans (hL x))
  · have h1 := (softMin_tangent hv hu.pos (hu.up x)).2
    have h2 : (v / (u x + v)) ^ 2 * (m - u x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (hu.lower x))
    linarith
  · have h1 := hu.up x
    refine (hn x).trans ((mul_le_mul_of_nonneg_left (hu.grad x) (sq_nonneg _)).trans ?_)
    have h2 : G * softMin v (u x) = v / (u x + v) * (G * u x) := by unfold softMin; ring
    rw [h2, sq, mul_assoc]
    refine mul_le_of_le_one_left ?_ (div_le_one_of_le₀ (by linarith) (by positivity))
    have := (norm_nonneg _).trans (hu.grad x)
    positivity

/-- The posterior average of `softMin v ∘ u` is at most `softMin v` of the posterior average of
`u`, with a difference at most `2 / v` times the square of the latter, when `‖∇ u‖ ≤ G u` and
`G² h ≤ 1`. -/
private lemma softMin_avg (hμ : Prior μ) (hh : 0 < h) (hG : G ^ 2 * h ≤ 1) (hu : LogSlope G m u)
    (hv : 0 < v)
    (y : E) :
    softMin v (avg μ h u y) ≤ avg μ h (fun x => softMin v (u x)) y +
      2 / v * softMin v (avg μ h u y) ^ 2 ∧
    avg μ h (fun x => softMin v (u x)) y ≤ softMin v (avg μ h u y) := by
  have hp := hμ.prob hh y
  let ν := posterior μ h y
  set U := avg μ h u y with hUd
  have hb := hu.nice.bc
  have hU : 0 < U := hu.pos.trans_le (avg_ge hμ hh hb hu.lower y)
  have hz := (softMin_slope hu hv).1.nice.bc
  let a := (v / (U + v)) ^ 2
  have hi1 : ∫ x, softMin v (u x) - a * (u x - U) ∂ν = avg μ h (fun x => softMin v (u x)) y := by
    rw [integral_sub (hz.integrable _) (((hb.sub (BddCont.const U)).const_mul a).integrable _),
      integral_const_mul, integral_sub (hb.integrable _) (integrable_const _)]
    change _ - a * (U - _) = _
    simp [avg, ν]
  have hsq := sq_slope (posterior_quadraticPL hμ hh y) hh hu.nice hu.pos hu.lower hu.grad
  change _ ≤ exp (G ^ 2 * h) * U ^ 2 at hsq
  have he : exp (G ^ 2 * h) ≤ 3 :=
    (exp_le_exp.mpr hG).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hvar : ∫ x, (u x - U) ^ 2 ∂ν ≤ 2 * U ^ 2 := by
    have h1 : ∫ x, (u x - U) ^ 2 ∂ν = (∫ x, u x ^ 2 ∂ν) - U ^ 2 := by
      have h2 : Var[u; ν] = ∫ x, (u x - U) ^ 2 ∂ν := variance_eq_integral hb.1.aemeasurable
      rw [← h2, variance_eq_sub (hb.memLp _)]
      rfl
    rw [h1]
    have := mul_le_mul_of_nonneg_right he (sq_nonneg U)
    linarith
  constructor
  · have h1 := integral_mono (μ := ν) (integrable_const (softMin v U))
      ((((hz.sub ((hb.sub (BddCont.const U)).const_mul a)).add
        ((hb.sub (BddCont.const U)).sq.const_mul (v / (U + v) ^ 2)))).integrable _)
      fun x => (softMin_tangent hv (hu.up x) hU).1
    rw [integral_add ((hz.sub ((hb.sub (BddCont.const U)).const_mul a)).integrable _)
      (((hb.sub (BddCont.const U)).sq.const_mul (v / (U + v) ^ 2)).integrable _), hi1,
      integral_const_mul] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    have h2 := mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ v / (U + v) ^ 2)
    have h3 : 2 / v * softMin v U ^ 2 = v / (U + v) ^ 2 * (2 * U ^ 2) := by
      unfold softMin
      field_simp
    rw [h3]
    linarith
  · have h1 := integral_mono (μ := ν)
      ((hz.sub ((hb.sub (BddCont.const U)).const_mul a)).integrable _)
          (integrable_const (softMin v U))
      fun x => (softMin_tangent hv (hu.up x) hU).2
    rw [hi1] at h1
    simpa using h1

/-- A Poincaré inequality with an additive error: for every bounded `C¹` function `f` with
derivative bounded by `L`, the variance of `f` is at most `K` times its energy plus `ε L²`. -/
private def WeakPoincare (μ : Measure E) (K ε : ℝ) : Prop :=
  ∀ f : E → ℝ, Nice f → ∀ L, (∀ x, ‖fderiv ℝ f x‖ ≤ L) →
    Var[f; μ] ≤ K * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ + ε * L ^ 2

variable [IsProbabilityMeasure μ]

/-- If `u` has integral one, `‖∇ u‖ ≤ G u`, and the weak Poincaré inequality holds with `K G²` and
`ε (G v)²` at most `1 / 2`, then `softMin v ∘ u` has second moment at most `3`. -/
private lemma softMin_sq (hW : WeakPoincare μ K ε) (hK0 : 0 ≤ K) (hG0 : 0 ≤ G)
    (hK : K * G ^ 2 ≤ 1 / 2)
    (hv : 0 < v) (hε : ε * (G * v) ^ 2 ≤ 1 / 2) (hu : LogSlope G m u) (h1 : ∫ x, u x ∂μ = 1) :
    ∫ x, softMin v (u x) ^ 2 ∂μ ≤ 3 := by
  obtain ⟨hs, hn⟩ := softMin_slope hu hv
  have hz := hs.nice.bc
  have h2 := hW _ hs.nice (G * v) fun x => (hs.grad x).trans
    (mul_le_mul_of_nonneg_left (softMin_le' hv (hu.up x)) hG0)
  have h3 : ∫ x, ‖fderiv ℝ (fun x => softMin v (u x)) x‖ ^ 2 ∂μ ≤
      G ^ 2 * ∫ x, softMin v (u x) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hs.nice.normSq.integrable _) ((hz.sq.integrable _).const_mul _)
      fun x => ?_
    dsimp only
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs.grad x) 2
  have h4 : ∫ x, softMin v (u x) ∂μ ≤ 1 := h1 ▸ integral_mono (hz.integrable _)
    (hu.nice.bc.integrable _) fun x => softMin_le hv (hu.up x)
  have h5 : 0 ≤ ∫ x, softMin v (u x) ∂μ := integral_nonneg fun x => (softMin_pos hv (hu.up x)).le
  rw [variance_eq_sub (hz.memLp _)] at h2
  simp only [Pi.pow_apply] at h2
  have h6 : 0 ≤ ∫ x, softMin v (u x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h3 hK0
  have h8 := mul_le_mul_of_nonneg_right hK h6
  have h9 := pow_le_pow_left₀ h5 h4 2
  linarith

/-- One averaging step raises the integral of `softMin v ∘ u` by at most `24 / v`, when
`‖∇ u‖ ≤ G u`, `G² h ≤ 1`, and `softMin v` of the averaged function has second moment at most
`3`. -/
private lemma softMin_step (hμ : Prior μ) (hh : 0 < h) (hG0 : 0 ≤ G) (hG : G ^ 2 * h ≤ 1)
    (hv : 0 < v)
    (hu : LogSlope G m u) (hB : ∫ x, softMin v (step μ h u x) ^ 2 ∂μ ≤ 3) :
    ∫ x, softMin v (step μ h u x) ∂μ ≤ ∫ x, softMin v (u x) ∂μ + 24 / v := by
  have hV := prior_volume (n := n)
  have hg := hu.avg hμ hh hG0
  have hw := hg.avg hV hh hG0
  set g := avg μ h u with hgd
  have hzu := (softMin_slope hu hv).1.nice.bc
  have hzg' := (softMin_slope hg hv).1
  have hzg := hzg'.nice.bc
  have hzw : BddCont (fun x => softMin v (step μ h u x)) := (softMin_slope hw hv).1.nice.bc
  have a1 : noisy μ h (fun y => softMin v (g y)) ≤
      (∫ x, softMin v (u x) ∂μ) + 2 / v * noisy μ h (fun y => softMin v (g y) ^ 2) := by
    have h1 := noisy_mono (μ := μ) hh hzg ((avg_bc hμ hh hzu).add (hzg.sq.const_mul (2 / v)))
      fun y => (softMin_avg hμ hh hG hu hv y).1
    rwa [noisy_add hh (avg_bc hμ hh hzu) (hzg.sq.const_mul (2 / v)), noisy_avg hμ hh hzu,
      noisy_const_mul] at h1
  have a2 : ∫ x, softMin v (step μ h u x) ∂μ ≤ noisy μ h (fun y => softMin v (g y)) +
      2 / v * ∫ x, softMin v (step μ h u x) ^ 2 ∂μ := by
    unfold noisy
    rw [← integral_const_mul, ← integral_add ((avg_bc hV hh hzg).integrable _)
      ((hzw.sq.integrable _).const_mul _)]
    exact integral_mono (hzw.integrable _)
      (((avg_bc hV hh hzg).integrable _).add ((hzw.sq.integrable _).const_mul _))
      fun x => (softMin_avg hV hh hG hg hv x).1
  have a3 : noisy μ h (fun y => softMin v (g y) ^ 2) ≤ 9 := by
    have h1 : noisy μ h (fun y => softMin v (g y) ^ 2) ≤ ∫ x, 3 * softMin v (step μ h u x) ^ 2 ∂μ :=
        by
      refine integral_mono ((avg_bc hV hh hzg.sq).integrable _)
        ((hzw.sq.integrable _).const_mul _) fun x => ?_
      have hp := hV.prob hh x
      have h2 := sq_slope (posterior_quadraticPL hV hh x) hh hzg'.nice hzg'.pos hzg'.lower hzg'.grad
      have he : exp (G ^ 2 * h) ≤ 3 :=
        (exp_le_exp.mpr hG).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
      have h3 := (softMin_avg hV hh hG hg hv x).2
      have h4 : 0 ≤ avg volume h (fun y => softMin v (g y)) x :=
        hzg'.pos.le.trans (avg_ge hV hh hzg hzg'.lower x)
      refine h2.trans (mul_le_mul he (pow_le_pow_left₀ h4 h3 2) (sq_nonneg _) (by norm_num))
    rw [integral_const_mul] at h1
    linarith
  have h5 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 2 / v)
  have h6 := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 / v)
  have h7 : 24 / v = 2 / v * 9 + 2 / v * 3 := by ring
  linarith

private lemma step_mean (hμ : Prior μ) (hh : 0 < h) (hu : BddCont u) :
    ∫ x, step μ h u x ∂μ = ∫ x, u x ∂μ := noisy_avg hμ hh hu

/-- The energy of the function after one averaging step, times `h`, is at most the loss of
variance. -/
private lemma step_energy (hμ : Prior μ) (hh : 0 < h) (hu : BddCont u) :
    h * ∫ x, ‖fderiv ℝ (step μ h u) x‖ ^ 2 ∂μ ≤ Var[u; μ] - Var[step μ h u; μ] := by
  have hV := prior_volume (n := n)
  have hg := avg_bc hμ hh hu
  have hn : Nice (step μ h u) := avg_nice hV hh hg
  have h1 : h * ∫ x, ‖fderiv ℝ (step μ h u) x‖ ^ 2 ∂μ ≤
      noisy μ h (fun x => avg μ h u x ^ 2) - ∫ x, step μ h u x ^ 2 ∂μ := by
    unfold noisy
    rw [← integral_const_mul, ← integral_sub ((avg_bc hV hh hg.sq).integrable _)
      (hn.bc.sq.integrable _)]
    refine integral_mono ((hn.normSq.integrable _).const_mul _)
      (((avg_bc hV hh hg.sq).integrable _).sub (hn.bc.sq.integrable _)) fun x => ?_
    have := (avg_grad hV hh hg).2.2 x
    rwa [avg_var hV hh hg] at this
  have h2 : noisy μ h (fun x => avg μ h u x ^ 2) ≤ ∫ x, u x ^ 2 ∂μ := by
    rw [← noisy_avg hμ hh hu.sq]
    refine noisy_mono hh hg.sq (avg_bc hμ hh hu.sq) fun y => ?_
    have hp := hμ.prob hh y
    have := variance_nonneg u (posterior μ h y)
    rw [avg_var hμ hh hu] at this
    linarith
  rw [variance_eq_sub (hu.memLp _), variance_eq_sub (hn.bc.memLp _), step_mean hμ hh hu]
  simp only [Pi.pow_apply]
  linarith

omit [IsProbabilityMeasure μ] in
private lemma LogSlope.full (hu : LogSlope G m u) (hμ : Prior μ) (hh : 0 < h) (hG : 0 ≤ G) :
    LogSlope G m (step μ h u) := (hu.avg hμ hh hG).avg prior_volume hh hG

omit [IsProbabilityMeasure μ] in
private lemma LogSlope.iter (hu : LogSlope G m u) (hμ : Prior μ) (hh : 0 < h) (hG : 0 ≤ G) (j : ℕ) :
    LogSlope G m ((step μ h)^[j] u) := by
  induction j with
  | zero => exact hu
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.full hμ hh hG

private lemma iter_mean (hμ : Prior μ) (hh : 0 < h) (hu : BddCont u) (j : ℕ) :
    ∫ x, (step μ h)^[j] u x ∂μ = ∫ x, u x ∂μ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', step_mean hμ hh (step_bc hμ hh hu j), ih]

omit [IsProbabilityMeasure μ] in
private lemma iter_le (hμ : Prior μ) (hh : 0 < h) (hu : BddCont u) (hM : ∀ x, u x ≤ M) (j : ℕ)
    (x : E) :
    (step μ h)^[j] u x ≤ M := by
  induction j generalizing x with
  | zero => exact hM x
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h1 := step_bc hμ hh hu j
    exact avg_le prior_volume hh (avg_bc hμ hh h1) (avg_le hμ hh h1 ih) x

/-- Under a weak Poincaré inequality, each averaging step divides the variance by at least
`1 + h / (2 K)` until it falls below one, for a function `u ≤ M` with `‖∇ u‖ ≤ G u` and
`ε (G M)² ≤ 1 / 2`. -/
private lemma variance_relax (hμ : Prior μ) (hh : 0 < h) (hG0 : 0 ≤ G) (hW : WeakPoincare μ K ε)
    (hK : 0 < K)
    (hε : ε * (G * M) ^ 2 ≤ 1 / 2) (hu : LogSlope G m u) (hM : ∀ x, u x ≤ M) (j : ℕ) :
    Var[(step μ h)^[j] u; μ] ≤ max 1 (Var[u; μ] / (1 + h / (2 * K)) ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := hu.iter hμ hh hG0 j
    have hs' := hu.iter hμ hh hG0 (j + 1)
    have h1 := step_energy hμ hh hs.nice.bc
    have h2 := hW _ hs'.nice (G * M) fun x => (hs'.grad x).trans
      (mul_le_mul_of_nonneg_left (iter_le hμ hh hu.nice.bc hM _ x) hG0)
    rw [← Function.iterate_succ_apply' (step μ h) j u] at h1
    set V' := Var[(step μ h)^[j + 1] u; μ]
    set D := ∫ x, ‖fderiv ℝ ((step μ h)^[j + 1] u) x‖ ^ 2 ∂μ
    rcases le_total V' 1 with h3 | h3
    · exact h3.trans (le_max_left _ _)
    have h4 : V' ≤ 2 * K * D := by linarith
    have h5 : h / (2 * K) * V' ≤ h * D := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left h4 hh.le]
    have h6 : (1 + h / (2 * K)) * V' ≤ max 1 (Var[u; μ] / (1 + h / (2 * K)) ^ j) := by linarith
    have hr : 0 < h / (2 * K) := by positivity
    rcases max_choice 1 (Var[u; μ] / (1 + h / (2 * K)) ^ j) with h7 | h7 <;> rw [h7] at h6
    · refine le_max_of_le_left ?_
      have := mul_nonneg hr.le (zero_le_one.trans h3)
      linarith
    · refine le_max_of_le_right ?_
      rw [pow_succ, ← div_div, le_div_iff₀ (by positivity), mul_comm]
      exact h6

/-- If `u` has integral one, `‖∇ u‖ ≤ G u`, and `N` averaging steps bring its variance below one,
then the integral of `softMin v ∘ u` is at least `3 / 4`, provided that `8 + 96 N ≤ v` and that
`softMin v` of every such density has second moment at most `3`. -/
private lemma half_mass (hμ : Prior μ) (hh : 0 < h) (hG0 : 0 ≤ G) (hG : G ^ 2 * h ≤ 1) (hv : 0 < v)
    (hB : ∀ w, LogSlope G m w → ∫ x, w x ∂μ = 1 → ∫ x, softMin v (w x) ^ 2 ∂μ ≤ 3)
    (hu : LogSlope G m u) (h1 : ∫ x, u x ∂μ = 1) (N : ℕ)
    (hN : Var[(step μ h)^[N] u; μ] ≤ 1) (hvN : 8 + 96 * N ≤ v) :
    3 / 4 ≤ ∫ x, softMin v (u x) ∂μ := by
  have h2 (j : ℕ) : ∫ x, softMin v ((step μ h)^[j] u x) ∂μ ≤
      ∫ x, softMin v (u x) ∂μ + j * (24 / v) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := hu.iter hμ hh hG0 j
      have h3 := hB _ (hs.full hμ hh hG0)
        ((step_mean hμ hh hs.nice.bc).trans ((iter_mean hμ hh hu.nice.bc j).trans h1))
      have h4 := softMin_step hμ hh hG0 hG hv hs h3
      simp only [Function.iterate_succ_apply']
      push_cast
      linarith
  have hs := hu.iter hμ hh hG0 N
  have hm := (iter_mean hμ hh hu.nice.bc N).trans h1
  have h3 : 1 - 2 / v ≤ ∫ x, softMin v ((step μ h)^[N] u x) ∂μ := by
    have hz := (softMin_slope hs hv).1.nice.bc
    have h4 := integral_mono (μ := μ)
      ((hs.nice.bc.sub (hs.nice.bc.sq.const_mul v⁻¹)).integrable _) (hz.integrable _)
      fun x => by
        have := softMin_ge hv (hs.up x)
        rw [div_eq_inv_mul] at this
        exact this
    rw [integral_sub (hs.nice.bc.integrable _) ((hs.nice.bc.sq.const_mul v⁻¹).integrable _),
      integral_const_mul, hm] at h4
    rw [variance_eq_sub (hs.nice.bc.memLp _), hm] at hN
    simp only [Pi.pow_apply] at hN
    have h5 := mul_le_mul_of_nonneg_left (show ∫ x, (step μ h)^[N] u x ^ 2 ∂μ ≤ 2 by
      linarith) (inv_nonneg.mpr hv.le)
    rw [div_eq_inv_mul]
    linarith
  have h4 := h2 N
  have h5 : 2 / v + N * (24 / v) ≤ 1 / 4 := by
    rw [← mul_div_assoc, ← add_div, div_le_iff₀ hv]
    linarith
  linarith

end MathlibExt.Probability.ThinShell

end

/-! ### A weak Poincaré inequality for isotropic laws -/

section

open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped Topology ProbabilityTheory RealInnerProductSpace ENNReal

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma cut_density (hp : IsLogConcaveDensity p) {s : Set E} (hs : MeasurableSet s)
    (hc : Convex ℝ s) : IsLogConcaveDensity (s.indicator p) := by
  have h0 (x : E) : 0 ≤ s.indicator p x := indicator_nonneg (fun _ _ => hp.2.1 _) _
  refine ⟨hp.1.indicator hs, h0, fun x y t ht ht' => ?_⟩
  simp only [Real.rpow_eq_pow]
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · have hz := hc hx hy (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
      rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz]
      exact hp.2.2 x y t ht ht'
    · rw [indicator_of_notMem hy, Real.zero_rpow ht.ne', mul_zero]
      exact h0 _
  · rw [indicator_of_notMem hx, Real.zero_rpow (sub_pos.mpr ht').ne', zero_mul]
    exact h0 _

private lemma tendsto_ball {f : E → ℝ} (hf : Integrable f μ) :
    Tendsto (fun k : ℕ => ∫ x in Metric.closedBall 0 (k : ℝ), f x ∂μ) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
  have h := tendsto_setIntegral_of_monotone (s := fun k : ℕ => Metric.closedBall (0 : E) (k : ℝ))
    (fun _ => measurableSet_closedBall)
    (fun _ _ h => Metric.closedBall_subset_closedBall (by exact_mod_cast h)) hf.integrableOn
  rwa [Metric.iUnion_closedBall_nat, setIntegral_univ] at h

/-- At `c = 0` and `t = 0` tilted expectations are normalised integrals. -/
private lemma ev_zero (μ : Measure E) (f : E → ℝ) :
    ev μ f 0 0 = (∫ x, f x ∂μ) / ∫ _x : E, (1 : ℝ) ∂μ := by
  have he : shellTilt (0 : E) 0 = 0 := by
    ext
    simp [shellTilt]
  simp only [ev, he, integral_tilted, Pi.zero_apply, exp_zero, smul_eq_mul, div_mul_eq_mul_div,
    one_mul, integral_div]

/-- The factor of the energy in the weak Poincaré inequality for isotropic log-concave laws. -/
private noncomputable def flowCoef (n : ℕ) (β : ℝ) : ℝ :=
  12 * √(1024 * ((⌈2 * log n⌉₊ + 2 : ℕ) : ℝ) ^ 2 + 72 * β ^ 2)

/-- **Weak Poincaré inequality.** In dimension `n ≥ 1` every isotropic log-concave law satisfies,
for every `β > 0`, the weak Poincaré inequality with factor `flowCoef n β` and error
`128 n exp (-β / 10)`. The law is restricted to balls, and the radius tends to infinity. -/
private theorem weakPoincare_isotropic (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) {β : ℝ}
    (hβ : 0 < β) :
    WeakPoincare μ (flowCoef n β) (128 * n * exp (-(β / 10))) := by
  intro f hf Λ hΛ
  obtain ⟨hprob, ⟨p, hp, hd⟩, hm1, hm2⟩ := hμ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let m := ⌈2 * log n⌉₊
  have hm_ge : 2 * log n ≤ m := Nat.le_ceil _
  have h2m : (n : ℝ) ≤ 2 ^ m := by
    have h1 : exp (1 / 2) ≤ 2 := by
      have h2 : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
      nlinarith [exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]
    calc (n : ℝ) = exp (log n) := (exp_log (by linarith)).symm
      _ ≤ exp (m * (1 / 2)) := exp_le_exp.mpr (by linarith)
      _ = exp (1 / 2) ^ m := exp_nat_mul _ _
      _ ≤ 2 ^ m := pow_le_pow_left₀ (exp_pos _).le h1 m
  have hnp : (n : ℝ) ≤ 2 ^ (m + 2) := h2m.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  let P : ℝ := ((m + 2 : ℕ) : ℝ)
  have hP0 : 0 < P := by unfold P; positivity
  -- restriction to balls
  let ν (k : ℕ) := μ.restrict (Metric.closedBall (0 : E) (k : ℝ))
  have ha : Tendsto (fun k => ∫ _x : E, (1 : ℝ) ∂ν k) atTop (𝓝 1) := by
    have h := tendsto_ball (μ := μ) (integrable_const (1 : ℝ))
    rwa [show (∫ _ : E, (1 : ℝ) ∂μ) = 1 by simp] at h
  have hlim {f : E → ℝ} (hf : Integrable f μ) :
      Tendsto (fun k => ev (ν k) f 0 0) atTop (𝓝 (∫ x, f x ∂μ)) := by
    simp_rw [ev_zero]
    have h := (tendsto_ball hf).div ha one_ne_zero
    rwa [div_one] at h
  have hfv : Tendsto (fun k => flowVar (ν k) f 0 0) atTop (𝓝 Var[f; μ]) := by
    rw [variance_eq_sub (hf.bc.memLp _), _root_.sq (∫ x, f x ∂μ)]
    exact (hlim (hf.bc.sq.integrable _)).sub
      ((hlim (hf.bc.integrable _)).mul (hlim (hf.bc.integrable _)))
  have hen : Tendsto (fun k => ev (ν k) (gradSq f) 0 0) atTop (𝓝 (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)) :=
    hlim (hf.normSq.integrable _)
  have hcent (i j : Fin n) :
      Tendsto (fun k => covEntry (EuclideanSpace.basisFun (Fin n) ℝ) (ν k) i j 0 0)
      atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) := by
    have hin (i : Fin n) (x : E) : ⟪EuclideanSpace.basisFun (Fin n) ℝ i, x⟫ = x i := by
      simp [EuclideanSpace.inner_single_left]
    unfold covEntry
    simp_rw [hin]
    have h := (hlim (hm2 i j).1).sub ((hlim (hm1 i).1).mul (hlim (hm1 j).1))
    rw [(hm2 i j).2, (hm1 i).2, zero_mul, sub_zero] at h
    rwa [Matrix.one_apply]
  have hptr : Tendsto (fun k => powerTrace (ν k) m 0 0) atTop (𝓝 ((n : ℝ) + 1)) := by
    have h1 : Tendsto (fun k => (Matrix.of fun i j =>
        covEntry (EuclideanSpace.basisFun (Fin n) ℝ) (ν k) i j 0 0 : Matrix (Fin n) (Fin n) ℝ))
        atTop (𝓝 1) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hcent i j
    have h2 : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => Matrix.trace (M ^ (m + 2)) + 1 :=
      ((continuous_id.pow (m + 2)).matrix_trace).add continuous_const
    have h3 := (h2.tendsto 1).comp h1
    simp only [one_pow, Matrix.trace_one, Fintype.card_fin] at h3
    exact h3
  -- the initial value lies inside the region
  have hinit : 3 / 5 < ((n : ℝ) + 1) ^ (-(1 / (2 * P))) := by
    have h1 : (n : ℝ) + 1 < (25 / 9) ^ (m + 2) := by
      have h2 : (2 : ℝ) ^ m ≤ (25 / 9) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      have h3 : (1 : ℝ) ≤ (25 / 9) ^ m := one_le_pow₀ (by norm_num)
      rw [pow_add]
      nlinarith
    have h4 : ((25 / 9 : ℝ) ^ (m + 2)) ^ (-(1 / (2 * P))) = 3 / 5 := by
      rw [← Real.rpow_natCast, ← rpow_mul (by norm_num)]
      have h5 : ((m + 2 : ℕ) : ℝ) * -(1 / (2 * P)) = -(1 / 2) := by
        change P * _ = _
        field_simp
      rw [h5, rpow_neg (by norm_num), ← sqrt_eq_rpow,
        show (25 / 9 : ℝ) = (5 / 3) ^ 2 by norm_num, sqrt_sq (by norm_num)]
      norm_num
    rw [← h4]
    exact rpow_lt_rpow_of_neg (by positivity) h1 (neg_neg_of_pos (by positivity))
  have hinit' : ∀ᶠ k in atTop, 3 / 5 ≤ powerTrace (ν k) m 0 0 ^ (-(1 / (2 * P))) := by
    have h1 : ContinuousAt (fun w : ℝ => w ^ (-(1 / (2 * P)))) ((n : ℝ) + 1) :=
      Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))
    filter_upwards [(h1.tendsto.comp hptr).eventually (lt_mem_nhds hinit)] with k hk using hk.le
  refine le_of_tendsto_of_tendsto hfv
    ((hen.const_mul (flowCoef n β)).add_const (128 * n * exp (-(β / 10)) * Λ ^ 2)) ?_
  filter_upwards [hinit', ha.eventually (lt_mem_nhds zero_lt_one)] with k hk hk1
  have hne : NeZero (ν k) := ⟨fun h => by simp [h] at hk1⟩
  have hsm : MeasurableSet (Metric.closedBall (0 : E) (k : ℝ)) := measurableSet_closedBall
  have hden : ν k = volume.withDensity
      (fun x => ENNReal.ofReal ((Metric.closedBall (0 : E) (k : ℝ)).indicator p x)) := by
    change μ.restrict _ = _
    rw [hd, restrict_withDensity hsm, ← withDensity_indicator hsm]
    exact congrArg (Measure.withDensity (volume : Measure E))
      (indicator_comp_of_zero (s := Metric.closedBall (0 : E) (k : ℝ)) (f := p)
        ENNReal.ofReal_zero)
  exact bounded_case (ae_restrict_mem hsm) (Nat.cast_nonneg k)
    (cut_density hp hsm (convex_closedBall _ _)) hden m hnp hf.1 hΛ hβ hk

end MathlibExt.Probability.ThinShell

end

/-! ### A reverse Hölder inequality -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace ENNReal
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {h G m M v K ε K' ε' : ℝ}
  {f g u w : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma nice_smul (a : ℝ) (hf : Nice f) : Nice (fun x => a * f x) ∧
    ∀ x, fderiv ℝ (fun x => a * f x) x = a • fderiv ℝ f x := by
  have h1 (x) : fderiv ℝ (fun x => a * f x) x = a • fderiv ℝ f x :=
    ((hf.1.differentiable_one x).hasFDerivAt.const_mul a).fderiv
  obtain ⟨L, hL⟩ := hf.2.2
  refine ⟨⟨contDiff_const.mul hf.1, (hf.bc.const_mul a).2, |a| * L, fun x => ?_⟩, h1⟩
  rw [h1, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hL x) (abs_nonneg a)

private lemma LogSlope.smul (hu : LogSlope G m u) {a : ℝ} (ha : 0 < a) : LogSlope G (a * m)
    (fun x => a * u x) := by
  obtain ⟨h1, h2⟩ := nice_smul a hu.nice
  refine ⟨h1, mul_pos ha hu.pos, fun x => mul_le_mul_of_nonneg_left (hu.lower x) ha.le,
    fun x => ?_⟩
  rw [h2, norm_smul, Real.norm_of_nonneg ha.le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hu.grad x) ha.le

private lemma nice_sq (hf : Nice f) : Nice (fun x => f x ^ 2) ∧
    ∀ x, fderiv ℝ (fun x => f x ^ 2) x = (2 * f x) • fderiv ℝ f x := by
  have h1 (x) : fderiv ℝ (fun x => f x ^ 2) x = (2 * f x) • fderiv ℝ f x := by
    have := ((hf.1.differentiable_one x).hasFDerivAt.pow 2).fderiv
    simpa using this
  obtain ⟨L, hL⟩ := hf.2.2
  obtain ⟨M, hM⟩ := hf.2.1
  refine ⟨⟨hf.1.pow 2, hf.bc.sq.2, 2 * M * L, fun x => ?_⟩, h1⟩
  rw [h1, norm_smul, norm_mul, Real.norm_of_nonneg zero_le_two]
  have h2 := (norm_nonneg _).trans (hM x)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hM x) zero_le_two) (hL x) (norm_nonneg _)
    (by positivity)

private lemma LogSlope.sq (hu : LogSlope (G / 2) m u) : LogSlope G (m ^ 2) (fun x => u x ^ 2) := by
  obtain ⟨h1, h2⟩ := nice_sq hu.nice
  refine ⟨h1, pow_pos hu.pos 2, fun x => pow_le_pow_left₀ hu.pos.le (hu.lower x) 2, fun x => ?_⟩
  have hx := hu.up x
  rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_left (hu.grad x) (by positivity : 0 ≤ 2 * u x)
  linarith

variable [IsProbabilityMeasure μ]

private lemma LogSlope.int_pos (hu : LogSlope G m u) : 0 < ∫ x, u x ∂μ := by
  have := integral_mono (integrable_const m) (hu.nice.bc.integrable μ) hu.lower
  simp only [integral_const, probReal_univ, one_smul] at this
  exact hu.pos.trans_le this

/-- **Reverse Hölder inequality.** If `w` is bounded below by a positive number and
`‖∇ w‖ ≤ (G / 2) w`, then the integral of `w²` is at most `96` times the squared integral of `w`.
The hypotheses are two weak Poincaré inequalities, numerical conditions on the parameters, and a
lower bound for the integral of `softMin M ∘ u` for the densities `u` with `‖∇ u‖ ≤ G u`. -/
private theorem reverse_holder (hμ : Prior μ) (hh : 0 < h) (hG0 : 0 ≤ G) (hG : G ^ 2 * h ≤ 1)
    (hv : 0 < v) (hM : 0 < M) (hW : WeakPoincare μ K ε) (hK0 : 0 ≤ K) (hK : K * G ^ 2 ≤ 1 / 2)
    (hε : ε * (G * v) ^ 2 ≤ 1 / 2) (hW' : WeakPoincare μ K' ε') (hK' : 0 < K')
    (hε' : ε' * (G * (2 * M)) ^ 2 ≤ 1 / 2) (N : ℕ) (hN : 2 * M ≤ (1 + h / (2 * K')) ^ N)
    (hvN : 8 + 96 * N ≤ v)
    (hdeep : ∀ m u, LogSlope G m u → ∫ x, u x ∂μ = 1 → 1 / 2 ≤ ∫ x, softMin M (u x) ∂μ)
    (hw : LogSlope (G / 2) m w) : ∫ x, w x ^ 2 ∂μ ≤ 96 * (∫ x, w x ∂μ) ^ 2 := by
  have hw2 := hw.sq
  have hA := hw2.int_pos (μ := μ)
  set A := ∫ x, w x ^ 2 ∂μ with hAd
  have hu := hw2.smul (inv_pos.mpr hA)
  have hu1 : ∫ x, A⁻¹ * w x ^ 2 ∂μ = 1 := by
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hA.ne'
  have hd := hdeep _ _ hu hu1
  have hc := (softMin_slope hu hM).1
  set a := ∫ x, softMin M (A⁻¹ * w x ^ 2) ∂μ with had
  have ha : 0 < a := by linarith
  have hai : a⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ ha two_pos]
    linarith
  have hz := hc.smul (inv_pos.mpr ha)
  set z := fun x => a⁻¹ * softMin M (A⁻¹ * w x ^ 2) with hzd
  have hz1 : ∫ x, z x ∂μ = 1 := by
    simp only [hzd]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ ha.ne'
  have hzM (x : E) : z x ≤ 2 * M :=
    mul_le_mul hai (softMin_le' hM (hu.up x)) (softMin_pos hM (hu.up x)).le zero_le_two
  have hzu (x : E) : z x ≤ 2 * (A⁻¹ * w x ^ 2) :=
    mul_le_mul hai (softMin_le hM (hu.up x)) (softMin_pos hM (hu.up x)).le zero_le_two
  have hV : Var[z; μ] ≤ 2 * M := by
    refine (variance_le_expectation_sq hz.nice.bc.1.aestronglyMeasurable).trans ?_
    have h1 := integral_mono (μ := μ) (hz.nice.bc.sq.integrable _)
      ((hz.nice.bc.const_mul (2 * M)).integrable _) fun x => by
        dsimp only
        rw [_root_.sq]
        exact mul_le_mul_of_nonneg_right (hzM x) (hz.up x).le
    rw [integral_const_mul, hz1, mul_one] at h1
    exact h1
  have hr : 0 < 1 + h / (2 * K') := by positivity
  have hrel := (variance_relax hμ hh hG0 hW' hK' hε' hz hzM N).trans (max_le le_rfl
    ((div_le_one (pow_pos hr N)).mpr (hV.trans hN)))
  have h34 := half_mass hμ hh hG0 hG hv
    (fun w' hw' hw1 => softMin_sq hW hK0 hG0 hK hv hε hw' hw1) hz hz1 N hrel hvN
  have h3 := softMin_sq hW hK0 hG0 hK hv hε hz hz1
  have hcz := (softMin_slope hz hv).1
  have hsA : 0 < √A := sqrt_pos.mpr hA
  have hpt (x : E) : softMin v (z x) ≤ √24 * (√A)⁻¹ * w x + 1 / 12 * softMin v (z x) ^ 2 := by
    have hb := hcz.up x
    set b := softMin v (z x)
    have hb2 : b ≤ 2 * (A⁻¹ * w x ^ 2) := (softMin_le hv (hz.up x)).trans (hzu x)
    have hx := hw.up x
    rcases le_total b 12 with h12 | h12
    · have h5 : b ≤ √24 * (√A)⁻¹ * w x := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, mul_pow, inv_pow, sq_sqrt (by norm_num), sq_sqrt hA.le]
        have h6 := mul_le_mul h12 hb2 hb.le (by norm_num)
        rw [_root_.sq]
        linarith
      have := sq_nonneg b
      linarith
    · have h5 : 0 ≤ √24 * (√A)⁻¹ * w x := by positivity
      nlinarith
  have h4 := integral_mono (μ := μ) (hcz.nice.bc.integrable _)
    (((hw.nice.bc.const_mul (√24 * (√A)⁻¹)).add (hcz.nice.bc.sq.const_mul (1 / 12))).integrable _)
    hpt
  rw [integral_add ((hw.nice.bc.const_mul (√24 * (√A)⁻¹)).integrable _)
    ((hcz.nice.bc.sq.const_mul (1 / 12)).integrable _), integral_const_mul, integral_const_mul]
    at h4
  have h5 : 1 / 2 ≤ √24 * (√A)⁻¹ * ∫ x, w x ∂μ := by linarith
  have hI := hw.int_pos (μ := μ)
  have h6 : √A ≤ 2 * √24 * ∫ x, w x ∂μ := by
    have h7 := mul_le_mul_of_nonneg_right h5 hsA.le
    have h8 : √24 * (√A)⁻¹ * (∫ x, w x ∂μ) * √A = √24 * ∫ x, w x ∂μ := by field_simp
    rw [h8] at h7
    linarith
  have h7 := pow_le_pow_left₀ hsA.le h6 2
  rw [sq_sqrt hA.le, mul_pow, mul_pow, sq_sqrt (by norm_num)] at h7
  linarith

end MathlibExt.Probability.ThinShell

end

/-! ### Functions with small energy -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace ENNReal
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {h G K ε q : ℝ}
  {f g u w : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma sq_le_of_quad {a b c : ℝ} (H : ∀ t : ℝ, 0 ≤ a - 2 * t * b + t ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  have h1 := discrim_le_zero (a := c) (b := -(2 * b)) (c := a) fun t => by
    have := H t
    linarith
  unfold discrim at h1
  linarith

variable [IsProbabilityMeasure μ]

private lemma integral_mul_sq_le (hf : BddCont f) (hg : BddCont g) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  refine sq_le_of_quad fun t => ?_
  have h1 : 0 ≤ ∫ x, (f x ^ 2 - 2 * t * (f x * g x)) + t ^ 2 * g x ^ 2 ∂μ :=
    integral_nonneg fun x => by
      have := sq_nonneg (f x - t * g x)
      dsimp only [Pi.zero_apply]
      linarith
  rwa [integral_add ((hf.sq.sub ((hf.mul hg).const_mul (2 * t))).integrable _)
    ((hg.sq.const_mul _).integrable _), integral_sub (hf.sq.integrable _)
    (((hf.mul hg).const_mul (2 * t)).integrable _), integral_const_mul, integral_const_mul] at h1

private lemma noisy_mul_sq_le (hh : 0 < h) (hf : BddCont f) (hg : BddCont g) :
    noisy μ h (fun x => f x * g x) ^ 2 ≤
      noisy μ h (fun x => f x ^ 2) * noisy μ h (fun x => g x ^ 2) := by
  refine sq_le_of_quad fun t => ?_
  have h1 : 0 ≤ noisy μ h (fun x => (f x ^ 2 + -(2 * t) * (f x * g x)) + t ^ 2 * g x ^ 2) :=
    integral_nonneg fun y => integral_nonneg fun x => by
      have := sq_nonneg (f x - t * g x)
      dsimp only [Pi.zero_apply]
      linarith
  rw [noisy_add hh (hf.sq.add ((hf.mul hg).const_mul _)) (hg.sq.const_mul _),
    noisy_add hh hf.sq ((hf.mul hg).const_mul _), noisy_const_mul, noisy_const_mul] at h1
  linarith

/-- If `q < 1` and the energy of `f` times `h` is at most `q` times `∫ f²` (with `0 < ∫ f²`),
then `k` averaging steps lower `∫ f²` at most by the factor `(1 - q) ^ (2 k)`. -/
private lemma iter_lower (hμ : Prior μ) (hh : 0 < h) (hf : Nice f) (hb : 0 < ∫ x, f x ^ 2 ∂μ)
    (hq : q < 1) (he : h * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ ≤ q * ∫ x, f x ^ 2 ∂μ) (k : ℕ) :
    (1 - q) ^ (2 * k) * ∫ x, f x ^ 2 ∂μ ≤ ∫ x, (step μ h)^[k] f x ^ 2 ∂μ := by
  let w (j : ℕ) := (step μ h)^[j] f
  let A (j : ℕ) := ∫ x, w j x ^ 2 ∂μ
  let B (j : ℕ) := noisy μ h (fun y => avg μ h (w j) y ^ 2)
  have hw (j) : BddCont (w j) := step_bc hμ hh hf.bc j
  have hw' (j) : w (j + 1) = avg volume h (avg μ h (w j)) := Function.iterate_succ_apply' _ _ _
  have hq0 : 0 < 1 - q := sub_pos.mpr hq
  have h1 (j) : B j = ∫ x, w j x * w (j + 1) x ∂μ := by
    have hg := avg_bc hμ hh (hw j)
    rw [hw', adjoint hμ hh (hw j).1 (hw j).2 hg.1 hg.2]
    simp only [B, noisy, _root_.sq]
  have h2 (j) : A (j + 1) = noisy μ h (fun y => avg μ h (w (j + 1)) y * avg μ h (w j) y) := by
    have hg := avg_bc hμ hh (hw j)
    have h3 := adjoint hμ hh (hw (j + 1)).1 (hw (j + 1)).2 hg.1 hg.2
    rw [← hw'] at h3
    simp only [A, _root_.sq]
    exact h3
  have h3 (j) : B j ^ 2 ≤ A j * A (j + 1) := by
    rw [h1]
    exact integral_mul_sq_le (hw j) (hw (j + 1))
  have h4 (j) : A (j + 1) ^ 2 ≤ B (j + 1) * B j := by
    rw [h2]
    exact noisy_mul_sq_le hh (avg_bc hμ hh (hw (j + 1))) (avg_bc hμ hh (hw j))
  have h5 : (1 - q) * A 0 ≤ B 0 := by
    have hg := avg_bc hμ hh hf.bc
    have e1 : B 0 = (∫ x, f x ^ 2 ∂μ) -
        noisy μ h (fun y => avg μ h (fun x => f x ^ 2) y + -1 * avg μ h f y ^ 2) := by
      rw [noisy_add hh (avg_bc hμ hh hf.bc.sq) (hg.sq.const_mul _), noisy_avg hμ hh hf.bc.sq,
        noisy_const_mul]
      change noisy μ h (fun y => avg μ h f y ^ 2) = _
      ring
    have e2 : noisy μ h (fun y => avg μ h (fun x => f x ^ 2) y + -1 * avg μ h f y ^ 2) ≤
        h * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
      rw [← noisy_avg hμ hh hf.normSq, ← noisy_const_mul]
      refine noisy_mono hh ((avg_bc hμ hh hf.bc.sq).add (hg.sq.const_mul _))
        ((avg_bc hμ hh hf.normSq).const_mul _) fun y => ?_
      have h6 := avg_poincare hμ hh hf y
      rw [avg_var hμ hh hf.bc] at h6
      linarith
    rw [e1]
    change (1 - q) * ∫ x, f x ^ 2 ∂μ ≤ _
    linarith
  have h6 (j) : 0 < A j ∧ (1 - q) * A j ≤ B j ∧ (1 - q) * B j ≤ A (j + 1) := by
    have key (j) (ha : 0 < A j) (hB : (1 - q) * A j ≤ B j) : (1 - q) * B j ≤ A (j + 1) := by
      refine le_of_mul_le_mul_left ?_ ha
      have h7 := h3 j
      have h8 := mul_le_mul_of_nonneg_right hB ((mul_pos hq0 ha).le.trans hB)
      rw [_root_.sq] at h7
      linarith
    induction j with
    | zero => exact ⟨hb, h5, key 0 hb h5⟩
    | succ j ih =>
      obtain ⟨ha, hB, hA'⟩ := ih
      have hB0 := (mul_pos hq0 ha).trans_le hB
      have hA0 := (mul_pos hq0 hB0).trans_le hA'
      have hB' : (1 - q) * A (j + 1) ≤ B (j + 1) := by
        refine le_of_mul_le_mul_right ?_ hB0
        have h7 := h4 j
        have h8 := mul_le_mul_of_nonneg_right hA' hA0.le
        rw [_root_.sq] at h7
        linarith
      exact ⟨hA0, hB', key _ hA0 hB'⟩
  change (1 - q) ^ (2 * k) * A 0 ≤ A k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨-, h7, h8⟩ := h6 k
    have h9 := mul_le_mul_of_nonneg_left ih (sq_nonneg (1 - q))
    have h10 := mul_le_mul_of_nonneg_left h7 hq0.le
    calc _ = (1 - q) ^ 2 * ((1 - q) ^ (2 * k) * A 0) := by ring
      _ ≤ _ := by linarith

omit [IsProbabilityMeasure μ] in
private lemma step_affine (hμ : Prior μ) (hh : 0 < h) (hf : BddCont f) (a b : ℝ) (k : ℕ) :
    (step μ h)^[k] (fun x => a * f x + b) = fun x => a * (step μ h)^[k] f x + b := by
  have h1 {ν : Measure E} (hν : Prior ν) {g : E → ℝ} (hg : BddCont g) :
      avg ν h (fun x => a * g x + b) = fun y => a * avg ν h g y + b := by
    funext y
    rw [avg_add' hν hh (hg.const_mul a) (BddCont.const b), avg_mul', avg_const hν hh]
  induction k with
  | zero => rfl
  | succ k ih =>
    have hw := step_bc hμ hh hf k
    rw [Function.iterate_succ_apply', ih, step, h1 hμ hw, h1 prior_volume (avg_bc hμ hh hw)]
    funext x
    rw [Function.iterate_succ_apply']
    rfl

/-- **Functions with small mean have large energy.** Let `f` be bounded and `C¹` with bounded
derivative and values in `[0, 1]`, with mean `a > 0` and second moment `b` such that `a ≤ 8 b` and
`2 a² ≤ b`. Under the reverse Hölder inequality, a weak Poincaré inequality and numerical
conditions on the parameters, `b / 10⁶` is less than `h` times the energy of `f`. -/
private theorem small_support_energy (hμ : Prior μ) (hh : 0 < h) (hG0 : 0 ≤ G) (hG : G ^ 2 * h = 1)
    (hR : ∀ m w, LogSlope (G / 2) m w → ∫ x, w x ^ 2 ∂μ ≤ 96 * (∫ x, w x ∂μ) ^ 2)
    (hW : WeakPoincare μ K ε) (hK0 : 0 ≤ K) (hK : K * G ^ 2 ≤ 1 / 2) (hε : ε * G ^ 2 ≤ 1 / 10 ^ 7)
    (hf : Nice f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (ha : 0 < ∫ x, f x ∂μ)
    (hb : (∫ x, f x ∂μ) / 8 ≤ ∫ x, f x ^ 2 ∂μ)
    (hs : (∫ x, f x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) / 2) :
    (∫ x, f x ^ 2 ∂μ) / 10 ^ 6 < h * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  by_contra! hcon
  set a := ∫ x, f x ∂μ with had
  set b := ∫ x, f x ^ 2 ∂μ with hbd
  have hb0 : 0 < b := by linarith
  have hba : b ≤ a := integral_mono (hf.bc.sq.integrable _) (hf.bc.integrable _) fun x => by
    have := h01 x
    dsimp only
    nlinarith [this.1, this.2]
  have ha2 : a ≤ 1 / 2 := by nlinarith
  let ℓ := log (4 / a)
  have hle : exp ℓ = 4 / a := exp_log (by positivity)
  have hℓ : 2 ≤ ℓ := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ ha]
    have h1 : exp 2 ≤ 8 := by
      have h2 := Real.exp_one_lt_d9
      have h3 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      rw [h3]
      nlinarith [exp_pos (1 : ℝ)]
    nlinarith [exp_pos (2 : ℝ)]
  let k := ⌈512 * ℓ⌉₊
  have hk1 : 512 * ℓ ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) ≤ 513 * ℓ := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 512 * ℓ)).le
    linarith
  have hk0 : 0 < k := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  let u₀ (x : E) := 1 / 4 * f x + a / 4
  have hu₀ : BddCont u₀ := (hf.bc.const_mul _).add (BddCont.const _)
  have hH := logGrad_iter hμ hh (m := a / 4) (by positivity) hu₀
    (fun x => by have := (h01 x).1; unfold u₀; linarith)
    (fun x => by have := (h01 x).2; unfold u₀; linarith) j
  rw [show j + 1 = k from hj.symm] at hH
  set u := (step μ h)^[k] u₀ with hu
  have hue : u = fun x => 1 / 4 * (step μ h)^[k] f x + a / 4 := step_affine hμ hh hf.bc _ _ k
  have hub := hH.nice.bc
  have hpos (x) : 0 < u x := (by positivity : 0 < a / 4).trans_le (hH.lower x)
  have hgr (x : E) : ‖fderiv ℝ u x‖ ^ 2 ≤ G ^ 2 / 256 * u x ^ 2 := by
    refine (hH.grad x).trans ?_
    have h1 : -log (u x) ≤ ℓ := by
      have h2 := log_le_log (by positivity) (hH.lower x)
      have h3 : ℓ = -log (a / 4) := by rw [← log_inv, inv_div]
      linarith
    have h2 : 2 / (k * h) * ℓ ≤ G ^ 2 / 256 := by
      have h3 : G ^ 2 = 1 / h := by rw [eq_div_iff hh.ne', hG]
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
      rw [h3, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right hk1 hh.le
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (u x))
    have h4 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 2 / (k * h) * u x ^ 2)
    linarith
  have hS : LogSlope (G / 2) (a / 4) u := by
    refine ⟨hH.nice, by positivity, hH.lower, fun x => ?_⟩
    have hx := hpos x
    refine le_of_sq_le_sq ((hgr x).trans ?_) (by positivity)
    have : 0 ≤ G ^ 2 * u x ^ 2 := by positivity
    rw [mul_pow, div_pow]
    linarith
  have hm : ∫ x, u x ∂μ = a / 2 := by
    rw [hu, iter_mean hμ hh hu₀]
    simp only [u₀]
    rw [integral_add ((hf.bc.const_mul _).integrable _) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have h1 := hR _ _ hS
  rw [hm] at h1
  have hw := step_bc hμ hh hf.bc k
  have hsq : ∫ x, u x ^ 2 ∂μ = (∫ x, (step μ h)^[k] f x ^ 2 ∂μ) / 16 + 3 * a ^ 2 / 16 := by
    have h2 (x : E) : u x ^ 2 = (1 / 16 * (step μ h)^[k] f x ^ 2 + a / 8 * (step μ h)^[k] f x) +
        a ^ 2 / 16 := by
      rw [hue]
      ring
    simp_rw [h2]
    rw [integral_add (((hw.sq.const_mul _).add (hw.const_mul _)).integrable _)
      (integrable_const _), integral_add ((hw.sq.const_mul _).integrable _)
      ((hw.const_mul _).integrable _), integral_const_mul, integral_const_mul,
      iter_mean hμ hh hf.bc]
    simp only [integral_const, probReal_univ, one_smul]
    rw [← had]
    ring
  have hlow := iter_lower hμ hh hf hb0 (q := 1 / 10 ^ 6) (by norm_num) (by linarith) k
  rw [← hbd] at hlow
  set c := ∫ x, (step μ h)^[k] f x ^ 2 ∂μ
  -- the mean of `f` is not too small
  have hℓ' : ℓ ≤ 11 := by
    have h2 : exp (-(ℓ / 100)) ≤ (1 - 1 / 10 ^ 6 : ℝ) ^ (2 * k) := by
      have h3 : exp (-(2 / 10 ^ 6)) ≤ (1 - 1 / 10 ^ 6 : ℝ) := by
        have h4 := Real.exp_bound_div_one_sub_of_interval (x := 2 / 10 ^ 6) (by norm_num)
          (by norm_num)
        rw [exp_neg]
        refine inv_le_of_inv_le₀ (by norm_num) ?_
        have h5 := add_one_le_exp (2 / 10 ^ 6 : ℝ)
        refine le_trans ?_ h5
        norm_num
      refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h3 (2 * k))
      rw [← exp_nat_mul, exp_le_exp]
      push_cast
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hb0.le
    have h4 : exp (-(ℓ / 100)) * (a / 8) ≤ 384 * a ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left hb (exp_pos (-(ℓ / 100))).le
      nlinarith [sq_nonneg a]
    have h5 : exp (-(ℓ / 100)) ≤ 3072 * a := by
      refine le_of_mul_le_mul_right ?_ ha
      linarith
    have h6 : a = 4 * exp (-ℓ) := by
      rw [exp_neg, hle]
      field_simp
    have h7 : exp (ℓ * (99 / 100)) ≤ 12288 := by
      have h8 := mul_le_mul_of_nonneg_right h5 (exp_pos ℓ).le
      rw [h6, ← exp_add] at h8
      have h9 : 3072 * (4 * exp (-ℓ)) * exp ℓ = 12288 := by
        rw [mul_assoc, mul_assoc, ← exp_add]
        norm_num
      rw [h9] at h8
      refine le_trans (le_of_eq ?_) h8
      congr 1
      ring
    have h8 : (12288 : ℝ) ≤ exp 10 := by
      have h9 : (2.7 : ℝ) ≤ exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
      have h10 := pow_le_pow_left₀ (by norm_num) h9 10
      rw [← exp_nat_mul] at h10
      norm_num at h10 ⊢
      linarith
    have h9 := exp_le_exp.mp (h7.trans h8)
    linarith
  have ha' : 2 / 10 ^ 5 ≤ a := by
    have h2 : exp ℓ ≤ 3 ^ 11 := by
      refine (exp_le_exp.mpr hℓ').trans ?_
      have h3 := pow_le_pow_left₀ (exp_pos 1).le (Real.exp_one_lt_d9.le.trans
        (by norm_num : (2.7182818286 : ℝ) ≤ 3)) 11
      rw [← exp_nat_mul] at h3
      norm_num at h3 ⊢
      linarith
    rw [hle, div_le_iff₀ ha] at h2
    norm_num at h2 ⊢
    linarith
  -- the variance is too large
  have hc : 3 / 4 * b ≤ c := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hb0.le) hlow
    have h2 := one_add_mul_le_pow (a := -(1 / 10 ^ 6 : ℝ)) (by norm_num) (2 * k)
    push_cast at h2
    rw [sub_eq_add_neg]
    refine le_trans ?_ h2
    linarith
  have hvar := hW u hH.nice (G / 4) fun x => by
    refine (hS.grad x).trans ?_
    have := mul_le_mul_of_nonneg_left (hH.upper x) (by positivity : 0 ≤ G / 2)
    linarith
  rw [variance_eq_sub (hub.memLp _), hm] at hvar
  simp only [Pi.pow_apply] at hvar
  rw [hsq] at hvar
  have hen : ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ ≤ G ^ 2 / 256 * (a / 4) := by
    have h2 := integral_mono (hH.nice.normSq.integrable μ)
        ((hub.const_mul (G ^ 2 / 512)).integrable _)
      fun x => by
        refine (hgr x).trans ?_
        have h3 := mul_le_mul_of_nonneg_right (hH.upper x) (hpos x).le
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ G ^ 2 / 256)
        rw [_root_.sq (u x)]
        linarith
    rw [integral_const_mul, hm] at h2
    linarith
  have h2 := mul_le_mul_of_nonneg_left hen hK0
  have h3 : K * (G ^ 2 / 256 * (a / 4)) ≤ a / 2048 := by
    have := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ a / 1024)
    linarith
  linarith

end MathlibExt.Probability.ThinShell

end

/-! ### Mass at very large heights -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace ENNReal
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {h G m M : ℝ}
  {f g u w : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The Prékopa–Leindler inequality for indicators of sets, under a probability measure with
log-concave density. -/
private lemma measure_interpolation [IsProbabilityMeasure μ] {p : E → ℝ}
    (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {A B C : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) {t : ℝ} (ht : 0 < t)
    (ht' : t < 1) (hi : ∀ x ∈ A, ∀ y ∈ B, (1 - t) • x + t • y ∈ C) :
    μ.real A ^ (1 - t) * μ.real B ^ t ≤ μ.real C := by
  let r (x : E) := ENNReal.ofReal (p x)
  have hr : Measurable r := hp.1.ennreal_ofReal
  have hs := sub_pos.mpr ht'
  have hS (S : Set E) (h : MeasurableSet S) : ∫⁻ x, S.indicator r x = μ S := by
    rw [lintegral_indicator h, hd, withDensity_apply _ h]
  have h1 := MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler ht ht'
    (hr.indicator hA) (hr.indicator hB) (hr.indicator hC) fun x y => by
      simp only [ENNReal.rpow_eq_pow]
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem (hi x hx y hy)]
          simp only [r]
          rw [ENNReal.ofReal_rpow_of_nonneg (hp.2.1 x) hs.le,
            ENNReal.ofReal_rpow_of_nonneg (hp.2.1 y) ht.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (hp.2.1 x) _)]
          exact ENNReal.ofReal_le_ofReal (hp.2.2 x y t ht ht')
        · rw [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos ht, mul_zero]
          exact bot_le
      · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hs, zero_mul]
        exact bot_le
  simp only [ENNReal.rpow_eq_pow] at h1
  rw [hS A hA, hS B hB, hS C hC] at h1
  have h2 := ENNReal.toReal_mono (measure_ne_top μ C) h1
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h2

private lemma linear_second (hμ : IsIsotropicLogConcave μ) (y : E) :
    Integrable (fun x => ⟪y, x⟫ ^ 2) μ ∧ ∫ x, ⟪y, x⟫ ^ 2 ∂μ = ‖y‖ ^ 2 := by
  have h1 (x : E) : ⟪y, x⟫ ^ 2 = ∑ i, ∑ j, y i * y j * (x i * x j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [star_trivial, Pi.star_apply]
    ring
  have h2 (i j : Fin n) : Integrable (fun x : E => y i * y j * (x i * x j)) μ :=
    (hμ.2.2.2 i j).1.const_mul _
  simp_rw [h1]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j]
  simp_rw [integral_finsetSum _ fun j _ => h2 _ j, integral_const_mul, (hμ.2.2.2 _ _).2]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [sq]

/-- Under an isotropic log-concave law, `⟪y, ·⟫` with `‖y‖ ≤ 1` has an exponential tail. -/
private lemma linear_tail (hμ : IsIsotropicLogConcave μ) {y : E} (hy : ‖y‖ ≤ 1) (t : ℝ) :
    μ.real {x | t ≤ ⟪y, x⟫} ≤ 3 * exp (-(t / 3)) := by
  have hprob := hμ.1
  obtain ⟨p, hp, hd⟩ := hμ.2.1
  obtain ⟨hi, hs⟩ := linear_second hμ y
  have hy2 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg y) hy
  have hmarkov (s : ℝ) (hs0 : 0 < s) : μ.real {x | s ^ 2 ≤ ⟪y, x⟫ ^ 2} ≤ 1 / s ^ 2 := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (ae_of_all _ fun x => sq_nonneg ⟪y, x⟫)
      hi (s ^ 2)
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h1.trans (hs.trans_le hy2)
  rcases le_or_gt t (5 / 2) with ht | ht
  · refine measureReal_le_one.trans ?_
    have h1 : exp (-(5 / 6)) ≤ exp (-(t / 3)) := exp_le_exp.mpr (by linarith)
    have h2 : (1 / 3 : ℝ) ≤ exp (-(5 / 6)) := by
      have h3 : exp (5 / 6) ≤ 3 := (exp_le_exp.mpr (by norm_num)).trans
        (Real.exp_one_lt_d9.le.trans (by norm_num))
      rw [exp_neg, one_div]
      exact inv_anti₀ (exp_pos _) h3
    linarith
  let A := {x : E | t ≤ ⟪y, x⟫}
  let B := {x : E | |⟪y, x⟫| < 2}
  let C := {x : E | (5 / 2 : ℝ) ^ 2 ≤ ⟪y, x⟫ ^ 2}
  have hA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have hC : MeasurableSet C := measurableSet_le measurable_const (by fun_prop)
  have hBm : 3 / 4 ≤ μ.real B := by
    have h1 : Bᶜ ⊆ {x | (2 : ℝ) ^ 2 ≤ ⟪y, x⟫ ^ 2} := fun x hx => by
      have : 2 ≤ |⟪y, x⟫| := not_lt.mp hx
      rw [mem_ofPred_eq, ← sq_abs ⟪y, x⟫]
      exact pow_le_pow_left₀ zero_le_two this 2
    have h2 := (measureReal_mono (μ := μ) h1).trans (hmarkov 2 two_pos)
    rw [measureReal_compl hB, probReal_univ] at h2
    linarith
  have hCm : μ.real C ≤ 4 / 25 := (hmarkov (5 / 2) (by norm_num)).trans (by norm_num)
  let θ := 9 / (2 * (t + 2))
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hθt : θ * (t + 2) = 9 / 2 := by unfold θ; field_simp
  have h1 := measure_interpolation hp hd hB hA hC hθ hθ' fun x hx z hz => by
    have hx : |⟪y, x⟫| < 2 := hx
    have hz : t ≤ ⟪y, z⟫ := hz
    have h2 := (abs_lt.mp hx).1
    change (5 / 2 : ℝ) ^ 2 ≤ ⟪y, (1 - θ) • x + θ • z⟫ ^ 2
    refine pow_le_pow_left₀ (by norm_num) ?_ 2
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h3 := mul_le_mul_of_nonneg_left hz hθ.le
    have h4 := mul_le_mul_of_nonneg_left h2.le (sub_pos.mpr hθ').le
    linarith
  rcases (measureReal_nonneg (μ := μ) (s := A)).eq_or_lt with h0 | h0
  · change μ.real A ≤ _
    rw [← h0]
    positivity
  have h2 : 3 / 4 ≤ μ.real B ^ (1 - θ) :=
    hBm.trans (Real.self_le_rpow_of_le_one (by linarith) measureReal_le_one (by linarith))
  have h3 : μ.real A ^ θ ≤ exp (-(3 / 2)) := by
    have h4 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h0.le θ)
    have h5 : exp (3 / 2) ≤ 75 / 16 := by
      have h6 : exp (3 / 2) ^ 2 = exp 1 ^ 3 := by
        rw [← exp_nat_mul, ← exp_nat_mul]
        norm_num
      have h7 := pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le 3
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [h6]
      refine h7.trans (by norm_num)
    have h6 : (16 / 75 : ℝ) ≤ exp (-(3 / 2)) := by
      rw [exp_neg]
      exact (by norm_num : (16 / 75 : ℝ) = (75 / 16)⁻¹).trans_le (inv_anti₀ (exp_pos _) h5)
    linarith
  have h4 := log_le_log (Real.rpow_pos_of_pos h0 θ) h3
  rw [log_rpow h0, log_exp] at h4
  have h5 : log (μ.real A) ≤ -((t + 2) / 3) := by
    refine le_of_mul_le_mul_left ?_ hθ
    linarith
  have h6 := exp_le_exp.mpr h5
  rw [exp_log h0] at h6
  refine h6.trans ((exp_le_exp.mpr (by linarith : -((t + 2) / 3) ≤ -(t / 3))).trans ?_)
  linarith [exp_pos (-(t / 3))]

/-- Under an isotropic log-concave law, `exp (⟪y, ·⟫ / 6)` with `‖y‖ ≤ 1` has integral at most
`4`. -/
private lemma linear_exp (hμ : IsIsotropicLogConcave μ) {y : E} (hy : ‖y‖ ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (exp (⟪y, x⟫ / 6)) ∂μ ≤ 4 := by
  have hprob := hμ.1
  let ℓ (x : E) := max ⟪y, x⟫ 0
  let g (t : ℝ) := exp (t / 6) / 6
  have hgc : Continuous g := by unfold g; fun_prop
  have hint (s : ℝ) : ∫ t in 0..s, g t = exp (s / 6) - 1 := by
    have h1 : ∀ t ∈ uIcc 0 s, HasDerivAt (fun t => exp (t / 6)) (g t) t := fun t _ => by
      refine (((hasDerivAt_id' t).div_const 6).exp).congr_deriv ?_
      unfold g
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hgc.intervalIntegrable _ _)]
    simp
  have h1 := lintegral_comp_eq_lintegral_meas_le_mul μ (f := ℓ) (g := g)
    (ae_of_all _ fun x => le_max_right _ _) (by unfold ℓ; fun_prop)
    (fun t _ => hgc.intervalIntegrable _ _) (ae_of_all _ fun t => by unfold g; positivity)
  simp_rw [hint] at h1
  have h2 : ∫⁻ t in Ioi (0 : ℝ), μ {a | t ≤ ℓ a} * ENNReal.ofReal (g t) ≤ 3 := by
    have h3 : ∫⁻ t in Ioi (0 : ℝ), μ {a | t ≤ ℓ a} * ENNReal.ofReal (g t) ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 / 2 * exp (-(1 / 6) * t)) := by
      refine setLIntegral_mono (by fun_prop) fun t ht => ?_
      have ht : 0 < t := ht
      have h4 : {a : E | t ≤ ℓ a} = {a | t ≤ ⟪y, a⟫} := by
        ext a
        simp only [ℓ, mem_ofPred_eq, le_max_iff, not_le.mpr ht, or_false]
      rw [h4, ← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_mul_of_nonneg_right (linear_tail hμ hy t) (by unfold g; positivity)).trans
        (le_of_eq ?_)
      unfold g
      rw [show -(1 / 6) * t = -(t / 3) + t / 6 by ring, exp_add]
      ring
    refine h3.trans (le_of_eq ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul _) (ae_of_all _ fun t => by positivity),
      integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
    norm_num
  calc ∫⁻ x, ENNReal.ofReal (exp (⟪y, x⟫ / 6)) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (exp (ℓ x / 6) - 1) + 1 ∂μ := by
        refine lintegral_mono fun x => ?_
        have h3 : 0 ≤ exp (ℓ x / 6) - 1 := by
          rw [sub_nonneg, one_le_exp_iff]
          have : 0 ≤ ℓ x := le_max_right _ _
          positivity
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add h3 zero_le_one, sub_add_cancel]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
        have : ⟪y, x⟫ ≤ ℓ x := le_max_left _ _
        linarith
    _ = (∫⁻ x, ENNReal.ofReal (exp (ℓ x / 6) - 1) ∂μ) + 1 := by
        rw [lintegral_add_right _ measurable_const]
        simp
    _ ≤ 3 + 1 := by
        rw [h1]
        gcongr
    _ = 4 := by norm_num

/-- Under an isotropic log-concave law on `ℝⁿ`, `exp (‖x‖ / 12)` has integral at most
`4 ^ (n + 1)`, by averaging the bound for linear functions over the unit ball. -/
private lemma norm_exp (hμ : IsIsotropicLogConcave μ) :
    ∫⁻ x, ENNReal.ofReal (exp (‖x‖ / 12)) ∂μ ≤ ENNReal.ofReal (4 ^ (n + 1)) := by
  have hprob := hμ.1
  let V : ℝ≥0∞ := volume (Metric.ball (0 : E) 1)
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have h1 (x : E) : ENNReal.ofReal ((1 / 4) ^ n) * V * ENNReal.ofReal (exp (‖x‖ / 12)) ≤
      ∫⁻ y in Metric.ball (0 : E) 1, ENNReal.ofReal (exp (⟪y, x⟫ / 6)) := by
    let c : E := (3 / 4 : ℝ) • (‖x‖⁻¹ • x)
    have hc : ‖c‖ ≤ 3 / 4 := by
      rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) (inv_mul_le_one)
    have hcx : ⟪c, x⟫ = 3 / 4 * ‖x‖ := by
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rcases eq_or_ne ‖x‖ 0 with h | h
      · simp [h]
      · field_simp
    have hsub : Metric.ball c (1 / 4) ⊆ Metric.ball (0 : E) 1 := by
      intro y hy
      rw [mem_ball_iff_norm] at hy
      rw [mem_ball_zero_iff]
      have := norm_le_insert' y c
      linarith
    refine le_trans ?_ (lintegral_mono_set hsub)
    have h2 : volume (Metric.ball c (1 / 4)) = ENNReal.ofReal ((1 / 4) ^ n) * V := by
      rw [Measure.addHaar_ball_of_pos _ _ (by norm_num), finrank_euclideanSpace_fin]
    rw [← h2, mul_comm, ← setLIntegral_const]
    refine setLIntegral_mono (by fun_prop) fun y hy => ENNReal.ofReal_le_ofReal
      (exp_le_exp.mpr ?_)
    rw [mem_ball_iff_norm] at hy
    have h3 : ⟪y, x⟫ = ⟪c, x⟫ + ⟪y - c, x⟫ := by rw [← inner_add_left, add_sub_cancel]
    have h4 := (abs_le.mp (abs_real_inner_le_norm (y - c) x)).1
    have h5 := mul_le_mul_of_nonneg_right hy.le (norm_nonneg x)
    rw [h3, hcx]
    linarith
  have h2 : ENNReal.ofReal ((1 / 4) ^ n) * V * ∫⁻ x, ENNReal.ofReal (exp (‖x‖ / 12)) ∂μ ≤
      4 * V := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine (setLIntegral_mono (measurable_const (a := (4 : ℝ≥0∞))) fun y hy => ?_).trans
      (le_of_eq (setLIntegral_const _ _))
    exact linear_exp hμ (mem_ball_zero_iff.mp hy).le
  have h3 : ENNReal.ofReal ((1 / 4) ^ n) * V ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hV0
  have h4 : ENNReal.ofReal ((1 / 4) ^ n) * V ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt
  refine (ENNReal.mul_le_mul_iff_right h3 h4).mp (h2.trans (le_of_eq ?_))
  rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show ((1 : ℝ) / 4) ^ n * 4 ^ (n + 1) = 4 by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num]
  norm_num

/-- Under an isotropic log-concave law on `ℝⁿ`, `n ≥ 1`, a function `u` with integral one, bounded
below by a positive number, with `‖∇ u‖ ≤ G u` and `0 ≤ G ≤ 1 / 24`, keeps at least half of its
integral after the truncation `softMin (exp (4 n))`. -/
private lemma mass_at_height (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) (hG : 0 ≤ G)
    (hG' : G ≤ 1 / 24)
    (hu : LogSlope G m u) (h1 : ∫ x, u x ∂μ = 1) : 1 / 2 ≤ ∫ x, softMin (exp (4 * n)) (u x) ∂μ := by
  have hprob := hμ.1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL (x y : E) : exp (-(G * ‖x - y‖)) * u x ≤ u y := by
    have h2 : log (u x) - log (u y) ≤ G * ‖x - y‖ := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ => (log_grad hu.nice hu.pos hu.lower z).hasFDerivWithinAt) (fun z _ => ?_)
        (mem_univ y) (mem_univ x)
      have hz := hu.up z
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hz.le, inv_mul_le_iff₀ hz, mul_comm]
      exact hu.grad z
    calc _ = exp (-(G * ‖x - y‖) + log (u x)) := by rw [exp_add, exp_log (hu.up x)]
      _ ≤ exp (log (u y)) := exp_le_exp.mpr (by linarith)
      _ = u y := exp_log (hu.up y)
  have hsq : ∫ x, ‖x‖ ^ 2 ∂μ = n ∧ Integrable (fun x => ‖x‖ ^ 2) μ := by
    have hii (i : Fin n) : Integrable (fun x : E => (x i) ^ 2) μ := by
      simpa only [sq] using (hμ.2.2.2 i i).1
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    refine ⟨?_, integrable_finsetSum _ fun i _ => hii i⟩
    rw [integral_finsetSum _ (fun i _ => hii i)]
    simp [sq, fun i => (hμ.2.2.2 i i).2]
  have hub (x : E) : u x ≤ exp (G * n) * exp (G * ‖x‖) := by
    let q := exp (-(G * n + G * ‖x‖)) * u x
    have h2 (y : E) : q * (1 + G * n - G / 2 - G / 2 * ‖y‖ ^ 2) ≤ u y := by
      refine le_trans ?_ (hL x y)
      unfold q
      rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hu.up x).le
      have h3 := add_one_le_exp (-(G * ‖x - y‖) + (G * n + G * ‖x‖))
      have h4 : exp (-(G * ‖x - y‖)) = exp (-(G * n + G * ‖x‖)) *
          exp (-(G * ‖x - y‖) + (G * n + G * ‖x‖)) := by
        rw [← exp_add]
        ring_nf
      rw [h4]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h3) (exp_pos _).le
      have h5 : G * ‖x - y‖ ≤ G * ‖x‖ + G * ((1 + ‖y‖ ^ 2) / 2) := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le x y).trans ?_) hG
        nlinarith [sq_nonneg (‖y‖ - 1)]
      linarith
    have hi : Integrable (fun y : E => 1 + G * n - G / 2 - G / 2 * ‖y‖ ^ 2) μ :=
      (integrable_const (1 + G * n - G / 2)).sub (hsq.2.const_mul (G / 2))
    have h3 := integral_mono (hi.const_mul q) (hu.nice.bc.integrable μ) h2
    rw [integral_const_mul, integral_sub (integrable_const _) (hsq.2.const_mul _),
      integral_const_mul, hsq.1, h1] at h3
    simp only [integral_const, probReal_univ, one_smul] at h3
    have hq : 0 < q := mul_pos (exp_pos _) (hu.up x)
    have h4 : q ≤ 1 := by
      have h5 : 0 ≤ q * (G / 2 * (n - 1)) := by
        have : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr hn1
        positivity
      linarith
    rw [← exp_add]
    have h5 := mul_le_mul_of_nonneg_left h4 (exp_pos (G * n + G * ‖x‖)).le
    unfold q at h5
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, mul_one] at h5
    exact h5
  have hnorm : Integrable (fun x : E => exp (‖x‖ / 12)) μ ∧
      ∫ x, exp (‖x‖ / 12) ∂μ ≤ 4 ^ (n + 1) := by
    have h2 := norm_exp hμ
    have h3 : Integrable (fun x : E => exp (‖x‖ / 12)) μ :=
      ⟨by fun_prop, by
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (exp_pos _).le)]
        exact h2.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨h3, ?_⟩
    rwa [← ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun x => (exp_pos _).le),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  set M := exp (4 * (n : ℝ)) with hM
  have hMp : 0 < M := exp_pos _
  have h2 (x : E) : u x - M⁻¹ * (exp (n / 12) * exp (‖x‖ / 12)) ≤ softMin M (u x) := by
    have h3 := softMin_ge hMp (hu.up x)
    have h4 : u x ^ 2 ≤ exp (n / 12) * exp (‖x‖ / 12) := by
      refine (pow_le_pow_left₀ (hu.up x).le (hub x) 2).trans ?_
      rw [← exp_add, ← exp_add, ← exp_nat_mul, exp_le_exp]
      push_cast
      have h5 := mul_le_mul_of_nonneg_right hG' (by positivity : 0 ≤ (n : ℝ) + ‖x‖)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hMp.le)
    rw [div_eq_inv_mul] at h3
    linarith
  have hi : Integrable (fun x : E => u x - M⁻¹ * (exp (n / 12) * exp (‖x‖ / 12))) μ :=
    (hu.nice.bc.integrable μ).sub ((hnorm.1.const_mul (exp (n / 12))).const_mul M⁻¹)
  have h3 := integral_mono hi ((softMin_slope hu hMp).1.nice.bc.integrable μ) h2
  rw [integral_sub (hu.nice.bc.integrable μ) ((hnorm.1.const_mul (exp (n / 12))).const_mul M⁻¹),
    integral_const_mul, integral_const_mul, h1] at h3
  have h4 : M⁻¹ * (exp (n / 12) * ∫ x : E, exp (‖x‖ / 12) ∂μ) ≤ 1 / 2 := by
    have h5 : (4 : ℝ) ≤ exp (3 / 2) := by
      have h6 := Real.quadratic_le_exp_of_nonneg (x := 3 / 4) (by norm_num)
      have h7 : exp (3 / 2) = exp (3 / 4) * exp (3 / 4) := by rw [← exp_add]; norm_num
      rw [h7]
      norm_num at h6
      nlinarith
    have h6 : (4 : ℝ) ^ (n + 1) ≤ exp ((n + 1 : ℕ) * (3 / 2)) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h5 _
    have h7 : exp (-(9 / 10)) ≤ 1 / 2 := by
      have h8 := Real.quadratic_le_exp_of_nonneg (x := 9 / 10) (by norm_num)
      rw [exp_neg, one_div]
      exact inv_anti₀ two_pos (le_trans (by norm_num) h8)
    refine le_trans ?_ h7
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hnorm.2.trans h6)
      (exp_pos _).le) (inv_nonneg.mpr hMp.le)).trans ?_
    rw [hM, ← exp_neg, ← exp_add, ← exp_add, exp_le_exp]
    push_cast
    linarith
  linarith

end MathlibExt.Probability.ThinShell

end

/-! ### Dyadic layers -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace ENNReal
open MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {h G K ε Q L : ℝ}
  {f g u w : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The derivative of the smooth transition function is bounded and vanishes outside `(0, 1)`. -/
private lemma transition_deriv : ∃ L : ℝ, 0 < L ∧ (∀ x, |deriv smoothTransition x| ≤ L) ∧
    (∀ x ≤ 0, deriv smoothTransition x = 0) ∧ ∀ x, 1 ≤ x → deriv smoothTransition x = 0 := by
  have h0 (x : ℝ) (hx : x ≤ 0) : deriv smoothTransition x = 0 :=
    IsLocalMin.deriv_eq_zero (.of_forall fun z => by
      rw [smoothTransition.zero_of_nonpos hx]
      exact smoothTransition.nonneg z)
  have h1 (x : ℝ) (hx : 1 ≤ x) : deriv smoothTransition x = 0 :=
    IsLocalMax.deriv_eq_zero (.of_forall fun z => by
      rw [smoothTransition.one_of_one_le hx]
      exact smoothTransition.le_one z)
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|B| + 1, by positivity, fun x => ?_, h0, h1⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hB x hx).trans ((le_abs_self B).trans (by linarith))
  · rcases not_and_or.mp hx with hx | hx
    · rw [h0 x (not_le.mp hx).le, abs_zero]
      positivity
    · rw [h1 x (not_le.mp hx).le, abs_zero]
      positivity

private lemma transition_diff (x : ℝ) :
    HasDerivAt smoothTransition (deriv smoothTransition x) x :=
  ((smoothTransition.contDiff (n := 1)).differentiable_one x).hasDerivAt

/-- For `s > 0`, a function with values in `[0, 1]` that vanishes where `g ≤ s` and equals one
where `2 s ≤ g`. -/
private noncomputable def layer (g : E → ℝ) (s : ℝ) (x : E) : ℝ := smoothTransition (g x / s - 1)

private lemma layer_fderiv (hg : Nice g) (s : ℝ) (x : E) : fderiv ℝ (layer g s) x =
    (deriv smoothTransition (g x / s - 1) / s) • fderiv ℝ g x := by
  have h1 : HasFDerivAt (fun x => g x / s - 1) (s⁻¹ • fderiv ℝ g x) x := by
    simpa only [div_eq_inv_mul] using
      ((hg.1.differentiable_one x).hasFDerivAt.const_mul s⁻¹).sub_const 1
  have h2 := ((transition_diff (g x / s - 1)).comp_hasFDerivAt x h1).fderiv
  rw [smul_smul, ← div_eq_mul_inv] at h2
  exact h2

private lemma layer_nice (hg : Nice g) (s : ℝ) : Nice (layer g s) := by
  obtain ⟨L, hL, hb, -, -⟩ := transition_deriv
  obtain ⟨M, hM⟩ := hg.2.2
  refine ⟨?_, ⟨1, fun x => ?_⟩, L * |s|⁻¹ * M, fun x => ?_⟩
  · exact smoothTransition.contDiff.comp ((hg.1.div_const s).sub contDiff_const)
  · rw [layer, Real.norm_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  · rw [layer_fderiv hg, norm_smul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, div_eq_mul_inv]
    refine mul_le_mul (mul_le_mul_of_nonneg_right (hb _) (by positivity)) (hM x)
      (norm_nonneg _) (by positivity)

private lemma sum_le_of_single {ι : Type*} {s : Finset ι} {a : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ i ∈ s, a i ≤ B) (h2 : ∀ i ∈ s, ∀ j ∈ s, a i ≠ 0 → a j ≠ 0 → i = j) :
    ∑ i ∈ s, a i ≤ B := by
  by_cases h : ∃ i ∈ s, a i ≠ 0
  · obtain ⟨i, hi, hi0⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => by
      by_contra h3
      exact hji (h2 j hj i hi h3 hi0)]
    exact h1 i hi
  · push Not at h
    rw [Finset.sum_eq_zero h]
    exact hB

variable [IsProbabilityMeasure μ]

/-- **Positive parts.** Suppose that every bounded `C¹` function `F` with bounded derivative,
values in `[0, 1]` and support of measure at most `1 / 2` satisfies
`∫ F² ≤ (∫ F) / 8 + Q ∫ ‖∇ F‖²`. For any `Nice` function `g` with `μ.real {η ≤ g} ≤ 1 / 2` for
every `η > 0`,
the integral of the squared positive part of `g` is at most `128 Q L²` times the energy of `g`,
where `L` bounds the derivative of the smooth transition function. The proof sums the hypothesis
over dyadic layers. -/
private lemma layered (hb : ∀ x, |deriv smoothTransition x| ≤ L)
    (h0 : ∀ x ≤ 0, deriv smoothTransition x = 0)
    (h1 : ∀ x, 1 ≤ x → deriv smoothTransition x = 0) (hQ : 0 ≤ Q)
    (hF : ∀ F : E → ℝ, Nice F → (∀ x, F x ∈ Icc (0 : ℝ) 1) → μ.real {x | F x ≠ 0} ≤ 1 / 2 →
      ∫ x, F x ^ 2 ∂μ ≤ (∫ x, F x ∂μ) / 8 + Q * ∫ x, ‖fderiv ℝ F x‖ ^ 2 ∂μ)
    (hg : Nice g) (hm : ∀ η > 0, μ.real {x | η ≤ g x} ≤ 1 / 2) :
    ∫ x, max (g x) 0 ^ 2 ∂μ ≤ 128 * Q * L ^ 2 * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ := by
  have hmb : BddCont (fun x => max (g x) 0) := by
    obtain ⟨M, hM⟩ := hg.2.1
    refine ⟨hg.1.continuous.max continuous_const, M, fun x => ?_⟩
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hM x)) ((norm_nonneg _).trans (hM x))
  -- the estimate at scale `η`
  have key (η : ℝ) (hη : 0 < η) : ∫ x, max (g x) 0 ^ 2 ∂μ ≤
      128 * Q * L ^ 2 * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ + 36 * η ^ 2 := by
    obtain ⟨M, hM⟩ := hg.2.1
    obtain ⟨N, hN⟩ : ∃ N : ℕ, M / η ≤ 2 ^ N := by
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / η) (one_lt_two (α := ℝ))
      exact ⟨N, hN.le⟩
    let F (k : ℕ) := layer g (2 ^ k * η)
    have hs (k : ℕ) : 0 < 2 ^ k * η := by positivity
    have hn (k) : Nice (F k) := layer_nice hg _
    have hI (k x) : F k x ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have hz (k x) (hx : g x ≤ 2 ^ k * η) : F k x = 0 := by
      refine smoothTransition.zero_of_nonpos ?_
      rw [sub_nonpos]
      exact (div_le_one (hs k)).mpr hx
    have ho (k x) (hx : 2 ^ (k + 1) * η ≤ g x) : F k x = 1 := by
      refine smoothTransition.one_of_one_le ?_
      rw [le_sub_iff_add_le, le_div_iff₀ (hs k)]
      rw [pow_succ] at hx
      linarith
    let c (k : ℕ) := 4 ^ k * ∫ x, F k x ∂μ
    let e (k : ℕ) := 4 ^ k * ∫ x, ‖fderiv ℝ (F k) x‖ ^ 2 ∂μ
    have hc0 (k) : 0 ≤ c k := mul_nonneg (by positivity) (integral_nonneg fun x => (hI k x).1)
    have hstep (k) : c (k + 1) ≤ c k / 2 + 4 * Q * e k := by
      have h2 : ∫ x, F (k + 1) x ∂μ ≤ ∫ x, F k x ^ 2 ∂μ := by
        refine integral_mono ((hn _).bc.integrable _) ((hn k).bc.sq.integrable _) fun x => ?_
        dsimp only
        rcases le_total (g x) (2 ^ (k + 1) * η) with h3 | h3
        · rw [hz _ _ h3]
          exact sq_nonneg _
        · rw [ho k x h3, one_pow]
          exact (hI _ x).2
      have h3 := hF (F k) (hn k) (hI k) ((measureReal_mono fun x hx => ?_).trans (hm η hη))
      · have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity : (0 : ℝ) ≤ 4 ^ (k + 1))
        change 4 ^ (k + 1) * _ ≤ 4 ^ k * _ / 2 + 4 * Q * (4 ^ k * _)
        refine h4.trans (le_of_eq ?_)
        rw [pow_succ]
        ring
      · change η ≤ g x
        by_contra! h4
        refine hx (hz k x (h4.le.trans ?_))
        exact le_mul_of_one_le_left hη.le (one_le_pow₀ one_le_two)
    have hsum (N : ℕ) : ∑ k ∈ Finset.range N, c k + 2 * c N ≤
        2 * c 0 + 8 * Q * ∑ k ∈ Finset.range N, e k := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have := hstep N
        linarith
    have hc1 : c 0 ≤ 1 := by
      have h2 := integral_mono ((hn 0).bc.integrable μ) (integrable_const (1 : ℝ))
        fun x => (hI 0 x).2
      simpa [c] using h2
    have hpt (N : ℕ) (x : E) (hx : g x ≤ 2 ^ (N + 1) * η) : max (g x) 0 ^ 2 ≤
        η ^ 2 * 4 + ∑ k ∈ Finset.range N, η ^ 2 * 16 * 4 ^ k * F k x := by
      induction N with
      | zero =>
        have h2 : max (g x) 0 ≤ 2 * η := max_le (by simpa using hx) (by positivity)
        have h3 := pow_le_pow_left₀ (le_max_right _ _) h2 2
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        linarith
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have h2 : 0 ≤ η ^ 2 * 16 * 4 ^ N * F N x := mul_nonneg (by positivity) (hI N x).1
        rcases le_total (g x) (2 ^ (N + 1) * η) with h3 | h3
        · linarith [ih h3]
        · have h4 : 0 ≤ ∑ k ∈ Finset.range N, η ^ 2 * 16 * 4 ^ k * F k x :=
            Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hI k x).1
          have h5 := pow_le_pow_left₀ (le_max_right _ _)
            (max_le hx (by positivity : (0 : ℝ) ≤ 2 ^ (N + 1 + 1) * η)) 2
          rw [ho N x h3]
          have h6 : (2 ^ (N + 1 + 1) * η) ^ 2 = η ^ 2 * 16 * 4 ^ N * 1 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
            ring
          rw [h6] at h5
          have := sq_nonneg η
          linarith
    have hsi : Integrable (fun x => ∑ k ∈ Finset.range N, η ^ 2 * 16 * 4 ^ k * F k x) μ :=
      integrable_finsetSum (Finset.range N) fun k _ =>
        ((hn k).bc.integrable μ).const_mul (η ^ 2 * 16 * 4 ^ k)
    have hsi' : Integrable (fun x => η ^ 2 * 4 +
        ∑ k ∈ Finset.range N, η ^ 2 * 16 * 4 ^ k * F k x) μ := (integrable_const _).add hsi
    have hint := integral_mono (hmb.sq.integrable μ) hsi' fun x => hpt N x (by
      have h2 := (le_abs_self _).trans (hM x)
      rw [div_le_iff₀ hη] at hN
      refine h2.trans (hN.trans ?_)
      rw [pow_succ]
      have := hs N
      linarith)
    have e1 : ∫ x, η ^ 2 * 4 + ∑ k ∈ Finset.range N, η ^ 2 * 16 * 4 ^ k * F k x ∂μ =
        η ^ 2 * 4 + η ^ 2 * 16 * ∑ k ∈ Finset.range N, c k := by
      rw [integral_add (integrable_const _) hsi, integral_finsetSum _ fun k _ =>
        ((hn k).bc.integrable μ).const_mul _]
      simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by simp only [c]; ring
    rw [e1] at hint
    -- the energies of the layers add up
    have hen : η ^ 2 * ∑ k ∈ Finset.range N, e k ≤ L ^ 2 * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ := by
      have h2 : η ^ 2 * ∑ k ∈ Finset.range N, e k =
          ∫ x, ∑ k ∈ Finset.range N, η ^ 2 * 4 ^ k * ‖fderiv ℝ (F k) x‖ ^ 2 ∂μ := by
        rw [integral_finsetSum _ fun k _ => ((hn k).normSq.integrable μ).const_mul _,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul]
        simp only [e]
        ring
      rw [h2, ← integral_const_mul]
      refine integral_mono (integrable_finsetSum _ fun k _ =>
        ((hn k).normSq.integrable μ).const_mul _) ((hg.normSq.integrable μ).const_mul _) fun x => ?_
      dsimp only
      have h3 (k : ℕ) : η ^ 2 * 4 ^ k * ‖fderiv ℝ (F k) x‖ ^ 2 =
          deriv smoothTransition (g x / (2 ^ k * η) - 1) ^ 2 * ‖fderiv ℝ g x‖ ^ 2 := by
        rw [layer_fderiv hg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
          ← pow_mul, mul_comm k 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
        field_simp
      simp_rw [h3]
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right (sum_le_of_single (sq_nonneg L) (fun k _ => ?_)
        fun i _ j _ hi hj => ?_) (sq_nonneg _)
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb _) 2
      · have h4 (k : ℕ) (hk : deriv smoothTransition (g x / (2 ^ k * η) - 1) ^ 2 ≠ 0) :
            2 ^ k * η < g x ∧ g x < 2 ^ (k + 1) * η := by
          have hk' := (pow_ne_zero_iff two_ne_zero).mp hk
          constructor
          · by_contra! h5
            refine hk' (h0 _ ?_)
            rw [sub_nonpos]
            exact (div_le_one (hs k)).mpr h5
          · by_contra! h5
            refine hk' (h1 _ ?_)
            rw [le_sub_iff_add_le, le_div_iff₀ (hs k)]
            rw [pow_succ] at h5
            linarith
        have h5 (i j : ℕ) (hi : 2 ^ i * η < g x) (hj : g x < 2 ^ (j + 1) * η) : i ≤ j := by
          have h6 := lt_of_mul_lt_mul_right (hi.trans hj) hη.le
          have := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp h6
          omega
        exact le_antisymm (h5 i j (h4 i hi).1 (h4 j hj).2) (h5 j i (h4 j hj).1 (h4 i hi).2)
    have h2 := hsum N
    have h3 := hc0 N
    have h4 : ∑ k ∈ Finset.range N, c k ≤ 2 + 8 * Q * ∑ k ∈ Finset.range N, e k := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ η ^ 2 * 16)
    have h6 := mul_le_mul_of_nonneg_left hen (by positivity : 0 ≤ 128 * Q)
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h2 := key (√(ε / 36)) (by positivity)
  rw [sq_sqrt (by positivity)] at h2
  linarith

/-- For a bounded continuous function there is `m` such that `{η ≤ f - m}` and `{η ≤ m - f}` have
measure at most `1 / 2` for every `η > 0`. -/
private lemma approx_median (hf : BddCont f) : ∃ m : ℝ, ∀ η > 0, μ.real {x | η ≤ f x - m} ≤ 1 / 2 ∧
    μ.real {x | η ≤ m - f x} ≤ 1 / 2 := by
  obtain ⟨M, hM⟩ := hf.2
  let T := {t : ℝ | μ.real {x | t < f x} ≤ 1 / 2}
  have hne : T.Nonempty := ⟨M, by
    have : {x | M < f x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (le_abs_self _).trans (hM x)
    change μ.real {x | M < f x} ≤ 1 / 2
    rw [this]
    simp⟩
  have hbd : BddBelow T := ⟨-M, fun t ht => by
    by_contra! h
    have h1 : {x | t < f x} = univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact h.trans_le (neg_le_of_abs_le (hM x))
    change μ.real {x | t < f x} ≤ 1 / 2 at ht
    rw [h1, probReal_univ] at ht
    norm_num at ht⟩
  refine ⟨sInf T, fun η hη => ⟨?_, ?_⟩⟩
  · obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf T < sInf T + η by linarith)
    refine le_trans (measureReal_mono fun x hx => ?_) ht
    have hx : η ≤ f x - sInf T := hx
    change t < f x
    linarith
  · have h1 : sInf T - η ∉ T := notMem_of_lt_csInf (by linarith) hbd
    have h2 : 1 / 2 < μ.real {x | sInf T - η < f x} := not_le.mp h1
    have h3 : {x | η ≤ sInf T - f x} = {x | sInf T - η < f x}ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
      constructor <;> intro h <;> linarith
    rw [h3, measureReal_compl (measurableSet_lt measurable_const hf.1.measurable), probReal_univ]
    linarith

/-- **Poincaré inequality from functions with small support.** If every bounded `C¹` function `F`
with bounded derivative, values in `[0, 1]` and support of measure at most `1 / 2` satisfies
`∫ F² ≤ (∫ F) / 8 + Q ∫ ‖∇ F‖²`, then `μ` satisfies the Poincaré inequality with constant
`256 Q L²` for bounded `C¹` functions with bounded derivative. -/
private theorem poincare_of_small (hb : ∀ x, |deriv smoothTransition x| ≤ L)
    (h0 : ∀ x ≤ 0, deriv smoothTransition x = 0)
    (h1 : ∀ x, 1 ≤ x → deriv smoothTransition x = 0) (hQ : 0 ≤ Q)
    (hF : ∀ F : E → ℝ, Nice F → (∀ x, F x ∈ Icc (0 : ℝ) 1) → μ.real {x | F x ≠ 0} ≤ 1 / 2 →
      ∫ x, F x ^ 2 ∂μ ≤ (∫ x, F x ∂μ) / 8 + Q * ∫ x, ‖fderiv ℝ F x‖ ^ 2 ∂μ)
    (hf : Nice f) : Var[f; μ] ≤ 256 * Q * L ^ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  obtain ⟨m, hm⟩ := approx_median (μ := μ) hf.bc
  have hn1 : Nice (fun x => f x - m) := by
    obtain ⟨B, hB⟩ := hf.2.2
    exact ⟨hf.1.sub contDiff_const, (hf.bc.sub (BddCont.const m)).2, B, fun x => by
      rw [fderiv_sub_const]
      exact hB x⟩
  have hn2 : Nice (fun x => m - f x) := by
    obtain ⟨B, hB⟩ := hf.2.2
    exact ⟨contDiff_const.sub hf.1, ((BddCont.const m).sub hf.bc).2, B, fun x => by
      rw [fderiv_const_sub, norm_neg]
      exact hB x⟩
  have h2 := layered hb h0 h1 hQ hF hn1 fun η hη => (hm η hη).1
  have h3 := layered hb h0 h1 hQ hF hn2 fun η hη => (hm η hη).2
  simp only [fderiv_sub_const, fderiv_const_sub, norm_neg] at h2 h3
  have h4 (x : E) : (f x - m) ^ 2 = max (f x - m) 0 ^ 2 + max (m - f x) 0 ^ 2 := by
    rcases le_total (f x) m with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  have hmb {g : E → ℝ} (hg : BddCont g) : BddCont (fun x => max (g x) 0) := by
    obtain ⟨M, hM⟩ := hg.2
    refine ⟨hg.1.max continuous_const, M, fun x => ?_⟩
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hM x)) ((norm_nonneg _).trans (hM x))
  calc Var[f; μ] = Var[fun x => f x - m; μ] :=
        (variance_sub_const hf.bc.1.aestronglyMeasurable m).symm
    _ ≤ ∫ x, (f x - m) ^ 2 ∂μ := variance_le_expectation_sq hn1.bc.1.aestronglyMeasurable
    _ = (∫ x, max (f x - m) 0 ^ 2 ∂μ) + ∫ x, max (m - f x) 0 ^ 2 ∂μ := by
        simp_rw [h4]
        exact integral_add ((hmb hn1.bc).sq.integrable _) ((hmb hn2.bc).sq.integrable _)
    _ ≤ _ := by linarith

/-- The hypothesis of `poincare_of_small`, with `Q = 10⁶ h`, from the reverse Hölder inequality, a
weak Poincaré inequality and numerical conditions on the parameters. -/
private lemma small_support (hμ : Prior μ) (hh : 0 < h) (hG0 : 0 ≤ G) (hG : G ^ 2 * h = 1)
    (hR : ∀ m w, LogSlope (G / 2) m w → ∫ x, w x ^ 2 ∂μ ≤ 96 * (∫ x, w x ∂μ) ^ 2)
    (hW : WeakPoincare μ K ε) (hK0 : 0 ≤ K) (hK : K * G ^ 2 ≤ 1 / 2) (hε : ε * G ^ 2 ≤ 1 / 10 ^ 7)
    (hf : Nice f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hs : μ.real {x | f x ≠ 0} ≤ 1 / 2) :
    ∫ x, f x ^ 2 ∂μ ≤ (∫ x, f x ∂μ) / 8 + 10 ^ 6 * h * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  have hE : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hE' : 0 ≤ 10 ^ 6 * h * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by positivity
  rcases le_or_gt (∫ x, f x ^ 2 ∂μ) ((∫ x, f x ∂μ) / 8) with h1 | h1
  · linarith
  have ha0 : 0 ≤ ∫ x, f x ∂μ := integral_nonneg fun x => (h01 x).1
  have hba : ∫ x, f x ^ 2 ∂μ ≤ ∫ x, f x ∂μ :=
    integral_mono (hf.bc.sq.integrable _) (hf.bc.integrable _) fun x => by
      have := h01 x
      dsimp only
      nlinarith [this.1, this.2]
  have ha : 0 < ∫ x, f x ∂μ := by
    rcases ha0.eq_or_lt with h2 | h2
    · rw [← h2] at h1 hba
      linarith
    · exact h2
  let S := {x : E | f x ≠ 0}
  have hS : MeasurableSet S := (measurableSet_singleton (0 : ℝ)).compl.preimage
    hf.bc.1.measurable
  have hcs : (∫ x, f x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * μ.real S := by
    refine sq_le_of_quad fun t => ?_
    have h2 : 0 ≤ ∫ x, (f x ^ 2 - 2 * t * f x) + S.indicator (fun _ => t ^ 2) x ∂μ :=
      integral_nonneg fun x => by
        by_cases hx : x ∈ S
        · have := sq_nonneg (f x - t)
          rw [Pi.zero_apply, indicator_of_mem hx]
          linarith
        · have : f x = 0 := not_not.mp hx
          simp [indicator_of_notMem hx, this]
    rwa [integral_add ((hf.bc.sq.sub (hf.bc.const_mul (2 * t))).integrable _)
      ((integrable_const _).indicator hS), integral_sub (hf.bc.sq.integrable _)
      ((hf.bc.const_mul _).integrable _), integral_const_mul, integral_indicator_const _ hS,
      smul_eq_mul, mul_comm (μ.real S)] at h2
  have h2 := small_support_energy hμ hh hG0 hG hR hW hK0 hK hε hf h01 ha h1.le (hcs.trans (by
    have := mul_le_mul_of_nonneg_left hs (integral_nonneg (μ := μ) fun x => sq_nonneg (f x))
    linarith))
  rw [div_lt_iff₀ (by norm_num)] at h2
  linarith

end MathlibExt.Probability.ThinShell

end

/-! ### Removal of the boundedness assumptions -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace ENNReal ContDiff
open MathlibExt.Probability.KLS MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {C : ℝ}
  {f g u w : EuclideanSpace ℝ (Fin n) → ℝ}

/-- For `r ≥ 1`, a smooth function with values in `[0, 1]` that equals one where `‖x‖ ≤ r` and
vanishes where `2 r² ≤ ‖x‖²`. -/
private noncomputable def cutoff (r : ℝ) (x : E) : ℝ := smoothTransition (2 - (r ^ 2)⁻¹ * ‖x‖ ^ 2)

private lemma cutoff_facts {L : ℝ} (hL : 0 < L) (hb : ∀ x, |deriv smoothTransition x| ≤ L)
    (h0 : ∀ x ≤ 0, deriv smoothTransition x = 0)
    (h1 : ∀ x, 1 ≤ x → deriv smoothTransition x = 0) {r : ℝ} (hr : 1 ≤ r) :
    ContDiff ℝ 1 (cutoff (n := n) r) ∧ HasCompactSupport (cutoff (n := n) r) ∧
      (∀ x : E, ‖fderiv ℝ (cutoff r) x‖ ≤ 4 * L) ∧
      ∀ x : E, ‖x‖ ≤ r → cutoff r x = 1 ∧ fderiv ℝ (cutoff r) x = 0 := by
  have hr0 : 0 < r := by linarith
  have hd (x : E) : fderiv ℝ (cutoff r) x =
      deriv smoothTransition (2 - (r ^ 2)⁻¹ * ‖x‖ ^ 2) • -((r ^ 2)⁻¹ • 2 • innerSL ℝ x) :=
    ((transition_diff _).comp_hasFDerivAt x
      ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (r ^ 2)⁻¹).const_sub 2)).fderiv
  refine ⟨?_, ?_, fun x => ?_, fun x hx => ?_⟩
  · exact smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 * r)) fun x hx => ?_
    have hx : 2 * r < ‖x‖ := by simpa using hx
    refine smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [hd, norm_smul, norm_neg, norm_smul, Real.norm_eq_abs]
    have h2 : ‖2 • innerSL ℝ x‖ = 2 * ‖x‖ := by
      rw [two_nsmul, ← two_smul ℝ, norm_smul, innerSL_apply_norm]
      simp
    rw [h2, Real.norm_of_nonneg (by positivity)]
    by_cases h3 : 2 - (r ^ 2)⁻¹ * ‖x‖ ^ 2 ≤ 0
    · rw [h0 _ h3, abs_zero, zero_mul]
      positivity
    · have h4 : ‖x‖ ≤ 2 * r := by
        rw [sub_nonpos, inv_mul_eq_div, le_div_iff₀ (by positivity), not_le] at h3
        nlinarith [norm_nonneg x]
      have h5 : (r ^ 2)⁻¹ * (2 * ‖x‖) ≤ 4 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        nlinarith
      calc _ ≤ L * 4 := mul_le_mul (hb _) h5 (by positivity) hL.le
        _ = _ := mul_comm _ _
  · have h2 : 1 ≤ 2 - (r ^ 2)⁻¹ * ‖x‖ ^ 2 := by
      have h3 : (r ^ 2)⁻¹ * ‖x‖ ^ 2 ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact pow_le_pow_left₀ (norm_nonneg _) hx 2
      linarith
    refine ⟨smoothTransition.one_of_one_le h2, ?_⟩
    rw [hd, h1 _ h2, zero_smul]

/-- A Poincaré inequality for bounded `C¹` functions with bounded derivative gives a smooth
Poincaré bound, by multiplication with cutoffs. -/
private theorem smooth_of_nice [IsProbabilityMeasure μ] (hC : 0 ≤ C)
    (hP : ∀ f : E → ℝ, Nice f → Var[f; μ] ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) :
    IsSmoothPoincareBound μ (ENNReal.ofReal C) := by
  intro f hf hi hi2 hiE
  obtain ⟨L, hL, hb, h0, h1⟩ := transition_deriv
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  let χ (k : ℕ) : E → ℝ := cutoff ((k : ℝ) + 1)
  have hχ (k : ℕ) := cutoff_facts (n := n) hL hb h0 h1 (r := (k : ℝ) + 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hχ01 (k x) : χ k x ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  let u (k : ℕ) (x : E) := χ k x * f x
  have hu (k) : ContDiff ℝ 1 (u k) := (hχ k).1.mul hf1
  have hud (k x) : fderiv ℝ (u k) x = χ k x • fderiv ℝ f x + f x • fderiv ℝ (χ k) x :=
    (((hχ k).1.differentiable_one x).hasFDerivAt.mul (hf1.differentiable_one x).hasFDerivAt).fderiv
  have hun (k) : Nice (u k) := by
    have hs : HasCompactSupport (u k) := (hχ k).2.1.mul_right
    exact ⟨hu k, (hu k).continuous.bounded_above_of_compact_support hs,
      ((hu k).continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hs.fderiv ℝ)⟩
  have hev (x : E) : ∀ᶠ k : ℕ in atTop, u k x = f x ∧ fderiv ℝ (u k) x = fderiv ℝ f x := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk : (N : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨h2, h3⟩ := (hχ k).2.2.2 x (by linarith)
    refine ⟨?_, ?_⟩
    · change χ k x * f x = f x
      rw [show χ k x = 1 from h2, one_mul]
    · rw [hud, show χ k x = 1 from h2, show fderiv ℝ (χ k) x = 0 from h3, one_smul, smul_zero,
        add_zero]
  have hle (k x) : ‖u k x‖ ≤ ‖f x‖ := by
    change ‖χ k x * f x‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (hχ01 k x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 k x).2
  have t1 : Tendsto (fun k => ∫ x, u k x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun k => (hu k).continuous.aestronglyMeasurable) hi.norm (fun k => ae_of_all _ (hle k))
      (ae_of_all _ fun x => ?_)
    exact tendsto_const_nhds.congr' ((hev x).mono fun k hk => hk.1.symm)
  have t2 : Tendsto (fun k => ∫ x, u k x ^ 2 ∂μ) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => f x ^ 2)
      (fun k => ((hu k).continuous.pow 2).aestronglyMeasurable) hi2 (fun k => ae_of_all _
      fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_pow, ← sq_abs (f x), ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (hle k x) 2
    · exact tendsto_const_nhds.congr' ((hev x).mono fun k hk => by dsimp only; rw [hk.1])
  have t3 : Tendsto (fun k => ∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => 2 * ‖fderiv ℝ f x‖ ^ 2 + 2 * (4 * L) ^ 2 * f x ^ 2)
      (fun k => (((hu k).continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable)
      ((hiE.const_mul 2).add (hi2.const_mul _)) (fun k => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [norm_pow, norm_norm, hud]
      have h2 : ‖χ k x • fderiv ℝ f x + f x • fderiv ℝ (χ k) x‖ ≤
          ‖fderiv ℝ f x‖ + 4 * L * |f x| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (hχ01 k x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 k x).2
        · rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hχ k).2.2.1 x) (abs_nonneg _)
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
      rw [← sq_abs (f x)]
      nlinarith [sq_nonneg (‖fderiv ℝ f x‖ - 4 * L * |f x|)]
    · exact tendsto_const_nhds.congr' ((hev x).mono fun k hk => by dsimp only; rw [hk.2])
  have hm : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq hf1.continuous.aestronglyMeasurable).mpr hi2
  have key : Var[f; μ] ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
    rw [variance_eq_sub hm]
    refine le_of_tendsto_of_tendsto' (t2.sub (t1.pow 2)) (t3.const_mul C) fun k => ?_
    have := hP _ (hun k)
    rwa [variance_eq_sub ((hun k).bc.memLp _)] at this
  have hci : Integrable (fun x => (f x - ∫ y, f y ∂μ) ^ 2) μ :=
    (hm.sub (memLp_const (∫ y, f y ∂μ))).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hci (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hiE (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  rwa [variance_eq_integral hf1.continuous.aemeasurable] at key

end MathlibExt.Probability.ThinShell

end

/-! ### The choice of parameters -/

section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory RealInnerProductSpace ENNReal ContDiff
open MathlibExt.Probability.KLS MathlibExt.Probability.KLS.Reverse

namespace MathlibExt.Probability.ThinShell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))}

private lemma flowCoef_facts (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    768 ≤ flowCoef n β ∧ flowCoef n β ≤ 768 * log n + 1152 + 108 * β := by
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  let m := ⌈2 * log n⌉₊
  have hm : (m : ℝ) ≤ 2 * log n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  let P : ℝ := ((m + 2 : ℕ) : ℝ)
  have hP : P = m + 2 := by unfold P; push_cast; ring
  have hP2 : 2 ≤ P := by rw [hP]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1 : 32 * P ≤ √(1024 * P ^ 2 + 72 * β ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg β]
  have h2 : √(1024 * P ^ 2 + 72 * β ^ 2) ≤ 32 * P + 9 * β := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ P) hβ, sq_nonneg β]
  change 768 ≤ 12 * √(1024 * P ^ 2 + 72 * β ^ 2) ∧ 12 * √(1024 * P ^ 2 + 72 * β ^ 2) ≤ _
  constructor
  · linarith
  · linarith

/-- The Poincaré inequality with constant proportional to `log n` for an isotropic log-concave law
on `ℝⁿ`, `n ≥ 2`, and bounded `C¹` functions with bounded derivative. Here `L` bounds the
derivative of the smooth transition function. -/
private lemma poincare_isotropic {L : ℝ} (hb : ∀ x, |deriv smoothTransition x| ≤ L)
    (h0 : ∀ x ≤ 0, deriv smoothTransition x = 0)
    (h1 : ∀ x, 1 ≤ x → deriv smoothTransition x = 0) (hμ : IsIsotropicLogConcave μ) (hn : 2 ≤ n)
    {f : E → ℝ} (hf : Nice f) :
    Var[f; μ] ≤ 256 * 10 ^ 11 * L ^ 2 * log n * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  have hprob := hμ.1
  have hprior := prior_of_isotropic hμ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hlog2 : 0.6931471803 < log 2 := Real.log_two_gt_d9
  have hlog : log 2 ≤ log n := log_le_log two_pos hn2
  have hlogn : log n ≤ n - 1 := log_le_sub_one_of_pos (by linarith)
  let β := 400 * log n
  have hβ : 0 < β := by unfold β; linarith
  let β' := 160 * (n : ℝ)
  have hβ' : 0 < β' := by unfold β'; linarith
  obtain ⟨hK1, hK2⟩ := flowCoef_facts n hβ.le
  obtain ⟨hK1', hK2'⟩ := flowCoef_facts n hβ'.le
  have hW := weakPoincare_isotropic hμ hn0 hβ
  have hW' := weakPoincare_isotropic hμ hn0 hβ'
  set K := flowCoef n β
  set K' := flowCoef n β'
  have hK0 : 0 < K := by linarith
  have hK0' : 0 < K' := by linarith
  have hKle : K ≤ 50000 * log n := by unfold β at hK2; linarith
  have hKle' : K' ≤ 20000 * n := by unfold β' at hK2'; linarith
  let h := 2 * K
  have hh : 0 < h := by positivity
  let G := (√h)⁻¹
  have hG0 : 0 ≤ G := by positivity
  have hG2 : G ^ 2 = h⁻¹ := by unfold G; rw [inv_pow, sq_sqrt hh.le]
  have hGh : G ^ 2 * h = 1 := by rw [hG2, inv_mul_cancel₀ hh.ne']
  have hKG : K * G ^ 2 ≤ 1 / 2 := by
    rw [hG2]
    unfold h
    field_simp
    exact le_rfl
  have hG2le : G ^ 2 ≤ 1 / 1536 := by
    rw [hG2, one_div]
    exact inv_anti₀ (by norm_num) (by unfold h; linarith)
  have hG24 : G ≤ 1 / 24 := by
    refine le_of_sq_le_sq (hG2le.trans (by norm_num)) (by norm_num)
  let M := exp (4 * (n : ℝ))
  let N := 300 * n ^ 2
  let v := 30000 * (n : ℝ) ^ 2
  have hv : 0 < v := by unfold v; positivity
  have hvN : 8 + 96 * (N : ℝ) ≤ v := by
    unfold v N
    push_cast
    nlinarith
  -- the error at the first level
  have he1 : 128 * n * exp (-(β / 10)) ≤ 1 / (10 ^ 8 * n ^ 4) := by
    have h2 : exp (-(β / 10)) = ((n : ℝ) ^ 40)⁻¹ := by
      rw [exp_neg]
      congr 1
      rw [show β / 10 = (40 : ℕ) * log n by unfold β; push_cast; ring, exp_nat_mul,
        exp_log (by linarith)]
    rw [h2, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (2 : ℝ) ^ 35 ≤ (n : ℝ) ^ 35 := pow_le_pow_left₀ two_pos.le hn2 35
    have h4 : (n : ℝ) ^ 40 = n ^ 35 * n ^ 5 := by rw [← pow_add]
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (n : ℝ) ^ 5)
    have h6 : (0 : ℝ) ≤ n ^ 5 := by positivity
    have h7 : 128 * (n : ℝ) * (10 ^ 8 * (n : ℝ) ^ 4) = 128 * 10 ^ 8 * (n : ℝ) ^ 5 := by ring
    have h8 : 128 * 10 ^ 8 * (n : ℝ) ^ 5 ≤ 2 ^ 35 * (n : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_right (by norm_num) h6
    linarith
  have hε0 : 0 ≤ 128 * n * exp (-(β / 10)) := by positivity
  have hεv : 128 * n * exp (-(β / 10)) * (G * v) ^ 2 ≤ 1 / 2 := by
    have h2 : (G * v) ^ 2 ≤ 1 / 1536 * (9 * 10 ^ 8 * n ^ 4) := by
      rw [mul_pow]
      refine mul_le_mul hG2le (le_of_eq ?_) (sq_nonneg _) (by norm_num)
      unfold v
      ring
    refine (mul_le_mul he1 h2 (sq_nonneg _) (by positivity)).trans ?_
    have h3 : (n : ℝ) ≠ 0 := by linarith
    field_simp
    norm_num
  have hεG : 128 * n * exp (-(β / 10)) * G ^ 2 ≤ 1 / 10 ^ 7 := by
    have h2 : 1 / (10 ^ 8 * (n : ℝ) ^ 4) ≤ 1 / 10 ^ 8 := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    refine (mul_le_mul (he1.trans h2) hG2le (sq_nonneg _) (by positivity)).trans (by norm_num)
  -- the error at the second level
  have hε' : 128 * n * exp (-(β' / 10)) * (G * (2 * M)) ^ 2 ≤ 1 / 2 := by
    have h2 : (G * (2 * M)) ^ 2 ≤ 4 * exp (8 * n) := by
      rw [mul_pow, mul_pow]
      have h3 : M ^ 2 = exp (8 * n) := by
        unfold M
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [h3]
      refine (mul_le_mul_of_nonneg_right hG2le (by positivity)).trans ?_
      have := exp_pos (8 * (n : ℝ))
      linarith
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    have h3 : exp (-(β' / 10)) * exp (8 * n) = exp (-(8 * n)) := by
      rw [← exp_add]
      congr 1
      unfold β'
      ring
    have h4 : 1024 * (n : ℝ) ≤ exp (8 * n) := by
      have h5 : (1024 : ℝ) ≤ exp (7 * n) := by
        have h6 : (2 : ℝ) ≤ exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
        have h7 := pow_le_pow_left₀ two_pos.le h6 10
        rw [← exp_nat_mul] at h7
        refine le_trans (by norm_num) (h7.trans (exp_le_exp.mpr ?_))
        push_cast
        linarith
      have h6 : (n : ℝ) ≤ exp n := by linarith [add_one_le_exp (n : ℝ)]
      calc 1024 * (n : ℝ) ≤ exp (7 * n) * exp n :=
            mul_le_mul h5 h6 (by positivity) (exp_pos _).le
        _ = _ := by rw [← exp_add]; ring_nf
    calc 128 * n * exp (-(β' / 10)) * (4 * exp (8 * n)) =
          512 * n * (exp (-(β' / 10)) * exp (8 * n)) := by ring
      _ = 512 * n * exp (-(8 * n)) := by rw [h3]
      _ ≤ 1 / 2 := by
          rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
          linarith
  -- the number of steps
  have hN : 2 * M ≤ (1 + h / (2 * K')) ^ N := by
    let r := 1 / (27 * (n : ℝ))
    have hr0 : 0 < r := by unfold r; positivity
    have hr1 : r ≤ 1 := by
      unfold r
      rw [div_le_one (by positivity)]
      linarith
    have h2 : r ≤ h / (2 * K') := by
      unfold r h
      rw [mul_div_mul_left _ _ two_ne_zero, div_le_div_iff₀ (by positivity) hK0', one_mul]
      have := mul_le_mul_of_nonneg_right hK1 (by positivity : 0 ≤ 27 * (n : ℝ))
      linarith
    have h3 : exp (r / 2) ≤ 1 + r := by
      have h4 := Real.exp_bound_div_one_sub_of_interval (x := r / 2) (by positivity)
        (by linarith)
      refine h4.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc 2 * M ≤ exp 1 * M :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) Real.exp_one_gt_d9.le)
            (exp_pos _).le
      _ = exp (1 + 4 * n) := by rw [exp_add]
      _ ≤ exp (N * (r / 2)) := by
          refine exp_le_exp.mpr ?_
          have h4 : (N : ℝ) * (r / 2) = 50 / 9 * n := by
            unfold N r
            push_cast
            field_simp
            ring
          rw [h4]
          linarith
      _ = exp (r / 2) ^ N := exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (h3.trans (by linarith)) N
  have hR := fun m w (hw : LogSlope (G / 2) m w) =>
    reverse_holder hprior hh hG0 hGh.le hv (exp_pos (4 * (n : ℝ))) hW hK0.le hKG hεv hW' hK0' hε' N
      hN hvN (fun m u hu hu1 => mass_at_height hμ hn0 hG0 hG24 hu hu1) hw
  have hfin := poincare_of_small hb h0 h1 (Q := 10 ^ 6 * h) (by positivity)
    (fun F hF h01 hs => small_support hprior hh hG0 hGh hR hW hK0.le hKG hεG hF h01 hs) hf
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _))
  have h2 : 256 * (10 ^ 6 * h) * L ^ 2 = 512 * 10 ^ 6 * L ^ 2 * K := by unfold h; ring
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left hKle (by positivity : 0 ≤ 512 * 10 ^ 6 * L ^ 2)
  linarith

end MathlibExt.Probability.ThinShell

namespace MathlibExt.Probability.KLS

open MathlibExt.Probability.ThinShell

/-- **Klartag's square-root-logarithmic bound on the KLS constant.** There is a real $C > 0$ such
that for every integer $n \ge 2$ the dimensional KLS constant $\psi_n \in [0, \infty]$ satisfies
$\psi_n \le C \sqrt{\log n}$.

Source: Klartag, arXiv:2303.14938v1, Theorem 1.2. -/
public theorem klartag2023_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      dimensionalKlsConstant n ≤ ENNReal.ofReal (C * Real.sqrt (Real.log n)) := by
  obtain ⟨L, hL, hb, h0, h1⟩ := transition_deriv
  refine ⟨3 * √(256 * 10 ^ 11 * L ^ 2), by positivity, fun n hn => ?_⟩
  have hlog : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
  refine sSup_le ?_
  rintro _ ⟨μ, hμ, rfl⟩
  have hprob := hμ.1
  have hp := smooth_of_nice (μ := μ) (C := 256 * 10 ^ 11 * L ^ 2 * log n) (by positivity)
    fun f hf => poincare_isotropic hb h0 h1 hμ hn hf
  refine (inverseCheeger_le (prior_of_isotropic hμ) (by positivity) hp).trans (le_of_eq ?_)
  rw [sqrt_mul (by positivity), ← mul_assoc 3]

end MathlibExt.Probability.KLS

end
