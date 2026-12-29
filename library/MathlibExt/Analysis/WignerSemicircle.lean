/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Wigner semicircle law

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Analysis.WignerSemicircle` —
wigner_semicircle (manifest `manifests/problems/wigner_semicircle.toml`, rev 1, submitter Kim
Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the
`MathlibExt.Analysis.WignerSemicircleWanted` namespace. Mathematical
statements are unchanged. ATLAS changes: the Wigner 1955 source note now says what that paper
proves, Tao's statement of this almost-sure form is cited, and the proved bridge
`semicircleLaw_eq_semicircleReal` to `ProbabilityTheory.semicircleReal` and the resulting
`IsProbabilityMeasure` instance are added; the empirical spectral measure is defined for `n ≥ 1`
only (for `n = 0` it would be the zero measure), with its `IsProbabilityMeasure` instance, so the
sequence of matrices in the theorem is indexed by `n + 1`. ATLAS then proved `wigner_semicircle`
here, moving the file from `WantedExt` to `MathlibExt`. Source: E. Wigner, 'Characteristic vectors of bordered matrices with infinite dimensions', Ann. of Math. (2) 62 (1955) 548–564 (the expected moments of the eigenvalue distribution of random-sign real symmetric matrices, with zero diagonal and off-diagonal entries ±v, converge to the semicircle moments; extended to a wider class in Ann. of Math. 67 (1958)). Pastur's universality extending to all variances with finite second moments: L. Pastur, 'On the spectrum of random matrices', Teor. Mat. Fiz. 10 (1972) 102–112. Listed as §102 in O. Knill, *Some Fundamental Theorems in Mathematics* (https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Distributions.Semicircle
public import MathlibExt.Probability.WignerMatrix

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import MathlibExt.Probability.WignerSemicircle.BoundedEntries
import MathlibExt.Probability.WignerSemicircle.MomentMethod
import MathlibExt.Probability.WignerSemicircle.SpectralMoments
import MathlibExt.Probability.WignerSemicircle.TriangularSLLN
import MathlibExt.Probability.WignerSemicircle.Truncation

@[expose] public section

namespace MathlibExt.Analysis.WignerSemicircleWanted
namespace Analysis
namespace WignerSemicircleProblem

/-!
# Wigner semicircle law

For an iid family `X i j : Ω → ℝ` (`i ≤ j`) of mean-`0`, variance-`1`
random variables, the empirical spectral measure of the rescaled
real-symmetric matrix `W_n / √n` (with `W_n(i, j) = X (min i j) (max i j)`)
converges weakly, almost surely as `n → ∞`, to the **semicircle measure**
on `[−2, 2]` with density `√(4 − x²) / (2π)`. Wigner 1955 proved
convergence of the expected moments for random-sign symmetric
matrices; Pastur 1972 extended it to entry laws with finite
second moments. §102 in Knill's *Some Fundamental Theorems in
Mathematics*.
Tao, *Topics in Random Matrix Theory*, Theorem 2.4.2, states this almost-sure form.

Weak convergence is encoded against bounded continuous test functions:
almost surely `∫ f dμ_n → ∫ f dμ_∞` for every bounded continuous `f`.
The integrability hypotheses on the entries are stated explicitly. Mathlib's Bochner integral is `0`
on non-integrable integrands, so a bare `∫ X = 0` would hold for every non-integrable `X`; the
variance identity `∫ X² = 1`, however, already forces `X²` to be integrable (and, with the
measurability hypothesis, `X` as well, since `μ` is a probability measure).
-/

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open MathlibExt.Probability.WignerSemicircle

set_option linter.dupNamespace false in
/-- **Empirical spectral measure of a Hermitian matrix.** Let $n \ge 1$ and let $W$ be a Hermitian
$n \times n$ complex matrix with real eigenvalues $\lambda_1, \dots, \lambda_n$, listed with
multiplicity. The empirical spectral measure of $W$ is the probability measure
$\frac{1}{n} \sum_{j=1}^{n} \delta_{\lambda_j}$ on $\mathbb{R}$, where $\delta_\lambda$ is the
Dirac measure at $\lambda$. -/
noncomputable def empiricalSpectralMeasureHerm {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ j : Fin n, Measure.dirac (hW.eigenvalues j)

set_option linter.dupNamespace false in
/-- The empirical spectral measure of a nonempty Hermitian matrix is a probability measure. -/
instance isProbabilityMeasure_empiricalSpectralMeasureHerm {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) :
    IsProbabilityMeasure (empiricalSpectralMeasureHerm hW) := by
  constructor
  have hn : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [empiricalSpectralMeasureHerm, smul_apply, sum_apply, measure_univ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul,
    ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top n)]

set_option linter.dupNamespace false in
/-- **Semicircle distribution.** The semicircle distribution is the measure $\sigma$ on
$\mathbb{R}$ given by $\sigma(A) = \int_{A \cap [-2, 2]} \frac{\sqrt{4 - x^2}}{2\pi} \, dx$ for
every measurable set $A \subseteq \mathbb{R}$.

Since $\int_{-2}^{2} \sqrt{4 - x^2} \, dx = 2\pi$, it is a probability measure. -/
noncomputable def semicircleLaw : Measure ℝ :=
  (volume.restrict (Set.Icc (-2 : ℝ) 2)).withDensity
    (fun x => ENNReal.ofReal (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)))

set_option linter.dupNamespace false in
/-- The semicircle measure of this problem is the semicircle distribution
`ProbabilityTheory.semicircleReal`, whose moments are the Catalan numbers. -/
theorem semicircleLaw_eq_semicircleReal : semicircleLaw = ProbabilityTheory.semicircleReal :=
  rfl

set_option linter.dupNamespace false in
/-- The semicircle measure is a probability measure. -/
instance isProbabilityMeasure_semicircleLaw : IsProbabilityMeasure semicircleLaw := by
  rw [semicircleLaw_eq_semicircleReal]; infer_instance

section Proof

set_option linter.dupNamespace false

/-- The integral of a measurable function against the image of an empirical spectral measure
under `x ↦ x / c`. -/
private lemma integral_map_empiricalSpectralMeasureHerm {m : ℕ} [NeZero m]
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : W.IsHermitian) (c : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(empiricalSpectralMeasureHerm hW).map (fun x : ℝ => x / c) =
      (m : ℝ)⁻¹ * ∑ j, f (hW.eigenvalues j / c) := by
  have hφ : Measurable fun x : ℝ => x / c := by fun_prop
  have hint : ∀ j : Fin m, Integrable (fun x => f (x / c)) (Measure.dirac (hW.eigenvalues j)) :=
    fun j => integrable_dirac eNorm_lt_top
  rw [integral_map hφ.aemeasurable hf.aestronglyMeasurable, empiricalSpectralMeasureHerm,
    integral_smul_measure, integral_finsetSum_measure fun j _ => hint j]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-- Every measurable function is integrable against the image of an empirical spectral measure
under `x ↦ x / c`. -/
private lemma integrable_map_empiricalSpectralMeasureHerm {m : ℕ} [NeZero m]
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : W.IsHermitian) (c : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable f ((empiricalSpectralMeasureHerm hW).map (fun x : ℝ => x / c)) := by
  have hφ : Measurable fun x : ℝ => x / c := by fun_prop
  rw [integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable, empiricalSpectralMeasureHerm]
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (NeZero.ne m)))
  exact integrable_finsetSum_measure.2 fun j _ => integrable_dirac eNorm_lt_top

/-- The normalized empirical spectral measure of the Wigner matrix of size `n + 1` of an array
`A` at `ω`. -/
private noncomputable abbrev esm {Ω : Type*} (A : ℕ → ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) : Measure ℝ :=
  (empiricalSpectralMeasureHerm (wignerMatrix_isHermitian A (n + 1) ω)).map
    (fun x : ℝ => x / Real.sqrt (n + 1 : ℕ))

private lemma integral_esm {Ω : Type*} (A : ℕ → ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫ x, f x ∂esm A ω n = ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j, f ((wignerMatrix_isHermitian A (n + 1) ω).eigenvalues j / Real.sqrt (n + 1 : ℕ)) :=
  integral_map_empiricalSpectralMeasureHerm _ _ hf

/-- Bounded entries: if the trace moments of the array `Y` converge at `ω` to the semicircle
moments, then so do the integrals of every bounded continuous function against `esm Y ω`. -/
private lemma tendsto_integral_esm_of_traceMoment {Ω : Type*} (Y : ℕ → ℕ → Ω → ℝ) (ω : Ω)
    (hmom : ∀ k : ℕ, 0 < k →
      Tendsto (fun n : ℕ => traceMoment Y n k ω) atTop (𝓝 (∫ x, x ^ k ∂semicircleReal)))
    {f : ℝ → ℝ} (hf : Continuous f) (hfb : ∃ M, ∀ x, ‖f x‖ ≤ M) :
    Tendsto (fun n => ∫ x, f x ∂esm Y ω n) atTop (𝓝 (∫ x, f x ∂semicircleReal)) := by
  refine tendsto_integral_semicircleReal_of_tendsto_moments
    (fun n k => integrable_map_empiricalSpectralMeasureHerm _ _ (by fun_prop)) (fun k => ?_) hf hfb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact tendsto_const_nhds
  · have h := (tendsto_add_atTop_iff_nat 1).2 (hmom k hk)
    refine h.congr fun n => ?_
    rw [← inv_mul_sum_eigenvalues_pow_eq_traceMoment Y (n + 1) hk,
      integral_esm Y ω n (continuous_pow k).measurable]

/-- The deterministic core of the truncation argument. Suppose that for every `m` the integrals
of bounded continuous functions against `esm (Y m) ω` converge to their semicircle integrals, and
that the normalized squared distance between the Wigner matrices of `X` and `Y m` at `ω` converges
to a limit at most `ε m`, where `ε m → 0`. Then the integrals of every bounded continuous function
against `esm X ω` converge to their semicircle integrals. -/
private lemma tendsto_integral_esm_of_approx {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ)
    (Y : ℕ → ℕ → ℕ → Ω → ℝ) (ω : Ω) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hY : ∀ m (f : ℝ → ℝ), Continuous f → (∃ M, ∀ x, ‖f x‖ ≤ M) →
      Tendsto (fun n => ∫ x, f x ∂esm (Y m) ω n) atTop (𝓝 (∫ x, f x ∂semicircleReal)))
    (hS : ∀ m, ∃ s ≤ ε m, Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
      (X (min (i : ℕ) j) (max (i : ℕ) j) ω - Y m (min (i : ℕ) j) (max (i : ℕ) j) ω) ^ 2) atTop
      (𝓝 s))
    {f : ℝ → ℝ} (hf : Continuous f) (hfb : ∃ M, ∀ x, ‖f x‖ ≤ M) :
    Tendsto (fun n => ∫ x, f x ∂esm X ω n) atTop (𝓝 (∫ x, f x ∂semicircleReal)) := by
  refine tendsto_integral_of_forall_lipschitz (fun g hgb hgL => ?_) hf hfb
  obtain ⟨L, hL⟩ := hgL
  have hgm : Measurable g := hL.continuous.measurable
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set η : ℝ := δ / (2 * ((L : ℝ) + 1)) with hη
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  have hη0 : 0 < η := by positivity
  have hLη : (L : ℝ) * η ≤ δ / 2 := by
    calc (L : ℝ) * η ≤ ((L : ℝ) + 1) * η := by gcongr; linarith
      _ = δ / 2 := by rw [hη]; field_simp
  obtain ⟨m, hm⟩ := (hε.eventually (eventually_lt_nhds (pow_pos hη0 2))).exists
  obtain ⟨s, hsε, hs⟩ := hS m
  have h1 := Metric.tendsto_nhds.1 (hY m g hL.continuous hgb) (δ / 2) (by positivity)
  have h2 := ((tendsto_add_atTop_iff_nat 1).2 hs).eventually_lt_const (hsε.trans_lt hm)
  filter_upwards [h1, h2] with n hn1 hn2
  have hcmp := abs_inv_mul_sum_sub_inv_mul_sum_le X (Y m) (n + 1) ω hL
  rw [← integral_esm X ω n hgm, ← integral_esm (Y m) ω n hgm] at hcmp
  have hsqrt : Real.sqrt (((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (X (min (i : ℕ) j) (max (i : ℕ) j) ω - Y m (min (i : ℕ) j) (max (i : ℕ) j) ω) ^ 2) < η :=
    (Real.sqrt_lt' hη0).2 hn2
  rw [Real.dist_eq] at hn1 ⊢
  calc |∫ x, g x ∂esm X ω n - ∫ x, g x ∂semicircleReal|
      ≤ |∫ x, g x ∂esm X ω n - ∫ x, g x ∂esm (Y m) ω n| +
        |∫ x, g x ∂esm (Y m) ω n - ∫ x, g x ∂semicircleReal| := abs_sub_le _ _ _
    _ < (L : ℝ) * η + δ / 2 :=
        add_lt_add_of_le_of_lt (hcmp.trans (mul_le_mul_of_nonneg_left hsqrt.le hL0)) hn1
    _ ≤ δ := by linarith

end Proof

/- **Wigner's semicircle law** (Wigner 1955). For an iid family of
mean-`0`, variance-`1` real random variables, the empirical spectral
measure of the rescaled real-symmetric matrix `W_n / √n` converges
weakly, almost surely, to the semicircle measure on `[−2, 2]`; the
sequence is indexed by `n + 1`, the size of the matrix. -/
set_option linter.dupNamespace false in
/-- **Wigner's semicircle law.** Let $(\Omega, \mu)$ be a probability space and let
$X_{ij} : \Omega \to \mathbb{R}$, for $i, j \in \mathbb{N}$, be measurable functions. Suppose that
the family $(X_{ij})_{i \le j}$ is mutually independent, that all $X_{ij}$ with $i \le j$ have the
same distribution, and that for $i \le j$ the squares $X_{ij}^2$ are integrable (integrability
of $X_{ij}$ follows automatically; dropping explicit integrability of $X_{ij}$ is derived here) with
$\mathbb{E}[X_{ij}] = 0$ and $\mathbb{E}[X_{ij}^2] = 1$. For $n \ge 1$ and $\omega \in \Omega$,
let $W_n(\omega)$ be the $n \times n$ Wigner matrix of $X$, with entries
$X_{\min(i,j)\,\max(i,j)}(\omega)$, and let $L_n(\omega)$ be the empirical spectral measure of
$W_n(\omega) / \sqrt{n}$, that is, the image of the empirical spectral measure of $W_n(\omega)$
under $x \mapsto x / \sqrt{n}$. Then for $\mu$-almost every $\omega$, every bounded continuous
function $f : \mathbb{R} \to \mathbb{R}$ satisfies
$$\int f \, dL_n(\omega) \to \int f \, d\sigma \quad (n \to \infty),$$
where $\sigma$ is the semicircle distribution.

Source: E. Wigner, 'Characteristic vectors of bordered matrices with infinite dimensions', Ann. of
Math. (2) 62 (1955) 548–564 (the expected moments of the eigenvalue distribution of random-sign real
symmetric matrices, with zero diagonal and off-diagonal entries ±v, converge to the semicircle
moments; extended to a wider class in Ann. of Math. 67 (1958)). Pastur's universality extending to
all variances with finite second moments: L. Pastur, 'On the spectrum of random matrices', Teor.
Mat. Fiz. 10 (1972) 102–112. Listed as §102 in O. Knill, *Some Fundamental Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). This almost-sure
form, for i.i.d. upper-triangular entries of mean 0 and variance 1, is T. Tao, *Topics in Random
Matrix Theory*, AMS GSM 132 (2012), Theorem 2.4.2, which allows the diagonal entries a different
law. Via leanprover/lean-eval@38361be, problem `wigner_semicircle`. -/
public theorem wigner_semicircle
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℝ)
    (_hX_meas : ∀ i j, Measurable (X i j))
    (_hX_indep : iIndepFun
      (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (_hX_iid : ∀ i j i' j', i ≤ j → i' ≤ j' →
      ProbabilityTheory.IdentDistrib (X i j) (X i' j') μ μ)
    (_hX_sq_int : ∀ i j, i ≤ j → Integrable (fun ω => (X i j ω) ^ 2) μ)
    (_hX_mean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0)
    (_hX_var : ∀ i j, i ≤ j → ∫ ω, (X i j ω) ^ 2 ∂μ = 1) :
    ∀ᵐ ω ∂μ,
      ∀ (f : ℝ → ℝ), Continuous f → (∃ M, ∀ x, ‖f x‖ ≤ M) →
        Tendsto
          (fun n : ℕ =>
            ∫ x, f x ∂ (empiricalSpectralMeasureHerm
              (wignerMatrix_isHermitian X (n + 1) ω)).map
                (fun x : ℝ => x / Real.sqrt (n + 1 : ℕ)))
          atTop (𝓝 (∫ x, f x ∂semicircleLaw)) := by
  have h00 : (0 : ℕ) ≤ 0 := le_rfl
  have htr : ∀ m : ℕ, ∃ (g : ℝ → ℝ) (B : ℝ), Measurable g ∧ (∀ x, |g x| ≤ B) ∧
      ∫ ω, g (X 0 0 ω) ∂μ = 0 ∧ ∫ ω, g (X 0 0 ω) ^ 2 ∂μ = 1 ∧
      Integrable (fun ω => (X 0 0 ω - g (X 0 0 ω)) ^ 2) μ ∧
      ∫ ω, (X 0 0 ω - g (X 0 0 ω)) ^ 2 ∂μ ≤ 1 / ((m : ℝ) + 1) := fun m =>
    exists_bounded_truncation μ (_hX_meas 0 0) (_hX_sq_int 0 0 h00) (_hX_mean 0 0 h00)
      (_hX_var 0 0 h00) (by positivity)
  choose g B hg_meas hg_bdd hg_mean hg_var hZ_int hZ_le using htr
  -- the truncated arrays `Y m i j = g m (X i j)` have bounded iid entries
  have hA : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ k : ℕ, 0 < k →
      Tendsto (fun n : ℕ => traceMoment (fun i j ω => g m (X i j ω)) n k ω) atTop
        (𝓝 (∫ x, x ^ k ∂semicircleReal)) := by
    intro m
    refine ae_tendsto_traceMoment μ (fun i j ω => g m (X i j ω))
      (fun i j => (hg_meas m).comp (_hX_meas i j))
      (_hX_indep.comp (fun _ => g m) fun _ => hg_meas m)
      (fun i j i' j' hij hij' => (_hX_iid i j i' j' hij hij').comp (hg_meas m))
      (fun i j ω => hg_bdd m _) (fun i j hij => ?_) (fun i j hij => ?_)
    · show ∫ ω, g m (X i j ω) ∂μ = 0
      have h := ((_hX_iid i j 0 0 hij h00).comp (hg_meas m)).integral_eq
      simp only [Function.comp_def] at h
      rw [h, hg_mean]
    · show ∫ ω, g m (X i j ω) ^ 2 ∂μ = 1
      have h := ((_hX_iid i j 0 0 hij h00).comp ((hg_meas m).pow_const 2)).integral_eq
      simp only [Function.comp_def] at h
      rw [h, hg_var]
  -- the squared errors `Z m i j = (X i j - g m (X i j))²` are iid and integrable
  have hS : ∀ m : ℕ, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ *
      ∑ i : Fin n, ∑ j : Fin n, (X (min (i : ℕ) j) (max (i : ℕ) j) ω -
        g m (X (min (i : ℕ) j) (max (i : ℕ) j) ω)) ^ 2) atTop
      (𝓝 (∫ ω, (X 0 0 ω - g m (X 0 0 ω)) ^ 2 ∂μ)) := by
    intro m
    have hφ : Measurable fun x : ℝ => (x - g m x) ^ 2 :=
      (measurable_id.sub (hg_meas m)).pow_const 2
    exact ae_tendsto_inv_sq_mul_sum_sum μ (fun i j ω => (X i j ω - g m (X i j ω)) ^ 2)
      (_hX_indep.comp (fun _ => _) fun _ => hφ)
      (fun i j i' j' hij hij' => (_hX_iid i j i' j' hij hij').comp hφ) (hZ_int m)
  filter_upwards [ae_all_iff.2 hA, ae_all_iff.2 hS] with ω hAω hSω
  intro f hf hfb
  rw [semicircleLaw_eq_semicircleReal]
  exact tendsto_integral_esm_of_approx X (fun m i j ω => g m (X i j ω)) ω
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun m f hf hfb => tendsto_integral_esm_of_traceMoment _ ω (hAω m) hf hfb)
    (fun m => ⟨_, hZ_le m, hSω m⟩) hf hfb

end WignerSemicircleProblem
end Analysis

end MathlibExt.Analysis.WignerSemicircleWanted
