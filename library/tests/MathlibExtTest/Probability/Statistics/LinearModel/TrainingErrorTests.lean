/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LinearModel.TrainingError
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.Concentration.SubgaussianSquareMoment

/-!
# Tests for the noise that a least-squares fit absorbs

On eight equally likely points, three fair signs give white old noise $(s_1, s_2)$ and white fresh
noise $(s_3, s_1 s_2)$ with $\sigma = 1$, uncorrelated with each other. With $n = 2$ targets:

* the projection onto the diagonal spanned by $(1, 1)$ maps $(1, 3)$ to $(2, 2)$, the closest
  point of the diagonal;
* with the mean $m = 0$ and the fit on the diagonal, the mean training error is $1$ and the mean
  error on fresh targets is $3$;
* with $V = 0$, both means are $|m|^2 + 2$; with $V$ the whole plane, they are $0$ and
  $2 n \sigma^2 = 4$;
* the shrunken fit $c P$ on the diagonal has a gap of $2 c$ between the two means;
* from the diagonal to the whole plane the training error never grows, and for $m = (1, -1)$ the
  mean error on fresh targets is smaller with the whole plane.

A standard Gaussian vector of the plane is sub-Gaussian noise with $\sigma = 1$; its first
coordinate $g$ satisfies $\Pr(g^2 \ge 5) \le e^{-1}$, and for $0 \le s < 1/2$ the bound
$E \exp(s g^2) \le 1 / \sqrt{1 - 2 s}$ follows both from the module and from the one-coordinate
theorem.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Statistics.LinearModel.TrainingError

open MeasureTheory ProbabilityTheory Matrix Finset
open MathlibExt.Probability.Statistics.LinearModel.TrainingError
open scoped ENNReal NNReal

/-- The uniform law on eight points. -/
noncomputable def unif8 : Measure (Fin 8) := (8⁻¹ : ℝ≥0∞) • Measure.count

instance : IsProbabilityMeasure unif8 := ⟨by
  simp only [unif8, smul_apply, Measure.count_univ, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- An integral against the uniform law on eight points is the mean of the eight values. -/
theorem integral_unif8 (f : Fin 8 → ℝ) : ∫ k, f k ∂unif8 = (∑ k, f k) / 8 := by
  rw [unif8, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv]
  norm_num
  ring

/-- The sign of the bit `a` of `k`: three fair signs on eight points. -/
def sgn (a : ℕ) (k : Fin 8) : ℝ := if (k.val / 2 ^ a) % 2 = 0 then 1 else -1

/-- The old noise: the first two signs. -/
def oldNoise (k : Fin 8) : Fin 2 → ℝ := ![sgn 0 k, sgn 1 k]

/-- The fresh noise: the third sign and the product of the first two. -/
def freshNoise (k : Fin 8) : Fin 2 → ℝ := ![sgn 2 k, sgn 0 k * sgn 1 k]

/-- The old noise is white with `σ = 1`. -/
theorem isWhiteNoise_oldNoise : IsWhiteNoise unif8 1 oldNoise := by
  refine ⟨fun i => MemLp.of_discrete, fun i => ?_, fun i j => ?_⟩
  · rw [integral_unif8]
    fin_cases i <;> norm_num [oldNoise, sgn, Fin.sum_univ_eight]
  · rw [integral_unif8]
    fin_cases i <;> fin_cases j <;> norm_num [oldNoise, sgn, Fin.sum_univ_eight]

/-- The fresh noise is white with `σ = 1`. -/
theorem isWhiteNoise_freshNoise : IsWhiteNoise unif8 1 freshNoise := by
  refine ⟨fun i => MemLp.of_discrete, fun i => ?_, fun i j => ?_⟩
  · rw [integral_unif8]
    fin_cases i <;> norm_num [freshNoise, sgn, Fin.sum_univ_eight]
  · rw [integral_unif8]
    fin_cases i <;> fin_cases j <;> norm_num [freshNoise, sgn, Fin.sum_univ_eight]

/-- The old and the fresh noise are uncorrelated. -/
theorem cross_oldNoise_freshNoise : ∀ i j, ∫ k, oldNoise k i * freshNoise k j ∂unif8 = 0 := by
  intro i j
  rw [integral_unif8]
  fin_cases i <;> fin_cases j <;>
    norm_num [oldNoise, freshNoise, sgn, Fin.sum_univ_eight]

/-- The unit vector `(1, 1) / √2`, spanning the diagonal of the plane. -/
noncomputable def diag : Fin 1 → Fin 2 → ℝ := fun _ => ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]

/-- The diagonal vector has length one. -/
theorem diag_orthonormal : ∀ k l, diag k ⬝ᵥ diag l = if k = l then 1 else 0 := by
  intro k l
  fin_cases k
  fin_cases l
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  simp only [diag, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  norm_num [h2]

/-- The standard basis of the plane. -/
def basis2 : Fin 2 → Fin 2 → ℝ := fun k => Pi.single k 1

/-- The standard basis is orthonormal. -/
theorem basis2_orthonormal : ∀ k l, basis2 k ⬝ᵥ basis2 l = if k = l then 1 else 0 := by
  intro k l
  fin_cases k <;> fin_cases l <;> simp [basis2, dotProduct, Fin.sum_univ_two]

/-- The projection onto the diagonal maps `(1, 3)` to `(2, 2)`, and no point of the diagonal is
closer to `(1, 3)`. -/
example : projMatrix diag *ᵥ ![1, 3] = ![2, 2] ∧
    ∀ v ∈ Submodule.span ℝ (Set.range diag),
      (![1, 3] - ![2, 2]) ⬝ᵥ (![1, 3] - ![2, 2]) ≤ (![1, 3] - v) ⬝ᵥ (![1, 3] - v) := by
  obtain ⟨-, -, -, hP, -, hproj⟩ := projMatrix_spec diag diag_orthonormal
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  have hval : projMatrix diag *ᵥ ![1, 3] = ![2, 2] := by
    rw [hP]
    ext i
    fin_cases i <;>
      simp [diag, dotProduct, Fin.sum_univ_two] <;> field_simp <;> norm_num [h2]
  refine ⟨hval, fun v hv => ?_⟩
  have := ((hproj ![1, 3]).2 v hv).2
  rwa [hval] at this

/-- On two targets with mean `0`, the fit on the diagonal, `σ = 1` and old and fresh noise
uncorrelated with the same covariance: the mean training error is `1` and the mean error on fresh
targets is `3`. -/
example :
    ∫ k, (0 + oldNoise k - projMatrix diag *ᵥ (0 + oldNoise k)) ⬝ᵥ
      (0 + oldNoise k - projMatrix diag *ᵥ (0 + oldNoise k)) ∂unif8 = 1 ∧
    ∫ k, (0 + freshNoise k - projMatrix diag *ᵥ (0 + oldNoise k)) ⬝ᵥ
      (0 + freshNoise k - projMatrix diag *ᵥ (0 + oldNoise k)) ∂unif8 = 3 := by
  obtain ⟨h1, h2, -, -⟩ := nested_fits isWhiteNoise_oldNoise isWhiteNoise_freshNoise
    cross_oldNoise_freshNoise 0 diag diag_orthonormal diag diag_orthonormal le_rfl
  beta_reduce at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1]
    simp
    norm_num
  · rw [h2]
    simp
    norm_num

/-- With `V = 0` there is no fit: for every mean `m`, the training error and the error on fresh
targets both have mean `‖m‖² + 2`. -/
example (m : Fin 2 → ℝ) :
    ∫ k, (m + oldNoise k - projMatrix (Fin.elim0 : Fin 0 → Fin 2 → ℝ) *ᵥ (m + oldNoise k)) ⬝ᵥ
      (m + oldNoise k - projMatrix (Fin.elim0 : Fin 0 → Fin 2 → ℝ) *ᵥ (m + oldNoise k)) ∂unif8 =
      m ⬝ᵥ m + 2 ∧
    ∫ k, (m + freshNoise k - projMatrix (Fin.elim0 : Fin 0 → Fin 2 → ℝ) *ᵥ (m + oldNoise k)) ⬝ᵥ
      (m + freshNoise k - projMatrix (Fin.elim0 : Fin 0 → Fin 2 → ℝ) *ᵥ (m + oldNoise k))
        ∂unif8 = m ⬝ᵥ m + 2 := by
  have he : ∀ k l : Fin 0, (Fin.elim0 : Fin 0 → Fin 2 → ℝ) k ⬝ᵥ
      (Fin.elim0 : Fin 0 → Fin 2 → ℝ) l = if k = l then 1 else 0 := fun k => Fin.elim0 k
  obtain ⟨h1, h2, -, -⟩ := nested_fits isWhiteNoise_oldNoise isWhiteNoise_freshNoise
    cross_oldNoise_freshNoise m _ he _ he le_rfl
  beta_reduce at h1 h2
  have hP : projMatrix (Fin.elim0 : Fin 0 → Fin 2 → ℝ) = 0 := by simp [projMatrix]
  refine ⟨?_, ?_⟩
  · rw [h1, hP]
    simp
  · rw [h2, hP]
    simp

/-- With `V` the whole plane, the fit is the target itself: the training error has mean `0` and
the error on fresh targets has mean `2 n σ² = 4`, for every mean `m`. -/
example (m : Fin 2 → ℝ) :
    ∫ k, (m + oldNoise k - projMatrix basis2 *ᵥ (m + oldNoise k)) ⬝ᵥ
      (m + oldNoise k - projMatrix basis2 *ᵥ (m + oldNoise k)) ∂unif8 = 0 ∧
    ∫ k, (m + freshNoise k - projMatrix basis2 *ᵥ (m + oldNoise k)) ⬝ᵥ
      (m + freshNoise k - projMatrix basis2 *ᵥ (m + oldNoise k)) ∂unif8 = 4 := by
  obtain ⟨h1, h2, -, -⟩ := nested_fits isWhiteNoise_oldNoise isWhiteNoise_freshNoise
    cross_oldNoise_freshNoise m basis2 basis2_orthonormal basis2 basis2_orthonormal le_rfl
  beta_reduce at h1 h2
  obtain ⟨-, -, -, hP, -, -⟩ := projMatrix_spec basis2 basis2_orthonormal
  have hm : projMatrix basis2 *ᵥ m = m := by
    rw [hP]
    ext i
    fin_cases i <;> simp [basis2, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · rw [h1, hm]
    simp
  · rw [h2, hm]
    simp
    norm_num

/-- The shrunken fit `S = c P` on the diagonal: the error on fresh targets exceeds the training
error by `2 σ² tr S = 2 c` on average. -/
example (c : ℝ) (m : Fin 2 → ℝ) :
    (∫ k, (m + freshNoise k - (c • projMatrix diag) *ᵥ (m + oldNoise k)) ⬝ᵥ
      (m + freshNoise k - (c • projMatrix diag) *ᵥ (m + oldNoise k)) ∂unif8) -
    ∫ k, (m + oldNoise k - (c • projMatrix diag) *ᵥ (m + oldNoise k)) ⬝ᵥ
      (m + oldNoise k - (c • projMatrix diag) *ᵥ (m + oldNoise k)) ∂unif8 = 2 * c := by
  obtain ⟨-, -, h⟩ := smoother_optimism isWhiteNoise_oldNoise isWhiteNoise_freshNoise
    cross_oldNoise_freshNoise m (c • projMatrix diag)
  obtain ⟨-, -, htr, -, -, -⟩ := projMatrix_spec diag diag_orthonormal
  rw [h, trace_smul, htr]
  simp

/-- More features: from the diagonal to the whole plane the training error never grows, and for
the mean `m = (1, -1)`, whose part off the diagonal has squared length `2 > (2 - 1) σ²`, the error
on fresh targets has a smaller mean with the whole plane. -/
example : (∀ k, (![1, -1] + oldNoise k - projMatrix basis2 *ᵥ (![1, -1] + oldNoise k)) ⬝ᵥ
      (![1, -1] + oldNoise k - projMatrix basis2 *ᵥ (![1, -1] + oldNoise k)) ≤
      (![1, -1] + oldNoise k - projMatrix diag *ᵥ (![1, -1] + oldNoise k)) ⬝ᵥ
      (![1, -1] + oldNoise k - projMatrix diag *ᵥ (![1, -1] + oldNoise k))) ∧
    ∫ k, (![1, -1] + freshNoise k - projMatrix basis2 *ᵥ (![1, -1] + oldNoise k)) ⬝ᵥ
      (![1, -1] + freshNoise k - projMatrix basis2 *ᵥ (![1, -1] + oldNoise k)) ∂unif8 <
    ∫ k, (![1, -1] + freshNoise k - projMatrix diag *ᵥ (![1, -1] + oldNoise k)) ⬝ᵥ
      (![1, -1] + freshNoise k - projMatrix diag *ᵥ (![1, -1] + oldNoise k)) ∂unif8 := by
  have hsub : Submodule.span ℝ (Set.range diag) ≤ Submodule.span ℝ (Set.range basis2) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hd : diag k = (Real.sqrt 2)⁻¹ • basis2 0 + (Real.sqrt 2)⁻¹ • basis2 1 := by
      ext i
      fin_cases i <;> simp [diag, basis2]
    rw [hd]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  obtain ⟨-, -, htrain, hfresh⟩ := nested_fits isWhiteNoise_oldNoise isWhiteNoise_freshNoise
    cross_oldNoise_freshNoise ![1, -1] diag diag_orthonormal basis2 basis2_orthonormal hsub
  beta_reduce at hfresh
  refine ⟨htrain, hfresh.2 ?_⟩
  obtain ⟨-, -, -, hP, -, -⟩ := projMatrix_spec basis2 basis2_orthonormal
  obtain ⟨-, -, -, hD, -, -⟩ := projMatrix_spec diag diag_orthonormal
  have h1 : projMatrix basis2 *ᵥ ![1, -1] = ![1, -1] := by
    rw [hP]
    ext i
    fin_cases i <;> simp [basis2, dotProduct, Fin.sum_univ_two]
  have h2 : projMatrix diag *ᵥ ![1, -1] = 0 := by
    rw [hD]
    ext i
    fin_cases i <;> simp [diag, dotProduct, Fin.sum_univ_two]
  rw [h1, h2]
  simp [dotProduct, Fin.sum_univ_two]
  norm_num

/-- The standard Gaussian law on the plane. -/
noncomputable def gauss2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure gauss2 := by
  unfold gauss2
  infer_instance

/-- A standard Gaussian vector of the plane has independent coordinates with variance proxy `1`,
so it is sub-Gaussian noise with `σ = 1`. -/
theorem isSubgaussianNoise_gauss2 : IsSubgaussianNoise gauss2 1 id := by
  have hg : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
    ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => by
      rw [mgf_id_gaussianReal]
      simp⟩
  refine isSubgaussianNoise_of_iIndepFun ?_ fun i => ?_
  · exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  · have hmap : gauss2.map (Function.eval i) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) i).map_eq
    have := HasSubgaussianMGF.of_map (μ := gauss2) (Y := Function.eval i) (X := id)
      (measurable_pi_apply i).aemeasurable (by rw [hmap]; simpa using hg)
    simpa using this

/-- The first coordinate of the plane, as an orthonormal family of one vector. -/
def first2 : Fin 1 → Fin 2 → ℝ := fun _ => Pi.single 0 1

/-- The first coordinate vector has length one. -/
theorem first2_orthonormal : ∀ k l, first2 k ⬝ᵥ first2 l = if k = l then 1 else 0 := by
  intro k l
  fin_cases k
  fin_cases l
  simp [first2, dotProduct, Fin.sum_univ_two]

/-- The tail for one direction (`d = 1`, `σ = 1`, `t = 1`): a standard Gaussian coordinate
satisfies `P(g² ≥ 5) ≤ e^{-1}`. -/
example : gauss2.real {ω | 5 ≤ ω 0 ^ 2} ≤ Real.exp (-1) := by
  obtain ⟨-, htail⟩ := subgaussian_projection_tail isSubgaussianNoise_gauss2 first2
    first2_orthonormal
  obtain ⟨h, -⟩ := htail one_ne_zero 1 zero_le_one 0
  obtain ⟨-, -, -, -, hnorm, -⟩ := projMatrix_spec first2 first2_orthonormal
  convert h using 3
  ext ω
  simp only [id, hnorm]
  simp [first2, dotProduct, Fin.sum_univ_two]
  norm_num

/-- For one direction (`d = 1`) the exponential moment of the module is that of the one-coordinate
theorem: for `0 ≤ s < 1/2`, `E exp(s g²) ≤ 1/√(1 - 2s)` for a standard Gaussian coordinate,
obtained both ways. -/
example (s : ℝ) (hs : 0 ≤ s) (hs2 : 2 * s < 1) :
    ∫ ω, Real.exp (s * ω 0 ^ 2) ∂gauss2 ≤ 1 / Real.sqrt (1 - 2 * s) ∧
    ∫ ω, Real.exp (s * ω 0 ^ 2) ∂gauss2 ≤ 1 / Real.sqrt (1 - 2 * s) := by
  obtain ⟨hmgf, -⟩ := subgaussian_projection_tail isSubgaussianNoise_gauss2 first2
    first2_orthonormal
  obtain ⟨-, -, -, -, hnorm, -⟩ := projMatrix_spec first2 first2_orthonormal
  have hX : HasSubgaussianMGF (fun ω : Fin 2 → ℝ => ω 0) 1 gauss2 := by
    have := isSubgaussianNoise_gauss2 (Pi.single 0 1)
    simpa [dotProduct, Fin.sum_univ_two] using this
  refine ⟨?_, ?_⟩
  · have h := (hmgf s hs (by simpa using hs2)).2
    simp only [id, hnorm] at h
    simpa [first2, dotProduct, Fin.sum_univ_two] using h
  · have h := (hX.integral_exp_sq_le hs (by simpa using hs2)).2
    simpa using h

end MathlibExtTest.Probability.Statistics.LinearModel.TrainingError
