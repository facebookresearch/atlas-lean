/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.LocalSNPHeritability
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import MathlibExt.Probability.BrownianQuadraticVariationMoments
import MathlibExt.Probability.Statistics.StandardizedSelection

/-!
# Truncated-SVD and multi-locus SNP heritability estimators

For Gaussian `B` with mean `Vβ` and covariance `(1 − h)V/n`, `h = βᵀVβ ∈ [0,1]`, and the first
`k` orthonormal reference LD eigendirections in decreasing eigenvalue order (positive retained
weights, `k < rank V̂`, `n > 0`, `n ≠ k`), matching eigenpairs give exact moments, and directional
errors bound the corrected mean's deviation from `(n Ŝ − k h)/(n − k)` for retained reference
signal `Ŝ`, not from `h`.

Across loci, the Gaussian summary vectors `Bᵢ` are pairwise independent with means `Vᵢβᵢ` and
covariances `(1 − H)Vᵢ/n`, where `H = ∑ⱼ hⱼ`; the centered genotype vectors `Xᵢ` are pairwise
independent, each with covariance `Vᵢ` and each independent of the square-integrable residual `ε`;
with unit phenotype variance and nonzero denominators, the coupled estimates and the variance of
their sum have explicit formulas.

## References

* [H. Shi, G. Kichaev and B. Pasaniuc, *Contrasting the Genetic Architecture of 30 Complex
  Traits from Summary Association Data* (Equations 7–15)][shi2016contrasting].
-/

@[expose] public section

namespace WantedExt.Biology.TruncatedSVDHeritabilityWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.LocalSNPHeritabilityWanted

/-- For `k : ℕ`, weights `w : Fin p → ℝ` and vectors `u i, b ∈ ℝᵖ`, the sum
`∑_{i < k} (u i ⬝ b)² / w i` over the indices `i : Fin p` with `i < k` (all `p` indices when
`k ≥ p`; a term with `w i = 0` is `0`). In Shi, Kichaev and Pasaniuc’s reference-panel setting, take
the leading `k` positive eigenvalues in decreasing order, their corresponding orthonormal
eigenvectors, and `b` the marginal GWAS effects. The sum is their truncated quadratic form
`g(β̂, k)`. -/
noncomputable def truncatedForm {p : ℕ} (k : ℕ) (w : Fin p → ℝ)
    (u : Fin p → Fin p → ℝ) (b : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p with i.val < k, dotProduct (u i) b ^ 2 / w i

/-- For `k : ℕ`, weights `w : Fin p → ℝ` and vectors `u i ∈ ℝᵖ`, the `p × p` matrix
`∑_{i < k} (w i)⁻¹ u i (u i)ᵀ` over the indices `i : Fin p` with `i < k` (with `0⁻¹ = 0`). For an
orthonormal eigenbasis `u` of a reference LD matrix with eigenvalues `w` in decreasing order, it is
the pseudoinverse obtained by retaining the first `min(k,p)` eigendirections and inverting their
nonzero eigenvalues. -/
noncomputable def truncatedPrecision {p : ℕ} (k : ℕ) (w : Fin p → ℝ)
    (u : Fin p → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin p with i.val < k, (w i)⁻¹ • Matrix.vecMulVec (u i) (u i)

/-- For `k : ℕ`, weights `w : Fin p → ℝ` and vectors `u i, β ∈ ℝᵖ`, the sum
`∑_{i < k} w i (u i ⬝ β)²` over the indices `i : Fin p` with `i < k`. In Shi, Kichaev and Pasaniuc’s
Equation 7, take the leading `k` positive reference-panel eigenvalues in decreasing order, their
corresponding orthonormal eigenvectors, and `β` the true effects. The sum is their signal term. -/
noncomputable def retainedSignal {p : ℕ} (k : ℕ) (w : Fin p → ℝ)
    (u : Fin p → Fin p → ℝ) (β : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p with i.val < k, w i * dotProduct (u i) β ^ 2

/-- For `n : ℕ`, truncation levels `k : Fin m → ℕ` and reals `g a : Fin m → ℝ`, the condition that
for every locus `i`, `a i = (n g i - (1 - ∑_{j ≠ i} a j) k i) / (n - k i)` (the right side read as
`0` when `n = k i`). With `g i` the truncated form at locus `i`, these are the `m` linear equations
of Shi, Kichaev and Pasaniuc's Equation 10 for the local estimates `a`. -/
def CoupledEstimates {m : ℕ} (n : ℕ) (k : Fin m → ℕ)
    (g a : Fin m → ℝ) : Prop :=
  ∀ i, a i = ((n : ℝ) * g i -
    (1 - ∑ j : Fin m with j ≠ i, a j) * (k i : ℝ)) / ((n : ℝ) - k i)

/-- For `n : ℕ`, truncation levels `k : Fin m → ℕ` and reals `g : Fin m → ℝ`, the number
`(n ∑ᵢ g i - ∑ᵢ k i) / (n - ∑ᵢ k i)`, taken to be `0` when `n = ∑ᵢ k i`. With a common level
`k i = k` and `g i` the truncated form at locus `i`, it is Shi, Kichaev and Pasaniuc's estimate of
total SNP heritability, their Equation 12, which they obtain by summing the equations of their
Equation 10. -/
noncomputable def genomeEstimator {m : ℕ} (n : ℕ) (k : Fin m → ℕ)
    (g : Fin m → ℝ) : ℝ :=
  ((n : ℝ) * ∑ i, g i - ∑ i, (k i : ℝ)) / ((n : ℝ) - ∑ i, (k i : ℝ))

/-- For `n k : ℕ` and reals `g` and `H`, the number `g - (k / n)(1 - H)` (with `k / 0 = 0`). With
`g` the truncated form at a locus, `n` the GWAS sample size and `H` a known genome-wide SNP
heritability, it is Shi, Kichaev and Pasaniuc's local estimate, their Equation 14. -/
noncomputable def knownTotalEstimator (n k : ℕ) (g H : ℝ) : ℝ :=
  g - (k : ℝ) / n * (1 - H)

/-- For `n m k : ℕ`, the number `(n / (n - m k))² · m · heritabilityVariance n k 0`, which equals
`(n / (n - m k))² · 2 m k / (n - k)²` when `n ≠ 0` (division by `0` read as `0`). Shi, Kichaev and
Pasaniuc give this expression as an approximation of the variance of their genome-wide estimate
(their Equation 13); it is not an exact variance. -/
noncomputable def reportedGenomeVariance (n m k : ℕ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) - (m : ℝ) * k)) ^ 2 *
    (m : ℝ) * heritabilityVariance n k 0

open Matrix
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p k : ℕ} {V : Matrix (Fin p) (Fin p) ℝ} {β w : Fin p → ℝ}
  {B : Ω → Fin p → ℝ} {u : Fin p → Fin p → ℝ}

private lemma quad_apply (M : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) :
    M.toQuadraticForm' x = dotProduct x (M.mulVec x) := Matrix.toLinearMap₂'_apply' M x x

private lemma precision_apply (b : Fin p → ℝ) :
    (truncatedPrecision k w u).toQuadraticForm' b = truncatedForm k w u b := by
  rw [quad_apply, truncatedPrecision, sum_mulVec, dotProduct_sum, truncatedForm]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_comm b]
  change (w i)⁻¹ * (dotProduct (u i) b * dotProduct (u i) b) = _
  ring

private abbrev kept (p k : ℕ) := Finset.univ.filter (fun i : Fin p => i.val < k)

private lemma kept_card (hk : k ≤ p) : (kept p k).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  apply Finset.card_bij (fun (i : Fin p) _ => i.val)
  · simp [kept]
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    have hjk := Finset.mem_range.mp hj
    exact ⟨⟨j, hjk.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩

private lemma dot_symm (hV : V.PosSemidef) (x y : Fin p → ℝ) :
    dotProduct x (V.mulVec y) = dotProduct (V.mulVec x) y := by
  have ht : V.transpose = V := by simpa using hV.isHermitian.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, ht]

private lemma eigen_mean (hV : V.PosSemidef) {v : Fin p → ℝ} {a : ℝ}
    (he : V.mulVec v = a • v) : dotProduct v (V.mulVec β) = a * dotProduct v β := by
  rw [dot_symm hV, he, smul_dotProduct, smul_eq_mul]

private lemma dot_measurable (v : Fin p → ℝ) : Measurable (dotProduct v) := by
  unfold dotProduct
  fun_prop

private lemma form_measurable : Measurable (truncatedForm k w u) := by
  unfold truncatedForm
  fun_prop (disch := exact dot_measurable _)

omit [IsProbabilityMeasure μ] in
private lemma dot_gaussian (hB : HasGaussianLaw B μ) (v : Fin p → ℝ) :
    HasGaussianLaw (fun ω => dotProduct v (B ω)) μ :=
  hB.map_fun (LinearMap.toContinuousLinearMap (dotProductEquiv ℝ (Fin p) v))

private lemma dot_integral (hB : ∀ j, MemLp (fun ω => B ω j) 2 μ) (v : Fin p → ℝ) :
    (∫ ω, dotProduct v (B ω) ∂μ) = dotProduct v (fun j => ∫ ω, B ω j ∂μ) := by
  unfold dotProduct
  rw [integral_finsetSum _ (fun j _ => ((hB j).integrable one_le_two).const_mul _)]
  simp_rw [integral_const_mul]

omit [IsProbabilityMeasure μ] in
private lemma square_mem {Z : Ω → ℝ} (h : MemLp Z 4 μ) :
    MemLp (fun ω => Z ω ^ 2) 2 μ := by
  apply (memLp_two_iff_integrable_sq (f := fun ω => Z ω ^ 2) (h.aestronglyMeasurable.pow 2)).2
  have h4 : MemLp Z ((4 : ℕ) : ℝ≥0∞) μ := h
  simpa [← pow_mul, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using
    h4.integrable_norm_pow (by decide)

private lemma shifted_square_var (m : ℝ) (v : ℝ≥0) :
    variance (fun z : ℝ => z ^ 2) (gaussianReal m v) = 2 * (v : ℝ) ^ 2 + 4 * v * m ^ 2 := by
  let ν := gaussianReal 0 v
  have hx : MemLp (fun z : ℝ => z) 2 ν := memLp_id_gaussianReal 2
  have hq : MemLp (fun z : ℝ => z ^ 2) 2 ν := square_mem (memLp_id_gaussianReal 4)
  -- Reflection fixes the square and negates the linear term, so their covariance vanishes.
  have hsym : ν.map (fun z => -z) = ν := by simp [ν, gaussianReal_map_neg]
  have hc := covariance_map_fun (X := fun z : ℝ => z ^ 2) (Y := fun z => z)
    (Z := fun z => -z) (μ := ν) (by fun_prop) (by fun_prop) (by fun_prop)
  rw [hsym] at hc
  simp only [neg_sq] at hc
  rw [covariance_fun_neg_right (Y := fun z : ℝ => z)] at hc
  have hz : covariance (fun z : ℝ => z ^ 2) (fun z => z) ν = 0 := by linarith
  have hshift : ν.map (fun z => z + m) = gaussianReal m v := by
    simp [ν, gaussianReal_map_add_const]
  rw [← hshift, variance_map (by fun_prop) (by fun_prop)]
  have he : (fun z : ℝ => z ^ 2) ∘ (fun z => z + m) =
      fun z => (z ^ 2 + (2 * m) * z) + m ^ 2 := by ext z; simp; ring
  have ha : MemLp (fun z : ℝ => z ^ 2 + (2 * m) * z) 2 ν := hq.add (hx.const_mul _)
  rw [he, variance_add_const ha.aestronglyMeasurable,
    variance_fun_add hq (hx.const_mul (2*m)), covariance_const_mul_right (Y := fun z : ℝ => z), hz,
    variance_const_mul (2*m) (fun z : ℝ => z), variance_fun_sq_gaussianReal,
    variance_fun_id_gaussianReal]
  ring

omit [IsProbabilityMeasure μ] in
private lemma square_var {Z : Ω → ℝ} (hZ : HasGaussianLaw Z μ) :
    variance (fun ω => Z ω ^ 2) μ =
      2 * variance Z μ ^ 2 + 4 * variance Z μ * (∫ ω, Z ω ∂μ) ^ 2 := by
  change variance ((fun z : ℝ => z ^ 2) ∘ Z) μ = _
  rw [← variance_map (by fun_prop) hZ.aemeasurable, hZ.map_eq_gaussianReal, shifted_square_var,
    Real.coe_toNNReal _ (variance_nonneg _ _)]

private noncomputable abbrev projTerm (a : ℝ) (v : Fin p → ℝ) (B : Ω → Fin p → ℝ) :=
  fun ω => dotProduct v (B ω) ^ 2 / a

omit [IsProbabilityMeasure μ] in
private lemma term_mem (hB : HasGaussianLaw B μ) (a : ℝ) (v : Fin p → ℝ) :
    MemLp (projTerm a v B) 2 μ := by
  change MemLp (fun ω => dotProduct v (B ω) ^ 2 / a) 2 μ
  simpa only [div_eq_mul_inv] using
    (square_mem ((dot_gaussian hB v).memLp (p := 4) (by simp))).mul_const a⁻¹

omit [IsProbabilityMeasure μ] in
private lemma form_mem (hB : HasGaussianLaw B μ) :
    MemLp (fun ω => truncatedForm k w u (B ω)) 2 μ :=
  memLp_finsetSum _ fun i _ => term_mem hB (w i) (u i)

private lemma projection_stats (hB : HasGaussianLaw B μ) {c : ℝ}
    (hm : ∀ j, (∫ ω, B ω j ∂μ) = V.mulVec β j)
    (hc : ∀ j l, covariance (fun ω => B ω j) (fun ω => B ω l) μ = c * V j l)
    (v : Fin p → ℝ) :
    (∫ ω, dotProduct v (B ω) ∂μ) = dotProduct v (V.mulVec β) ∧
      variance (fun ω => dotProduct v (B ω)) μ = c * V.toQuadraticForm' v := by
  have h₂ (j) : MemLp (fun ω => B ω j) 2 μ := (hB.eval j).memLp_two
  refine ⟨(dot_integral h₂ v).trans (by simp_rw [hm]), ?_⟩
  rw [← covariance_self (dot_gaussian hB v).aemeasurable, covariance_dotProduct_dotProduct h₂ h₂]
  simp_rw [hc]
  change dotProduct v ((c • V).mulVec v) = c * V.toQuadraticForm' v
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, quad_apply]

private lemma term_integral (hB : HasGaussianLaw B μ) {c : ℝ}
    (hm : ∀ j, (∫ ω, B ω j ∂μ) = V.mulVec β j)
    (hc : ∀ j l, covariance (fun ω => B ω j) (fun ω => B ω l) μ = c * V j l)
    (a : ℝ) (v : Fin p → ℝ) :
    (∫ ω, projTerm a v B ω ∂μ) =
      (c * V.toQuadraticForm' v + dotProduct v (V.mulVec β) ^ 2) / a := by
  obtain ⟨hμ, hv⟩ := projection_stats hB hm hc v
  have h := variance_eq_sub (dot_gaussian hB v).memLp_two
  change variance _ μ = (∫ ω, dotProduct v (B ω) ^ 2 ∂μ) - _ at h
  rw [hμ, hv] at h
  change (∫ ω, dotProduct v (B ω) ^ 2 / a ∂μ) = _
  rw [integral_div]
  congr 1
  linarith

private lemma eigen_quad {v : Fin p → ℝ} {a : ℝ} (hn : dotProduct v v = 1)
    (he : V.mulVec v = a • v) : V.toQuadraticForm' v = a := by
  rw [quad_apply, he, dotProduct_smul, smul_eq_mul, hn, mul_one]

private lemma signal_bounds (hV : V.PosSemidef)
    (ho : ∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0)
    (hw : ∀ i ∈ kept p k, 0 < w i) (he : ∀ i ∈ kept p k, V.mulVec (u i) = w i • u i) :
    0 ≤ retainedSignal k w u β ∧ retainedSignal k w u β ≤ V.toQuadraticForm' β := by
  let P := ∑ i ∈ kept p k, dotProduct (u i) β • u i
  have proj (i) (hi : i ∈ kept p k) : dotProduct (u i) P = dotProduct (u i) β := by
    simp [P, dotProduct_sum, dotProduct_smul, ho, mul_ite, hi]
  have hP (x : Fin p → ℝ) : dotProduct P (V.mulVec x) =
      ∑ i ∈ kept p k, dotProduct (u i) β * (w i * dotProduct (u i) x) := by
    rw [sum_dotProduct]
    exact Finset.sum_congr rfl fun i hi => by
      rw [smul_dotProduct, eigen_mean hV (he i hi), smul_eq_mul]
  have h₁ : dotProduct P (V.mulVec β) = retainedSignal k w u β := by
    rw [hP]; exact Finset.sum_congr rfl fun i _ => by ring
  have h₂ : dotProduct P (V.mulVec P) = retainedSignal k w u β := by
    rw [hP]; exact Finset.sum_congr rfl fun i hi => by rw [proj i hi]; ring
  have h₃ : dotProduct β (V.mulVec P) = dotProduct P (V.mulVec β) :=
    (dot_symm hV _ _).trans (dotProduct_comm _ _)
  have h := hV.dotProduct_mulVec_nonneg (β - P)
  simp only [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, h₃, h₁, h₂] at h
  exact ⟨Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _), by
    rw [quad_apply]; linarith⟩

private lemma sum_affine {a b : ℝ} (hk : k ≤ p) (f : Fin p → ℝ) :
    (∑ i ∈ kept p k, (a + b * f i)) = k * a + b * ∑ i ∈ kept p k, f i := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, kept_card hk, nsmul_eq_mul]

private lemma form_integral (hB : HasGaussianLaw B μ) :
    (∫ ω, truncatedForm k w u (B ω) ∂μ) = ∑ i ∈ kept p k, ∫ ω, projTerm (w i) (u i) B ω ∂μ :=
  integral_finsetSum _ fun i _ => (term_mem hB (w i) (u i)).integrable one_le_two

private lemma matched_stats (hB : HasGaussianLaw B μ) {c : ℝ} (hV : V.PosSemidef) (hk : k ≤ p)
    (hm : ∀ j, (∫ ω, B ω j ∂μ) = V.mulVec β j)
    (hc : ∀ j l, covariance (fun ω => B ω j) (fun ω => B ω l) μ = c * V j l)
    (ho : ∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0)
    (hw : ∀ i ∈ kept p k, 0 < w i) (he : ∀ i ∈ kept p k, V.mulVec (u i) = w i • u i) :
    (∫ ω, truncatedForm k w u (B ω) ∂μ) = k * c + retainedSignal k w u β ∧
      variance (fun ω => truncatedForm k w u (B ω)) μ =
        2 * k * c ^ 2 + 4 * c * retainedSignal k w u β := by
  have hq i (hi : i ∈ kept p k) := eigen_quad (by simpa using ho i i) (he i hi)
  have h₂ (j) : MemLp (fun ω => B ω j) 2 μ := (hB.eval j).memLp_two
  constructor
  · rw [form_integral hB]
    calc _ = ∑ i ∈ kept p k, (c + 1 * (w i * dotProduct (u i) β ^ 2)) := by
             apply Finset.sum_congr rfl
             intro i hi
             rw [term_integral hB hm hc, hq i hi, eigen_mean hV (he i hi)]
             field_simp [(hw i hi).ne']
         _ = _ := by rw [sum_affine hk, one_mul]; rfl
  · let F := fun i => projTerm (w i) (u i) B
    have hp : Set.Pairwise (↑(kept p k)) (fun i j => IndepFun (F i) (F j) μ) := by
      intro i _ j hj hij
      let L := fun v => LinearMap.toContinuousLinearMap (dotProductEquiv ℝ (Fin p) v)
      have hjoint : HasGaussianLaw (fun ω => (dotProduct (u i) (B ω), dotProduct (u j) (B ω))) μ :=
        hB.map_fun ((L (u i)).prod (L (u j)))
      have hz : covariance (fun ω => dotProduct (u i) (B ω))
          (fun ω => dotProduct (u j) (B ω)) μ = 0 := by
        rw [covariance_dotProduct_dotProduct h₂ h₂]
        simp_rw [hc]
        change dotProduct (u i) ((c • V).mulVec (u j)) = 0
        rw [smul_mulVec, he j hj, dotProduct_smul, dotProduct_smul, ho i j]; simp [hij]
      exact (hjoint.indepFun_of_covariance_eq_zero hz).comp
        (φ := fun z : ℝ => z ^ 2 / w i) (ψ := fun z : ℝ => z ^ 2 / w j) (by fun_prop) (by fun_prop)
    have hv := IndepFun.variance_sum (fun i (_ : i ∈ kept p k) => term_mem hB (w i) (u i)) hp
    calc _ = ∑ i ∈ kept p k, variance (F i) μ := by
             convert hv using 1
             congr 1; ext ω; exact (Finset.sum_apply ω (kept p k) F).symm
         _ = ∑ i ∈ kept p k, (2 * c ^ 2 + 4 * c * (w i * dotProduct (u i) β ^ 2)) := by
             apply Finset.sum_congr rfl
             intro i hi
             obtain ⟨hμ, hv⟩ := projection_stats hB hm hc (u i)
             change variance (fun ω => dotProduct (u i) (B ω) ^ 2 / w i) μ = _
             simp only [div_eq_mul_inv, variance_mul_const]
             rw [square_var (dot_gaussian hB _), hμ, hv, hq i hi, eigen_mean hV (he i hi)]
             field_simp [(hw i hi).ne']
         _ = _ := by rw [sum_affine hk]; unfold retainedSignal; ring

private lemma direction_error {q m t w c δ η : ℝ} (hw : 0 < w) (hc : 0 ≤ c)
    (hq : |q / w - 1| ≤ δ) (hm : |m - w * t| ≤ η) :
    |(c * q + m ^ 2) / w - (c + w * t ^ 2)| ≤ c * δ + η * (2 * |t| + η / w) := by
  have hs : |m + w * t| ≤ 2 * (w * |t|) + η := by
    calc _ = |2 * (w * t) + (m - w * t)| := by ring_nf
         _ ≤ |2 * (w * t)| + |m - w * t| := abs_add_le _ _
         _ ≤ _ := by rw [abs_mul, abs_mul, abs_of_pos hw]; norm_num; linarith
  have hd : |(m - w*t) * (m + w*t) / w| ≤ η * (2 * |t| + η / w) := by
    rw [abs_div, abs_mul, abs_of_pos hw, div_le_iff₀ hw]
    calc _ ≤ η * (2 * (w * |t|) + η) := mul_le_mul hm hs (abs_nonneg _) ((abs_nonneg _).trans hm)
         _ = _ := by field_simp
  calc _ = |c * (q / w - 1) + (m - w*t) * (m + w*t) / w| := by
             congr 1; field_simp; ring
       _ ≤ |c * (q / w - 1)| + |(m - w*t) * (m + w*t) / w| := abs_add_le _ _
       _ ≤ _ := by
             rw [abs_mul, abs_of_nonneg hc]
             exact add_le_add (mul_le_mul_of_nonneg_left hq hc) hd

private lemma form_error (hB : HasGaussianLaw B μ) {c δ η : ℝ} (hc₀ : 0 ≤ c) (hk : k ≤ p)
    (hm : ∀ j, (∫ ω, B ω j ∂μ) = V.mulVec β j)
    (hc : ∀ j l, covariance (fun ω => B ω j) (fun ω => B ω l) μ = c * V j l)
    (hw : ∀ i ∈ kept p k, 0 < w i)
    (hq : ∀ i ∈ kept p k, |V.toQuadraticForm' (u i) / w i - 1| ≤ δ)
    (he : ∀ i ∈ kept p k, |dotProduct (u i) (V.mulVec β) - w i * dotProduct (u i) β| ≤ η) :
    |(∫ ω, truncatedForm k w u (B ω) ∂μ) - (k * c + retainedSignal k w u β)| ≤
      k * c * δ + ∑ i ∈ kept p k, η * (2 * |dotProduct (u i) β| + η / w i) := by
  let e := fun i => ∫ ω, projTerm (w i) (u i) B ω ∂μ
  let s := fun i => w i * dotProduct (u i) β ^ 2
  let d := fun i => η * (2 * |dotProduct (u i) β| + η / w i)
  have hs : (∑ i ∈ kept p k, (c + s i)) = k * c + retainedSignal k w u β := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, kept_card hk, nsmul_eq_mul]; rfl
  rw [form_integral hB, ← hs, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i ∈ kept p k, |e i - (c + s i)| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ i ∈ kept p k, (c * δ + d i) := by
             apply Finset.sum_le_sum
             intro i hi
             dsimp only [e, s, d]
             rw [term_integral hB hm hc]
             exact direction_error (hw i hi) hc₀ (hq i hi) (he i hi)
       _ = _ := by
             rw [Finset.sum_add_distrib, Finset.sum_const, kept_card hk, nsmul_eq_mul, mul_assoc]

private lemma affine_integral {f : Ω → ℝ} (hf : MemLp f 2 μ) (a b d : ℝ) :
    (∫ ω, (a * f ω - b) / d ∂μ) = (a * (∫ ω, f ω ∂μ) - b) / d := by
  rw [integral_div, integral_sub ((hf.integrable one_le_two).const_mul a) (integrable_const _),
    integral_const_mul, integral_const]; simp

private lemma affine_var {f : Ω → ℝ} (hf : MemLp f 2 μ) (a b d : ℝ) :
    variance (fun ω => (a * f ω - b) / d) μ = (a / d) ^ 2 * variance f μ := by
  simp only [div_eq_mul_inv, variance_mul_const,
    variance_sub_const (hf.const_mul a).aestronglyMeasurable, variance_const_mul]
  ring

private lemma corrected_error {x n k h s : ℝ} (hn : n ≠ 0) :
    |(n * x - k) / (n - k) - (n * s - k * h) / (n - k)| =
      |n / (n - k)| * |x - (k * (1 - h) / n + s)| := by
  rw [← abs_mul]; congr 1; rw [← sub_div]; ring_nf; field_simp; ring

private lemma coupled_solution {m n : ℕ} (k : Fin m → ℕ) (g : Fin m → ℝ) (hn : 0 < n)
    (hi : ∀ i, n ≠ k i) (hs : (n : ℝ) ≠ ∑ i, (k i : ℝ)) :
    let T := genomeEstimator n k g
    (∀ a, CoupledEstimates n k g a ↔ ∀ i, a i = knownTotalEstimator n (k i) (g i) T) ∧
      (∑ i, knownTotalEstimator n (k i) (g i) T) = T := by
  let K := ∑ i, (k i : ℝ)
  let G := ∑ i, g i
  let T := genomeEstimator n k g
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  have hd : (n : ℝ) - K ≠ 0 := sub_ne_zero.mpr hs
  have hT : T * (n - K) = n * G - K := div_mul_cancel₀ _ hd
  let L := fun (a : Fin m → ℝ) t => ∀ i, n * a i = n * g i - (1 - t) * k i
  have localEq (a : Fin m → ℝ) : CoupledEstimates n k g a ↔ L a (∑ j, a j) := by
    apply forall_congr'; intro i
    have hd' : (n : ℝ) - k i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi i)
    rw [eq_div_iff hd', Finset.filter_ne']
    have he := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
    rw [← he]; constructor <;> intro h <;> linarith only [h]
  have known (a : Fin m → ℝ) t : (∀ i, a i = knownTotalEstimator n (k i) (g i) t) ↔ L a t := by
    apply forall_congr'; intro i
    unfold knownTotalEstimator
    constructor <;> intro h <;> field_simp [hn₀] at h ⊢ <;> linarith only [h]
  have total (a : Fin m → ℝ) t (h : L a t) : n * (∑ i, a i) = n * G - (1 - t) * K := by
    simpa only [G, K, Finset.sum_sub_distrib, ← Finset.mul_sum] using
      Finset.sum_congr rfl (fun i _ => h i)
  have hsum (a : Fin m → ℝ) (h : L a T) : (∑ i, a i) = T := by
    apply mul_left_cancel₀ hn₀
    rw [total a T h]; linarith only [hT]
  refine ⟨fun a => ?_, hsum _ ((known _ _).mp (fun _ => rfl))⟩
  rw [localEq, known]
  constructor
  · intro h
    have hS : (∑ i, a i) = T := by
      apply mul_right_cancel₀ hd
      rw [hT]; linarith only [total _ _ h]
    change L a T
    rwa [← hS]
  · intro h
    rwa [hsum a h]

omit [IsProbabilityMeasure μ] in
private lemma indep_var_sum {ι : Type*} [Fintype ι] {f : ι → Ω → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hind : ∀ i j, i ≠ j → IndepFun (f i) (f j) μ) :
    variance (fun ω => ∑ i, f i ω) μ = ∑ i, variance (f i) μ := by
  simpa only [← Finset.sum_apply] using IndepFun.variance_sum
    (s := Finset.univ) (fun i _ => hf i) (fun i _ j _ hij => hind i j hij)

private lemma total_var {m n : ℕ} (k : Fin m → ℕ) {f : Fin m → Ω → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hind : ∀ i j, i ≠ j → IndepFun (f i) (f j) μ) :
    variance (fun ω => genomeEstimator n k (fun i => f i ω)) μ =
      ((n : ℝ) / (n - ∑ i, (k i : ℝ))) ^ 2 * ∑ i, variance (f i) μ := by
  unfold genomeEstimator
  rw [affine_var (memLp_finsetSum _ fun i _ => hf i), indep_var_sum hf hind]

private lemma random_total_var {f R : Ω → ℝ} (hf : MemLp f 2 μ) (hR : MemLp R 2 μ) (a : ℝ) :
    variance (fun ω => f ω - a * (1 - R ω)) μ =
      variance f μ + a ^ 2 * variance R μ + 2 * a * covariance f R μ := by
  have he : (fun ω => f ω - a * (1 - R ω)) = fun ω => (f ω + a * R ω) - a := by
    ext ω; ring
  have hadd : MemLp (fun ω => f ω + a * R ω) 2 μ := hf.add (hR.const_mul a)
  rw [he, variance_sub_const hadd.aestronglyMeasurable, variance_fun_add hf (hR.const_mul a),
    covariance_const_mul_right, variance_const_mul]; ring

/-- **Matching retained eigenpairs gives the mean and null variance of the truncated estimator.**
Truncated-SVD local heritability and its coupled multi-locus corrections under Gaussian
summary-effect models. Let `n > 0`. At one locus let `V` and `V̂` be `p × p` positive semidefinite
matrices with unit diagonal, `β ∈ ℝᵖ` with `0 ≤ h ≤ 1`, where `h = βᵀVβ` is the source's `h²`, and
let the summary-effect vector `B` be Gaussian with mean `Vβ` and covariance `(1 − h)V/n`. The
orthonormal eigenbasis `u₀, …, u_{p−1}` of `V̂` is complete, with eigenvalues `ŵᵢ` decreasing; only
its first `k` directions are used, where `k ≤ p`, `k < rank V̂`, `n ≠ k` and `ŵᵢ > 0` for `i < k`.
With `g` the truncated form of `B` and `A` the truncated precision, `bᵀAb` is the truncated form of
`b`, the estimator built from `A` is `(n g − k)/(n − k)`, `g` has a finite second moment, and
`E[(uᵢ·B)²/ŵᵢ] = ((1 − h)uᵢᵀVuᵢ/n + (uᵢ·Vβ)²)/ŵᵢ` for `i < k`. If `Vuᵢ = wᵢuᵢ` for `i < k`, this
equals `((1 − h)wᵢ/n + wᵢ²(uᵢ·β)²)/ŵᵢ`, which is `wᵢ/(nŵᵢ)` when `β = 0`. If also `ŵᵢ = wᵢ` for
`i < k`, then with `S = ∑_{i<k} wᵢ(uᵢ·β)²`, `E[g] = k(1 − h)/n + S`, `0 ≤ S ≤ h`, and the corrected
estimator has mean `(nS − kh)/(n − k)`, which is `h` when `S = h`; if moreover `β = 0`, the
uncorrected statistic has variance `2k/n²` and the corrected estimator `2k/(n − k)²`.

If `δ, η ≥ 0`, `|uᵢᵀVuᵢ/ŵᵢ − 1| ≤ δ` and `|uᵢ·Vβ − ŵᵢ(uᵢ·β)| ≤ η` for `i < k`, then with
`Ŝ = ∑_{i<k} ŵᵢ(uᵢ·β)²` and `τ = k(1 − h)δ/n + ∑_{i<k} η(2|uᵢ·β| + η/ŵᵢ)`,
`|E[g] − (k(1 − h)/n + Ŝ)| ≤ τ` and `|E[(n g − k)/(n − k)] − (nŜ − kh)/(n − k)| ≤ |n/(n − k)| τ`.
For `m` loci, let locus `i` carry `Vᵢ`, `V̂ᵢ`, `βᵢ`, `kᵢ`, eigenvalues `wᵢⱼ` and eigenvectors `uᵢⱼ`
as above, with `n ≠ ∑ᵢ kᵢ`; genotype vectors `Xᵢ` with mean zero, covariance `Vᵢ` and finite second
moments, pairwise independent and each independent of a residual `ε` with finite second moment;
phenotype `y = ∑ᵢ βᵢ·Xᵢ + ε` with variance `1`; `hᵢ = βᵢᵀVᵢβᵢ` and `H = ∑ᵢ hᵢ`; and pairwise
independent Gaussian summary vectors `Bᵢ` with mean `Vᵢβᵢ`, covariance `(1 − H)Vᵢ/n` and truncated
forms `gᵢ`. Then `βᵢ·Xᵢ` has variance `hᵢ`, `Var y = H + Var ε`, `Var ε = 1 − H`, `0 ≤ H ≤ 1`, each
`gᵢ` has a finite second moment, and with `T = (n∑ᵢgᵢ − ∑ᵢkᵢ)/(n − ∑ᵢkᵢ)` the simultaneous equations
hold exactly when `aᵢ = gᵢ − (kᵢ/n)(1 − T)` for every `i`; these values sum to `T`.
`Var T = (n/(n − ∑ᵢkᵢ))² ∑ᵢ Var gᵢ`; with a common level `K`, `T = n/(n − mK)·∑ᵢgᵢ − mK/(n − mK)`
and `reportedGenomeVariance n m K = (n/(n − mK))²·2mK/(n − K)²`. With matching retained eigenpairs
at every locus, each statistic has expectation `kᵢ(1 − H)/n + Sᵢ` and variance
`2kᵢ(1 − H)²/n² + 4(1 − H)Sᵢ/n`, where `H` is the total and `Sᵢ` the retained signal; its
known-total correction has expectation `Sᵢ`; and at zero signal the genome-wide estimate has
variance `2∑ kᵢ/(n − ∑ kᵢ)²`. All subtractions in denominators take place in `ℝ`.

That expression is the approximation of Equation (13); it is not asserted to be an exact variance.
For `mk < n`, the source's recommendation `n/(n − mk) < 2` holds if and only if `2mk < n`. For a
deterministic known total, correction leaves variance unchanged. For a random total `R` with finite
second moment, `Var[gᵢ − (kᵢ/n)(1 − R)] = Var gᵢ + (kᵢ/n)² Var R + 2(kᵢ/n) Cov(gᵢ, R)`, which is the
source's additive form when `Cov(gᵢ, R) = 0`. Finally, the `2 × 2` correlation matrices with
off-diagonal entries `1/2` and `1/4` share a unit eigenvector, with eigenvalues `3/2` and `5/4`,
whose ratio `6/5` is not one.

Source: H. Shi, G. Kichaev and B. Pasaniuc, "Contrasting the genetic architecture of 30 complex
traits from summary association data", American Journal of Human Genetics 99 (2016), 139–153,
https://doi.org/10.1016/j.ajhg.2016.05.013 (PMC5005444). For the truncated form and local estimator,
see Equations 7–8; for independent loci and common truncation, see Equations 9–13; for a supplied
total, see Equations 14–15. Equation 7 does not state the matching-eigenpair hypotheses used here.
Equation 15 omits the covariance term for a random total. The approximate-eigenpair bounds, the
general per-direction expectation, the exact non-null variances and the 2 × 2 example are not in the
source. -/
public theorem truncatedSVDHeritability_estimators
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) :
    (∀ (p k : ℕ) (V Vhat : Matrix (Fin p) (Fin p) ℝ)
      (β : Fin p → ℝ) (B : Ω → Fin p → ℝ)
      (what : Fin p → ℝ) (u : Fin p → Fin p → ℝ),
      V.PosSemidef → (∀ j, V j j = 1) → Vhat.PosSemidef →
      (∀ j, Vhat j j = 1) → k ≤ p → k < Vhat.rank → n ≠ k →
      Antitone what →
      (∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0) →
      (∀ i, Vhat.mulVec (u i) = what i • u i) →
      (∀ i, i.val < k → 0 < what i) →
      (0 ≤ V.toQuadraticForm' β ∧ V.toQuadraticForm' β ≤ 1) →
      HasGaussianLaw B μ →
      (∀ j, (∫ ω, B ω j ∂μ) = V.mulVec β j) →
      (∀ j l, covariance (fun ω => B ω j) (fun ω => B ω l) μ =
        (1 - V.toQuadraticForm' β) / n * V j l) →
      let h := V.toQuadraticForm' β
      let g := fun ω => truncatedForm k what u (B ω)
      let A := truncatedPrecision k what u
      (∀ b, A.toQuadraticForm' b = truncatedForm k what u b) ∧
      (∀ b, heritabilityEstimator n k A b =
        ((n : ℝ) * truncatedForm k what u b - k) / ((n : ℝ) - k)) ∧
      MemLp g 2 μ ∧
      (∀ i, i.val < k →
        (∫ ω, dotProduct (u i) (B ω) ^ 2 / what i ∂μ) =
          ((1 - h) / n * V.toQuadraticForm' (u i) +
            dotProduct (u i) (V.mulVec β) ^ 2) / what i) ∧
      (∀ (w : Fin p → ℝ),
        (∀ i, i.val < k → V.mulVec (u i) = w i • u i) →
        (∀ i, i.val < k →
          (∫ ω, dotProduct (u i) (B ω) ^ 2 / what i ∂μ) =
            ((1 - h) * w i / n + w i ^ 2 * dotProduct (u i) β ^ 2) / what i) ∧
        (β = 0 → ∀ i, i.val < k →
          (∫ ω, dotProduct (u i) (B ω) ^ 2 / what i ∂μ) =
            w i / ((n : ℝ) * what i)) ∧
        ((∀ i, i.val < k → what i = w i) →
          let S := retainedSignal k w u β
          (∫ ω, g ω ∂μ) = (k : ℝ) * (1 - h) / n + S ∧
          0 ≤ S ∧ S ≤ h ∧
          (∫ ω, heritabilityEstimator n k A (B ω) ∂μ) =
            ((n : ℝ) * S - (k : ℝ) * h) / ((n : ℝ) - k) ∧
          (S = h → (∫ ω, heritabilityEstimator n k A (B ω) ∂μ) = h) ∧
          (β = 0 → variance g μ = 2 * (k : ℝ) / (n : ℝ) ^ 2 ∧
            variance (fun ω => heritabilityEstimator n k A (B ω)) μ =
              2 * (k : ℝ) / ((n : ℝ) - k) ^ 2))) ∧
      (∀ (δ η : ℝ), 0 ≤ δ → 0 ≤ η →
        (∀ i, i.val < k →
          |V.toQuadraticForm' (u i) / what i - 1| ≤ δ) →
        (∀ i, i.val < k →
          |dotProduct (u i) (V.mulVec β) - what i * dotProduct (u i) β| ≤ η) →
        (|(∫ ω, g ω ∂μ) -
          ((k : ℝ) * (1 - h) / n + retainedSignal k what u β)| ≤
            (k : ℝ) * (1 - h) / n * δ +
              ∑ i : Fin p with i.val < k,
                η * (2 * |dotProduct (u i) β| + η / what i)) ∧
        |(∫ ω, heritabilityEstimator n k A (B ω) ∂μ) -
          ((n : ℝ) * retainedSignal k what u β - (k : ℝ) * h) /
            ((n : ℝ) - k)| ≤
          |(n : ℝ) / ((n : ℝ) - k)| *
            ((k : ℝ) * (1 - h) / n * δ +
              ∑ i : Fin p with i.val < k,
                η * (2 * |dotProduct (u i) β| + η / what i)))) ∧
    (∀ (m : ℕ) (p : Fin m → ℕ)
      (V Vhat : (i : Fin m) → Matrix (Fin (p i)) (Fin (p i)) ℝ)
      (β : (i : Fin m) → Fin (p i) → ℝ)
      (X B : (i : Fin m) → Ω → Fin (p i) → ℝ) (ε : Ω → ℝ)
      (k : Fin m → ℕ) (w : (i : Fin m) → Fin (p i) → ℝ)
      (u : (i : Fin m) → Fin (p i) → Fin (p i) → ℝ),
      (∀ i, (V i).PosSemidef ∧ ∀ j, V i j j = 1) →
      (∀ i, (Vhat i).PosSemidef ∧ ∀ j, Vhat i j j = 1) →
      (∀ i, k i ≤ p i ∧ k i < (Vhat i).rank ∧ n ≠ k i) →
      (n : ℝ) ≠ ∑ i, (k i : ℝ) →
      (∀ i, Antitone (w i)) →
      (∀ i j l, dotProduct (u i j) (u i l) = if j = l then 1 else 0) →
      (∀ i j, (Vhat i).mulVec (u i j) = w i j • u i j) →
      (∀ i j, j.val < k i → 0 < w i j) →
      (∀ i j, MemLp (fun ω => X i ω j) 2 μ) →
      (∀ i j, (∫ ω, X i ω j ∂μ) = 0) →
      (∀ i j l, covariance (fun ω => X i ω j) (fun ω => X i ω l) μ = V i j l) →
      (∀ i j, i ≠ j → IndepFun (X i) (X j) μ) →
      (∀ i, IndepFun (X i) ε μ) → MemLp ε 2 μ →
      variance (fun ω => (∑ i, dotProduct (β i) (X i ω)) + ε ω) μ = 1 →
      (∀ i, HasGaussianLaw (B i) μ) →
      (∀ i j, i ≠ j → IndepFun (B i) (B j) μ) →
      (∀ i j, (∫ ω, B i ω j ∂μ) = (V i).mulVec (β i) j) →
      (∀ i j l, covariance (fun ω => B i ω j) (fun ω => B i ω l) μ =
        (1 - ∑ t, (V t).toQuadraticForm' (β t)) / n * V i j l) →
      let h := fun i => (V i).toQuadraticForm' (β i)
      let H := ∑ i, h i
      let Y := fun i ω => dotProduct (β i) (X i ω)
      let y := fun ω => (∑ i, Y i ω) + ε ω
      let g := fun i ω => truncatedForm (k i) (w i) (u i) (B i ω)
      let T := fun ω => genomeEstimator n k (fun i => g i ω)
      (∀ i, MemLp (Y i) 2 μ ∧ variance (Y i) μ = h i) ∧
      variance y μ = (∑ i, h i) + variance ε μ ∧
      variance ε μ = 1 - H ∧ 0 ≤ H ∧ H ≤ 1 ∧
      (∀ i, MemLp (g i) 2 μ) ∧
      (∀ ω a, CoupledEstimates n k (fun i => g i ω) a ↔
        ∀ i, a i = knownTotalEstimator n (k i) (g i ω) (T ω)) ∧
      (∀ ω, CoupledEstimates n k (fun i => g i ω)
        (fun i => knownTotalEstimator n (k i) (g i ω) (T ω))) ∧
      (∀ ω, (∑ i, knownTotalEstimator n (k i) (g i ω) (T ω)) = T ω) ∧
      variance T μ = ((n : ℝ) / ((n : ℝ) - ∑ i, (k i : ℝ))) ^ 2 *
        ∑ i, variance (g i) μ ∧
      (∀ (K : ℕ), (∀ i, k i = K) →
        (∀ ω, T ω = (n : ℝ) / ((n : ℝ) - (m : ℝ) * K) * (∑ i, g i ω) -
          ((m : ℝ) * K) / ((n : ℝ) - (m : ℝ) * K)) ∧
        reportedGenomeVariance n m K =
          ((n : ℝ) / ((n : ℝ) - (m : ℝ) * K)) ^ 2 *
            (2 * (m : ℝ) * K / ((n : ℝ) - K) ^ 2)) ∧
      ((∀ i j, j.val < k i → (V i).mulVec (u i j) = w i j • u i j) →
        (∀ i, (∫ ω, g i ω ∂μ) =
          (k i : ℝ) * (1 - H) / n + retainedSignal (k i) (w i) (u i) (β i)) ∧
        (∀ i, (∫ ω, knownTotalEstimator n (k i) (g i ω) H ∂μ) =
          retainedSignal (k i) (w i) (u i) (β i)) ∧
        (∀ i, variance (g i) μ =
          2 * (k i : ℝ) * (1 - H) ^ 2 / (n : ℝ) ^ 2 +
            4 * (1 - H) / n * retainedSignal (k i) (w i) (u i) (β i)) ∧
        ((∀ i, β i = 0) → variance T μ =
          2 * (∑ i, (k i : ℝ)) / ((n : ℝ) - ∑ i, (k i : ℝ)) ^ 2)) ∧
      (∀ i, variance (fun ω => knownTotalEstimator n (k i) (g i ω) H) μ =
        variance (g i) μ) ∧
      (∀ (R : Ω → ℝ), MemLp R 2 μ → ∀ i,
        variance (fun ω => knownTotalEstimator n (k i) (g i ω) (R ω)) μ =
          variance (g i) μ + ((k i : ℝ) / n) ^ 2 * variance R μ +
            2 * ((k i : ℝ) / n) * covariance (g i) R μ ∧
        (covariance (g i) R μ = 0 →
          variance (fun ω => knownTotalEstimator n (k i) (g i ω) (R ω)) μ =
            variance (g i) μ + ((k i : ℝ) / n) ^ 2 * variance R μ))) ∧
    (∀ (m k : ℕ), (m : ℝ) * k < n →
      ((n : ℝ) / ((n : ℝ) - (m : ℝ) * k) < 2 ↔ 2 * (m : ℝ) * k < n)) ∧
    (let V : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 2
     let Vhat : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 4
     V.PosSemidef ∧ Vhat.PosSemidef ∧
       ∃ v : Fin 2 → ℝ, dotProduct v v = 1 ∧
         V.mulVec v = (3 / 2 : ℝ) • v ∧ Vhat.mulVec v = (5 / 4 : ℝ) • v ∧
         ((3 / 2) / (5 / 4) : ℝ) = 6 / 5 ∧ (6 / 5 : ℝ) ≠ 1) := by
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p k V Vhat β B what u hV _ _ _ hk _ hnk _ ho _ hpos hh hB hm hc h g A
    have hw (i) (hi : i ∈ kept p k) := hpos i (Finset.mem_filter.mp hi).2
    have hg : MemLp g 2 μ := form_mem hB
    have hA (b) : A.toQuadraticForm' b = truncatedForm k what u b := precision_apply b
    have meanA : (∫ ω, heritabilityEstimator n k A (B ω) ∂μ) =
        (n * (∫ ω, g ω ∂μ) - k) / ((n : ℝ) - k) := by
      simpa only [heritabilityEstimator, hA] using affine_integral hg n k ((n : ℝ) - k)
    have varA : variance (fun ω => heritabilityEstimator n k A (B ω)) μ =
        ((n : ℝ) / (n - k)) ^ 2 * variance g μ := by
      simpa only [heritabilityEstimator, hA] using affine_var hg n k ((n : ℝ) - k)
    refine ⟨hA, fun b => by rw [heritabilityEstimator, hA], hg,
      fun i _ => term_integral hB hm hc _ _, ?_, ?_⟩
    · intro w he
      have meanE i := term_integral hB hm hc (what i) (u i)
      have me i (hi : i.val < k) : (∫ ω, projTerm (what i) (u i) B ω ∂μ) =
          ((1 - h) * w i / n + w i ^ 2 * dotProduct (u i) β ^ 2) / what i := by
        rw [meanE i, eigen_quad (by simpa using ho i i) (he i hi), eigen_mean hV (he i hi)]
        dsimp only [h]; ring
      refine ⟨me, ?_, ?_⟩
      · intro hβ i hi
        rw [me i hi]; simp [h, hβ, quad_apply]; ring
      · intro hmatch S
        have he' i (hi : i ∈ kept p k) : V.mulVec (u i) = what i • u i := by
          have hi' := (Finset.mem_filter.mp hi).2
          rw [hmatch i hi', he i hi']
        have hS : retainedSignal k what u β = S := Finset.sum_congr rfl fun i hi => by
          rw [hmatch i (Finset.mem_filter.mp hi).2]
        obtain ⟨hmean, hvar⟩ := matched_stats hB hV hk hm hc ho hw he'
        rw [hS] at hmean hvar
        change (∫ ω, g ω ∂μ) = k * ((1-h) / n) + S at hmean
        change variance g μ = 2 * k * ((1-h) / n) ^ 2 + 4 * ((1-h) / n) * S at hvar
        have hcorrect : (∫ ω, heritabilityEstimator n k A (B ω) ∂μ) =
            (n * S - k * h) / ((n : ℝ) - k) := by
          rw [meanA, hmean]; congr 1; field_simp; ring
        have hd : (n : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnk)
        have hb := signal_bounds (β := β) hV ho hw he'
        rw [hS] at hb
        refine ⟨by rw [hmean]; ring, hb.1, hb.2, hcorrect, ?_, ?_⟩
        · intro hs; rw [hcorrect, hs]; field_simp
        · intro hβ
          have h₀ : h = 0 := by simp [h, hβ, quad_apply]
          have s₀ : S = 0 := by simp [S, retainedSignal, hβ]
          rw [h₀, s₀] at hvar
          constructor
          · rw [hvar]; ring
          · rw [varA, hvar]; field_simp; ring
    · intro δ η _ _ hq he
      have hb := form_error (β := β) hB
        (div_nonneg (sub_nonneg.mpr hh.2) (by positivity)) hk hm hc hw
        (fun i hi => hq i (Finset.mem_filter.mp hi).2)
        (fun i hi => he i (Finset.mem_filter.mp hi).2)
      simp only [← mul_div_assoc] at hb
      refine ⟨hb, ?_⟩
      rw [meanA, corrected_error hn₀]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  · intro m p V Vhat β X B ε k w u hV _ hk hs _ ho _ hw hX _ hcX hXX hXε hε hy hB hBB hm hc
      h H Y y g T
    have hY (i) : MemLp (Y i) 2 μ := memLp_dotProduct (hX i) _
    have hvY (i) : variance (Y i) μ = h i := by
      rw [← covariance_self (hY i).aemeasurable]
      simpa only [Y, h, quad_apply, hcX] using
        covariance_dotProduct_dotProduct (hX i) (hX i) (β i) (β i)
    have hiY i j (hij : i ≠ j) : IndepFun (Y i) (Y j) μ :=
      (hXX i j hij).comp (dot_measurable _) (dot_measurable _)
    have hsumY := memLp_finsetSum Finset.univ (fun i _ => hY i)
    have hcovY : covariance (fun ω => ∑ i, Y i ω) ε μ = 0 := by
      rw [covariance_fun_sum_left hY hε]
      apply Finset.sum_eq_zero
      intro i _
      exact ((hXε i).comp (dot_measurable (β i)) measurable_id).covariance_eq_zero (hY i) hε
    have hvy : variance y μ = H + variance ε μ := by
      dsimp only [y]
      rw [variance_fun_add hsumY hε, hcovY, indep_var_sum hY hiY]; simp [H, hvY]
    change variance y μ = 1 at hy
    have hg i : MemLp (g i) 2 μ := form_mem (hB i)
    have hgg i j (hij : i ≠ j) : IndepFun (g i) (g j) μ :=
      (hBB i j hij).comp form_measurable form_measurable
    have sol ω := coupled_solution k (fun i => g i ω) hn (fun i => (hk i).2.2) hs
    have hvT : variance T μ = _ := total_var (n := n) k hg hgg
    refine ⟨fun i => ⟨hY i, hvY i⟩, hvy, by linarith,
      Finset.sum_nonneg (fun i _ => (hvY i) ▸ variance_nonneg (Y i) μ),
      by linarith [variance_nonneg ε μ], hg, fun ω => (sol ω).1,
      fun ω => ((sol ω).1 _).2 (fun _ => rfl), fun ω => (sol ω).2, hvT, ?_, ?_, ?_, ?_⟩
    · intro K hall
      have hK : (∑ i, (k i : ℝ)) = (m : ℝ) * K := by simp [hall]
      refine ⟨fun ω => ?_, ?_⟩
      · simp only [T, genomeEstimator, hK]; ring
      · unfold reportedGenomeVariance heritabilityVariance; field_simp; ring
    · intro he
      have matchL i := matched_stats (hB i) (hV i).1 (hk i).1 (hm i) (hc i) (ho i)
        (fun j hj => hw i j (Finset.mem_filter.mp hj).2)
        (fun j hj => he i j (Finset.mem_filter.mp hj).2)
      have hmL i : (∫ ω, g i ω ∂μ) =
          k i * (1 - H) / n + retainedSignal (k i) (w i) (u i) (β i) := by
        rw [(matchL i).1]; ring
      have hvL i : variance (g i) μ = 2 * k i * (1-H) ^ 2 / (n : ℝ) ^ 2 +
          4 * (1-H) / n * retainedSignal (k i) (w i) (u i) (β i) := by
        rw [(matchL i).2]; ring
      refine ⟨hmL, fun i => ?_, hvL, ?_⟩
      · unfold knownTotalEstimator
        rw [integral_sub ((hg i).integrable one_le_two) (integrable_const _),
          hmL]; simp; ring
      · intro hb
        have h₀ : H = 0 := by simp [H, h, hb, quad_apply]
        have hv₀ i : variance (g i) μ = (2 / (n : ℝ) ^ 2) * k i := by
          rw [hvL, h₀]; simp [hb, retainedSignal]; ring
        rw [hvT]; simp only [hv₀, ← Finset.mul_sum]; field_simp
    · intro i; exact variance_sub_const (hg i).aestronglyMeasurable _
    · intro R hR i
      have hr := random_total_var (hg i) hR ((k i : ℝ) / n)
      exact ⟨hr, fun hz => by rw [hz, mul_zero, add_zero] at hr; exact hr⟩
  · intro m k hmk
    rw [div_lt_iff₀ (sub_pos.mpr hmk)]; constructor <;> intro h <;> linarith
  · intro V Vhat
    have psd (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
        Matrix.PosSemidef (fun i j : Fin 2 => if i = j then (1 : ℝ) else a) := by
      apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      · change (Matrix.conjTranspose _ : Matrix (Fin 2) (Fin 2) ℝ) = _
        ext i j
        change star (if j = i then (1 : ℝ) else a) = if i = j then 1 else a
        simp [eq_comm]
      · intro x
        simp [mulVec, dotProduct, Fin.sum_univ_two]
        nlinarith [mul_nonneg ha (sq_nonneg (x 0 + x 1)),
          mul_nonneg (sub_nonneg.mpr ha') (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))]
    refine ⟨psd (1/2) (by norm_num) (by norm_num), psd (1/4) (by norm_num) (by norm_num),
      fun _ => 1 / Real.sqrt 2, ?_, ?_, ?_, by norm_num, by norm_num⟩
    · simp [dotProduct]; field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    · ext i; fin_cases i <;> norm_num [V, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · ext i; fin_cases i <;> norm_num [Vhat, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

end WantedExt.Biology.TruncatedSVDHeritabilityWanted
