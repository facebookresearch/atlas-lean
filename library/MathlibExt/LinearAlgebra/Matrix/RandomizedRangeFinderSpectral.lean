/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.RandomizedRangeFinder
import Mathlib.Probability.ProductMeasure
import MathlibExt.Probability.Distributions.CochranTheorem
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Stirling
import MathlibExt.Probability.Distributions.StdGaussianHyperplane
import Mathlib.Analysis.Convex.Integral
import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import MathlibExt.Probability.Statistics.SteinLemma
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Analysis.InnerProductSpace.EckartYoungFrobenius

/-!
# Average spectral error of the randomized range finder

The deterministic estimate matches the leading right-singular coordinates with a
minimum-norm right inverse of the leading Gaussian block. After conditioning on
that block, Gaussian comparison bounds the remaining scaled product in operator
norm. Leave-one-row projections give the inverse's Frobenius moment; a Gaussian
probe and moments of the same projections bound its operator norm.
-/


open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace InnerProduct Matrix Topology ENNReal

namespace MathlibExt.LinearAlgebra.Matrix.RandomizedRangeFinderWanted

noncomputable section

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- Comparison with any prescribed coefficients in the sample range. This avoids a rank-dependent
-- formula for the projection itself.
private lemma residual_norm_le_difference {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin l) ℝ) (x : V n) (z : V l) :
    ‖residual A Ω x‖ ≤ ‖Matrix.toEuclideanLin A x - Matrix.toEuclideanLin (A * Ω) z‖ := by
  let Y := Matrix.toEuclideanLin (A * Ω)
  let y := Matrix.toEuclideanLin A x
  change ‖y - (LinearMap.range Y).starProjection y‖ ≤ ‖y - Y z‖
  rw [Submodule.starProjection_minimal]
  let w : LinearMap.range Y := ⟨Y z, ⟨z, rfl⟩⟩
  have hb : BddBelow (Set.range fun v : LinearMap.range Y => ‖y - (v : V m)‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  exact ciInf_le hb w

private lemma norm_residual_le_comp_sub {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin l) ℝ) (Q : V n →L[ℝ] V l) :
    ‖residual A Ω‖ ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap -
      (Matrix.toEuclideanLin (A * Ω)).toContinuousLinearMap.comp Q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let L := (Matrix.toEuclideanLin A).toContinuousLinearMap -
    (Matrix.toEuclideanLin (A * Ω)).toContinuousLinearMap.comp Q
  have h := residual_norm_le_difference A Ω x (Q x)
  change ‖residual A Ω x‖ ≤ ‖L x‖ at h
  exact h.trans (L.le_opNorm x)

private lemma norm_residual_le_data {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin l) ℝ) :
    ‖residual A Ω‖ ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ := by
  simpa using norm_residual_le_comp_sub A Ω 0

-- Distance to the sample range is an infimum of a continuous function in the
-- entries for each fixed coefficient vector. No constant-rank hypothesis is needed.
private lemma norm_apply_residual_eq_iInf {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin l) ℝ) (x : V n) :
    ‖residual A Ω x‖ = ⨅ z : V l, ‖Matrix.toEuclideanLin A x -
      Matrix.toEuclideanLin (A * Ω) z‖ := by
  let Y := Matrix.toEuclideanLin (A * Ω)
  change ‖Matrix.toEuclideanLin A x - (LinearMap.range Y).starProjection
      (Matrix.toEuclideanLin A x)‖ = _
  rw [Submodule.starProjection_minimal, ← Y.surjective_rangeRestrict.iInf_comp
    (fun y : LinearMap.range Y => ‖Matrix.toEuclideanLin A x - y‖)]
  rfl

private lemma continuous_sample_apply {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (z : V l) :
    Continuous (fun ω : Fin n × Fin l → ℝ =>
      Matrix.toEuclideanLin (A * Matrix.of fun i j => ω (i, j)) z) := by
  let L : (Fin n × Fin l → ℝ) →ₗ[ℝ] V m :=
    { toFun := fun ω => Matrix.toEuclideanLin (A * Matrix.of fun i j => ω (i, j)) z
      map_add' := by
        intro u v
        rw [show (Matrix.of fun i j => (u + v) (i, j)) =
          (Matrix.of fun i j => u (i, j)) + Matrix.of (fun i j => v (i, j)) from rfl,
          Matrix.mul_add, map_add, LinearMap.add_apply]
      map_smul' := by
        intro c u
        rw [show (Matrix.of fun i j => (c • u) (i, j)) =
          c • Matrix.of (fun i j => u (i, j)) from rfl, Matrix.mul_smul,
          map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  exact L.continuous_of_finiteDimensional

private lemma measurable_norm_apply_residual {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : V n) : Measurable (fun ω : Fin n × Fin l → ℝ =>
      ‖residual A (Matrix.of fun i j => ω (i, j)) x‖) := by
  simp only [norm_apply_residual_eq_iInf]
  apply UpperSemicontinuous.measurable
  refine upperSemicontinuous_ciInf (fun _ => ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩) ?_
  intro z
  exact (continuous_const.sub (continuous_sample_apply A z)).norm.upperSemicontinuous

private lemma norm_eq_ciSup_on_dense_set {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (hs : Dense s)
    (R : E →L[ℝ] F) : ‖R‖ = ⨆ x : s, ‖R x‖ / ‖(x : E)‖ := by
  have : Nonempty s := hs.nonempty.to_subtype
  have hbounded : BddAbove (Set.range fun x : s => ‖R x‖ / ‖(x : E)‖) :=
    ⟨‖R‖, by rintro _ ⟨x, rfl⟩; exact R.ratio_le_opNorm x⟩
  refine le_antisymm ?_ (ciSup_le fun x => R.ratio_le_opNorm x)
  let C := ⨆ x : s, ‖R x‖ / ‖(x : E)‖
  have hC : 0 ≤ C := le_ciSup_of_le hbounded (Classical.choice inferInstance) (by positivity)
  apply R.opNorm_le_bound hC
  have hclosed : IsClosed {x | ‖R x‖ ≤ C * ‖x‖} :=
    isClosed_le R.continuous.norm (continuous_const.mul continuous_norm)
  have hsub : s ⊆ {x | ‖R x‖ ≤ C * ‖x‖} := by
    intro x hx
    by_cases hz : x = 0
    · simp [hz]
    exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mp (le_ciSup hbounded ⟨x, hx⟩)
  intro x
  exact (closure_minimal hsub hclosed) (hs x)

private lemma measurable_norm_residual {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (fun ω : Fin n × Fin l → ℝ => ‖residual A (Matrix.of fun i j => ω (i, j))‖) := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.SeparableSpace.exists_countable_dense (α := V n)
  have := hsc.to_subtype
  have (ω : Fin n × Fin l → ℝ) := norm_eq_ciSup_on_dense_set hsd
    (residual A (Matrix.of fun i j => ω (i, j)))
  simp_rw [this]
  exact Measurable.iSup (fun x => (measurable_norm_apply_residual A (x : V n)).div_const _)

private lemma integrable_norm_residual {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun ω : Fin n × Fin l → ℝ => ‖residual A (Matrix.of fun i j => ω (i, j))‖)
      (gaussianMatrixLaw n l) := by
  let _ : IsProbabilityMeasure (gaussianMatrixLaw n l) := by
    unfold gaussianMatrixLaw
    infer_instance
  refine (integrable_const (‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ : ℝ)).mono'
    (measurable_norm_residual A).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_residual_le_data A _

/-! ### Gaussian rows and minimum-norm right inverses -/

private abbrev rowsLaw (k l : ℕ) : Measure (Fin k → V l) :=
  Measure.pi fun _ => stdGaussian (V l)

private lemma ae_stdGaussian_not_mem {l : ℕ} (K : Submodule ℝ (V l))
    (hK : Module.finrank ℝ K < l) : ∀ᵐ x ∂stdGaussian (V l), x ∉ K := by
  have hdim := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hdim
  have hpos : 0 < Module.finrank ℝ Kᗮ := by omega
  have hLaw : HasLaw (fun x => ‖Kᗮ.starProjection x‖ ^ 2)
      (chiSquareMeasure (Module.finrank ℝ Kᗮ)) (stdGaussian (V l)) :=
    ⟨by fun_prop, stdGaussian_map_norm_sq_starProjection _ hpos⟩
  have hae : ∀ᵐ x ∂stdGaussian (V l), ‖Kᗮ.starProjection x‖ ^ 2 ≠ 0 :=
    (hLaw.ae_iff (p := fun t => t ≠ 0) (by fun_prop)).2 (Measure.ae_ne _ _)
  filter_upwards [hae] with x hx hmem
  exact hx (by simp [Submodule.starProjection_orthogonal_apply_eq_zero hmem])

-- The Gram determinant gives a measurable description of the full-row-rank event.
private lemma measurableSet_independent {k l : ℕ} :
    MeasurableSet {r : Fin k → V l | LinearIndependent ℝ r} := by
  simp_rw [← Matrix.det_gram_ne_zero_iff_linearIndependent]
  have hc : Continuous (fun r : Fin k → V l => (Matrix.gram ℝ r).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    change Continuous (fun r : Fin k → V l => ⟪r i, r j⟫)
    fun_prop
  exact (isOpen_ne_fun hc continuous_const).measurableSet

private lemma ae_independent_rows {k l : ℕ} (hkl : k ≤ l) :
    ∀ᵐ r ∂rowsLaw k l, LinearIndependent ℝ r := by
  induction k with
  | zero => exact ae_of_all _ fun _ => linearIndependent_empty_type
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => V l) 0
    have he : MeasurePreserving e (rowsLaw (k + 1) l) ((stdGaussian (V l)).prod (rowsLaw k l)) :=
      measurePreserving_piFinSuccAbove (fun _ => stdGaussian (V l)) 0
    have hMeas := (measurableSet_independent (k := k + 1) (l := l)).preimage e.symm.measurable
    have hProd : ∀ᵐ z ∂(stdGaussian (V l)).prod (rowsLaw k l), LinearIndependent ℝ (e.symm z) := by
      apply (Measure.ae_prod_iff_ae_ae hMeas).mpr
      apply (Measure.ae_ae_comm (p := fun x r => LinearIndependent ℝ (e.symm (x, r))) hMeas).mpr
      filter_upwards [ih (by omega)] with r hr
      let K := Submodule.span ℝ (Set.range r)
      have hK : Module.finrank ℝ K < l :=
        (finrank_range_le_card r).trans_lt (by simpa using (show k < l by omega))
      filter_upwards [ae_stdGaussian_not_mem K hK] with x hx
      change LinearIndependent ℝ (Fin.insertNth 0 x r)
      have hc : Fin.insertNth 0 x r = Fin.cons (α := fun _ : Fin (k + 1) => V l) x r := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> simp
      rw [hc]
      exact linearIndependent_finCons.2 ⟨hr, hx⟩
    simpa only [MeasurableEquiv.symm_apply_apply] using he.quasiMeasurePreserving.ae hProd

-- Matrix of the Gaussian row map, and a measurable minimum-norm right inverse
-- on the full-rank event. The value on its null complement is immaterial.
private def rowMatrix {k l : ℕ} (r : Fin k → V l) : Matrix (Fin k) (Fin l) ℝ :=
  Matrix.of fun i j => r i j

private def rowInverse {k l : ℕ} (r : Fin k → V l) : Matrix (Fin l) (Fin k) ℝ :=
  (rowMatrix r)ᵀ * (Matrix.gram ℝ r)⁻¹

private lemma gram_eq_rowMatrix_mul_transpose {k l : ℕ} (r : Fin k → V l) :
    Matrix.gram ℝ r = rowMatrix r * (rowMatrix r)ᵀ := by
  ext i j
  simp [Matrix.gram_apply, Matrix.mul_apply, rowMatrix, PiLp.inner_apply, RCLike.inner_apply,
    mul_comm]

private lemma mul_rowInverse_eq_one {k l : ℕ} {r : Fin k → V l} (hr : LinearIndependent ℝ r) :
    rowMatrix r * rowInverse r = 1 := by
  unfold rowInverse
  rw [← Matrix.mul_assoc, ← gram_eq_rowMatrix_mul_transpose]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hr))

private lemma measurable_rowInverse {k l : ℕ} :
    Measurable (rowInverse (k := k) (l := l)) := by
  unfold rowInverse
  have hgram : Continuous (fun r : Fin k → V l => Matrix.gram ℝ r) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun r : Fin k → V l => ⟪r i, r j⟫)
    fun_prop
  have hrow : Continuous (rowMatrix (k := k) (l := l)) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun r : Fin k → V l => r i j)
    fun_prop
  have hinv : Measurable (fun r : Fin k → V l => (Matrix.gram ℝ r)⁻¹) := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    refine hgram.matrix_det.measurable.inv.smul ?_
    apply Continuous.measurable
    apply continuous_matrix
    intro i j
    change Continuous (fun r : Fin k → V l => (Matrix.gram ℝ r).adjugate i j)
    simp only [Matrix.adjugate_apply]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro s t
    by_cases h : s = j
    · subst s
      have hu : (fun r : Fin k → V l => ((Matrix.gram ℝ r).updateRow j (Pi.single i 1)) j t) =
          fun _ => Pi.single (M := fun _ : Fin k => ℝ) i 1 t := by
        funext r
        simp
      exact hu.symm ▸ continuous_const
    · simp only [Matrix.updateRow_ne h]
      exact (continuous_apply t).comp ((continuous_apply s).comp hgram)
  have htranspose : Continuous (fun r : Fin k → V l => (rowMatrix r)ᵀ) := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).comp ((continuous_apply j).comp hrow)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (fun r : Fin k → V l => ∑ t, (rowMatrix r)ᵀ i t * (Matrix.gram ℝ r)⁻¹ t j)
  exact Finset.measurable_sum _ fun t _ =>
    ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp htranspose.measurable)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp hinv))

private def leaveOneSpan {k l : ℕ} (r : Fin (k + 1) → V l) (i : Fin (k + 1)) :
    Submodule ℝ (V l) := Submodule.span ℝ (Set.range (fun j : Fin k => r (i.succAbove j)))

private lemma inner_rowInverse_single {k l : ℕ} {r : Fin (k + 1) → V l}
    (hr : LinearIndependent ℝ r) (i j : Fin (k + 1)) :
    ⟪r j, Matrix.toEuclideanLin (rowInverse r) (EuclideanSpace.single i 1)⟫ =
      if j = i then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => M j i)
    (mul_rowInverse_eq_one hr)
  simpa [Matrix.mul_apply, Matrix.one_apply, rowMatrix, PiLp.inner_apply, RCLike.inner_apply,
    EuclideanSpace.single, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using h

-- The minimum-norm coefficient vector for a coordinate is the normalized
-- projection of the corresponding row orthogonally to all other rows.
private lemma rowInverse_single_eq {k l : ℕ} {r : Fin (k + 1) → V l}
    (hr : LinearIndependent ℝ r) (i : Fin (k + 1)) :
    let v := (leaveOneSpan r i)ᗮ.starProjection (r i)
    Matrix.toEuclideanLin (rowInverse r) (EuclideanSpace.single i 1) = (‖v‖ ^ 2)⁻¹ • v := by
  intro v
  let K := leaveOneSpan r i
  let w := Matrix.toEuclideanLin (rowInverse r) (EuclideanSpace.single i 1)
  have hi : r i ∉ K := by
    intro hi'
    rw [linearIndependent_iff_notMem_span] at hr
    apply hr i
    refine Submodule.span_mono ?_ hi'
    rintro _ ⟨j, rfl⟩
    exact ⟨i.succAbove j, ⟨Set.mem_univ _, i.succAbove_ne j⟩, rfl⟩
  have hv' : v ≠ 0 := by
    change Kᗮ.starProjection (r i) ≠ 0
    rw [K.starProjection_orthogonal_val, sub_ne_zero]
    intro h
    exact hi (h.symm ▸ K.starProjection_apply_mem (r i))
  have hvmem : v ∈ Submodule.span ℝ (Set.range r) := by
    change Kᗮ.starProjection (r i) ∈ _
    rw [K.starProjection_orthogonal_val]
    apply Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self i))
    refine Submodule.span_mono ?_ (K.starProjection_apply_mem (r i))
    rintro _ ⟨j, rfl⟩
    exact Set.mem_range_self (i.succAbove j)
  have hwmem : w ∈ Submodule.span ℝ (Set.range r) := by
    let M := (Matrix.gram ℝ r)⁻¹
    have hw : w = ∑ j, M j i • r j := by
      ext a
      dsimp only [w]
      simp [EuclideanSpace.single, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        rowInverse, M, rowMatrix, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, mul_comm]
    rw [hw]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  have hmatch (j : Fin (k + 1)) : ⟪w - (‖v‖ ^ 2)⁻¹ • v, r j⟫ = 0 := by
    have hw := inner_rowInverse_single hr i j
    change ⟪r j, w⟫ = _ at hw
    rw [← real_inner_comm] at hw
    rw [inner_sub_left, hw, real_inner_smul_left]
    by_cases hij : j = i
    · subst j
      have h : ⟪v, r i⟫ = ‖v‖ ^ 2 := Kᗮ.re_inner_starProjection_eq_normSq _
      simp [h, hv']
    · have h : ⟪v, r j⟫ = 0 := by
        have hv : v ∈ Kᗮ := Kᗮ.starProjection_apply_mem _
        apply (K.mem_orthogonal' _).mp hv
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (x := j) (y := i) hij
        exact Submodule.subset_span ⟨a, congrArg r ha⟩
      simp [hij, h]
  let d := w - (‖v‖ ^ 2)⁻¹ • v
  apply sub_eq_zero.mp
  change d = 0
  have hK : Submodule.span ℝ (Set.range r) ≤ (ℝ ∙ d)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change r j ∈ (ℝ ∙ d)ᗮ
    apply (Submodule.mem_orthogonal' (ℝ ∙ d) _).mpr
    intro u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [real_inner_smul_right]
    have hz : ⟪r j, d⟫ = 0 := (real_inner_comm _ _).trans (hmatch j)
    rw [hz, mul_zero]
  have hw' : d ∈ Submodule.span ℝ (Set.range r) :=
    Submodule.sub_mem _ hwmem (Submodule.smul_mem _ _ hvmem)
  have h := (Submodule.mem_orthogonal' (ℝ ∙ d) d).mp (hK hw') d
    (Submodule.mem_span_singleton_self d)
  exact inner_self_eq_zero.mp h

private lemma norm_sq_rowInverse_single {k l : ℕ} {r : Fin (k + 1) → V l}
    (hr : LinearIndependent ℝ r) (i : Fin (k + 1)) :
    ‖Matrix.toEuclideanLin (rowInverse r) (EuclideanSpace.single i 1)‖ ^ 2 =
      (‖(leaveOneSpan r i)ᗮ.starProjection (r i)‖ ^ 2)⁻¹ := by
  rw [rowInverse_single_eq hr, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
  by_cases h : ‖(leaveOneSpan r i)ᗮ.starProjection (r i)‖ = 0
  · simp only [h, zero_pow (by decide : (2 : ℕ) ≠ 0), inv_zero, mul_zero]
  · field_simp

private lemma integral_rpow_norm_sq_column_rowInverse {k l : ℕ} (hkl : k < l) (q : ℝ)
    (hq : -((l : ℝ) - k) / 2 < -q) (i : Fin (k + 1)) :
    ∫ r, (‖Matrix.toEuclideanLin (rowInverse r) (EuclideanSpace.single i 1)‖ ^ 2) ^ q
      ∂rowsLaw (k + 1) l = Real.Gamma (((l : ℝ) - k) / 2 - q) /
        (Real.Gamma (((l : ℝ) - k) / 2) * (1 / 2 : ℝ) ^ (-q)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => V l) i
  let μ := stdGaussian (V l)
  let ν := rowsLaw k l
  let f (r : Fin (k + 1) → V l) :=
    (‖Matrix.toEuclideanLin (rowInverse r) (EuclideanSpace.single i 1)‖ ^ 2) ^ q
  let c := Real.Gamma (((l : ℝ) - k) / 2 - q) /
    (Real.Gamma (((l : ℝ) - k) / 2) * (1 / 2 : ℝ) ^ (-q))
  change _ = c
  have hm : Measurable f := by
    let T : Matrix (Fin l) (Fin (k + 1)) ℝ →ₗ[ℝ] V l :=
      (LinearMap.applyₗ' ℝ (EuclideanSpace.single i 1)).comp Matrix.toEuclideanLin.toLinearMap
    have hT := T.continuous_of_finiteDimensional.measurable.comp measurable_rowInverse
    exact (show Measurable (fun t : ℝ => t ^ q) by fun_prop).comp (hT.norm.pow_const 2)
  have he : MeasurePreserving e (rowsLaw (k + 1) l) (μ.prod ν) :=
    measurePreserving_piFinSuccAbove (fun _ => stdGaussian (V l)) i
  let g (z : V l × (Fin k → V l)) := f (e.symm z)
  have hg : Measurable g := hm.comp e.symm.measurable
  have hProd : ∀ᵐ z ∂μ.prod ν, LinearIndependent ℝ (e.symm z) :=
    he.symm.quasiMeasurePreserving.ae (ae_independent_rows (by omega))
  have hae : ∀ᵐ r ∂ν, ∀ᵐ x ∂μ, LinearIndependent ℝ (e.symm (x, r)) :=
    (Measure.ae_ae_comm (p := fun x r => LinearIndependent ℝ (e.symm (x, r)))
      (measurableSet_independent.preimage e.symm.measurable)).1 (Measure.ae_ae_of_ae_prod hProd)
  have hval : ∀ᵐ r ∂ν, (∫ x, g (x, r) ∂μ) = c := by
    filter_upwards [hae, ae_independent_rows (k := k) (l := l) (by omega)] with r hfull hr
    let S := Submodule.span ℝ (Set.range r)
    let d := Module.finrank ℝ Sᗮ
    have hspan : Module.finrank ℝ S = k := by
      simpa [S] using finrank_span_eq_card hr
    have hdim := S.finrank_add_finrank_orthogonal
    rw [hspan, finrank_euclideanSpace_fin] at hdim
    have hd : 0 < d := by change 0 < Module.finrank ℝ Sᗮ; omega
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hdim' : (k : ℝ) + d = l := by exact_mod_cast hdim
    have hcast : (d : ℝ) = l - k := by linarith
    have hfun : (fun x => g (x, r)) =ᵐ[μ] (fun x => (‖Sᗮ.starProjection x‖ ^ 2) ^ (-q)) := by
      filter_upwards [hfull] with x hx
      change f (Fin.insertNth i x r) = _
      have hh : leaveOneSpan (Fin.insertNth i x r) i = S := by
        unfold leaveOneSpan S
        congr 2
        funext a
        simp
      dsimp only [f]
      change LinearIndependent ℝ (Fin.insertNth i x r) at hx
      rw [norm_sq_rowInverse_single hx, hh, Fin.insertNth_apply_same, Real.inv_rpow (by positivity),
        Real.rpow_neg (by positivity)]
    rw [integral_congr_ae hfun]
    rw [← integral_map (φ := fun x => ‖Sᗮ.starProjection x‖ ^ 2) (f := fun y : ℝ => y ^ (-q))
      (by fun_prop) (by fun_prop), stdGaussian_map_norm_sq_starProjection _ hd]
    have h := integral_rpow_gammaMeasure (a := (d : ℝ) / 2) (r := 1 / 2) (p := -q)
      (by linarith) (by norm_num) (by rw [hcast]; linarith)
    change (∫ y : ℝ, y ^ (-q) ∂gammaMeasure ((d : ℝ) / 2) (1 / 2)) = c
    rw [h, hcast]
    rfl
  have hcast : (k : ℝ) < l := by exact_mod_cast hkl
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (by positivity))
  have hInt : Integrable g (μ.prod ν) := by
    apply (integrable_prod_iff' hg.aestronglyMeasurable).mpr
    constructor
    · exact hval.mono fun r hr => Integrable.of_integral_ne_zero (hr.trans_ne hc.ne')
    · apply (integrable_const c).congr
      filter_upwards [hval] with r hr
      have hn (x : V l) : 0 ≤ g (x, r) := Real.rpow_nonneg (sq_nonneg _) _
      simpa only [Real.norm_of_nonneg (hn _)] using hr.symm
  change (∫ r, f r ∂rowsLaw (k + 1) l) = c
  rw [← he.symm.integral_comp' f, integral_prod_symm _ hInt]
  rw [integral_congr_ae hval]
  simp [ν]

private lemma integral_norm_sq_column_rowInverse {k l : ℕ} (hk : k + 2 < l)
    (i : Fin (k + 1)) :
    ∫ r, ‖Matrix.toEuclideanLin (rowInverse r) (EuclideanSpace.single i 1)‖ ^ 2
      ∂rowsLaw (k + 1) l = ((l : ℝ) - k - 2)⁻¹ := by
  have hkl : (k : ℝ) + 2 < l := by exact_mod_cast hk
  let a : ℝ := ((l : ℝ) - k) / 2 - 1
  have ha : 0 < a := by dsimp [a]; linarith
  have h := integral_rpow_norm_sq_column_rowInverse (k := k) (l := l) (by omega) 1 (by linarith) i
  simp only [Real.rpow_one, Real.rpow_neg_one] at h
  have hrec : Real.Gamma (((l : ℝ) - k) / 2) = a * Real.Gamma a := by
    have he : a + 1 = ((l : ℝ) - k) / 2 := by dsimp [a]; ring
    rw [← he, Real.Gamma_add_one ha.ne']
  rw [hrec] at h
  have hd : a * Real.Gamma a * (1 / 2 : ℝ)⁻¹ =
      Real.Gamma a * ((l : ℝ) - k - 2) := by dsimp [a]; ring
  rw [hd, ← div_div, div_self (Real.Gamma_pos_of_pos ha).ne', one_div] at h
  exact h

private def flattenRows (n l : ℕ) : (Fin n → V l) ≃ᵐ (Fin n × Fin l → ℝ) :=
  (MeasurableEquiv.piCongrRight fun _ => (MeasurableEquiv.toLp 2 (Fin l → ℝ)).symm).trans
    (MeasurableEquiv.curry _ _ _).symm

private lemma flattenRows_preserving (n l : ℕ) :
    MeasurePreserving (flattenRows n l) (rowsLaw n l) (Measure.pi fun _ => gaussianReal 0 1) := by
  let entryLaw (d : ℕ) := Measure.pi fun _ : Fin d => gaussianReal 0 1
  have h : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin l → ℝ)) (entryLaw l)
      (stdGaussian (V l)) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin l) ℝ).symm
      (Measure.pi fun _ : Fin n => entryLaw l) (Measure.pi fun _ => gaussianReal 0 1) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).symm.measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi, entryLaw] using
      Measure.infinitePi_map_curry_symm (fun (_ : Fin n) (_ : Fin l) => gaussianReal 0 1)
  exact hc.comp (measurePreserving_pi _ _ fun _ => h.symm)

private def transposedRows (k l : ℕ) : (Fin k → V l) ≃ᵐ (Fin l → V k) :=
  ((flattenRows k l).trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.prodComm _ _))).trans (flattenRows l k).symm

private lemma transposedRows_preserving (k l : ℕ) :
    MeasurePreserving (transposedRows k l) (rowsLaw k l) (rowsLaw l k) := by
  apply (flattenRows_preserving l k).symm.comp
  exact (measurePreserving_piCongrLeft (fun _ : Fin l × Fin k => gaussianReal 0 1)
    (Equiv.prodComm _ _)).comp (flattenRows_preserving k l)

private def mixRows {k l : ℕ} (Q : V k ≃ₗᵢ[ℝ] V k) : (Fin k → V l) ≃ᵐ (Fin k → V l) :=
  (transposedRows k l).trans ((MeasurableEquiv.piCongrRight fun _ => Q.toMeasurableEquiv).trans
    (transposedRows k l).symm)

private lemma mixRows_preserving {k l : ℕ} (Q : V k ≃ₗᵢ[ℝ] V k) :
    MeasurePreserving (mixRows (l := l) Q) (rowsLaw k l) (rowsLaw k l) := by
  have hQ : MeasurePreserving Q.toMeasurableEquiv (stdGaussian (V k)) (stdGaussian (V k)) :=
    ⟨by fun_prop, stdGaussian_map Q⟩
  exact (transposedRows_preserving k l).symm.comp
    ((measurePreserving_pi _ _ fun _ => hQ).comp (transposedRows_preserving k l))

private lemma mixRows_apply {k l : ℕ} (Q : V k ≃ₗᵢ[ℝ] V k) (r : Fin k → V l)
    (i : Fin k) (j : Fin l) : mixRows Q r i j = (Q (WithLp.toLp 2 (fun a => r a j))) i := rfl

-- The norm of the right inverse is unchanged by orthogonal mixing if the input
-- is mixed by the same isometry. Use the actual matrix of that isometry.
private lemma rowMatrix_mixRows {k l : ℕ} (Q : V k ≃ₗᵢ[ℝ] V k) (r : Fin k → V l) :
    rowMatrix (mixRows Q r) = Matrix.toEuclideanLin.symm Q.toLinearEquiv.toLinearMap *
      rowMatrix r := by
  ext i j
  rw [show rowMatrix (mixRows Q r) i j = mixRows Q r i j from rfl, mixRows_apply]
  have h := Matrix.toEuclideanLin.apply_symm_apply Q.toLinearEquiv.toLinearMap
  have h' := congrArg (fun A : V k →ₗ[ℝ] V k => A (WithLp.toLp 2 (fun a => r a j))) h
  have h'' : (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm Q.toLinearEquiv.toLinearMap)
      (WithLp.toLp 2 (fun a => r a j))) i = (Q (WithLp.toLp 2 (fun a => r a j))) i :=
    congrArg (fun v : V k => v i) h'
  rw [← h'']
  rfl

private lemma rowInverse_mixRows_mul {k l : ℕ} (Q : V k ≃ₗᵢ[ℝ] V k) (r : Fin k → V l)
    (hr : LinearIndependent ℝ r) :
    rowInverse (mixRows Q r) * Matrix.toEuclideanLin.symm Q.toLinearEquiv.toLinearMap =
      rowInverse r := by
  let U := Matrix.toEuclideanLin.symm Q.toLinearEquiv.toLinearMap
  let W := Matrix.toEuclideanLin.symm Q.symm.toLinearEquiv.toLinearMap
  have hUt : Uᵀ = W := by
    apply Matrix.toEuclideanLin.injective
    have hconj (A : Matrix (Fin k) (Fin k) ℝ) : Aᵀ = Aᴴ := by ext; simp
    rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change
      (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm Q.toLinearEquiv.toLinearMap)).adjoint =
        Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm Q.symm.toLinearEquiv.toLinearMap)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      Q.adjoint_toLinearMap_eq_symm]
  have hWU : W * U = 1 := by
    apply Matrix.toEuclideanLin.injective
    change Matrix.toLpLin 2 2 (W * U) = Matrix.toLpLin 2 2 1
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
    change
      (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm Q.symm.toLinearEquiv.toLinearMap)).comp
        (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm Q.toLinearEquiv.toLinearMap)) = _
    simp
  have hUW : U * W = 1 := by
    apply Matrix.toEuclideanLin.injective
    change Matrix.toLpLin 2 2 (U * W) = Matrix.toLpLin 2 2 1
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
    change
      (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm Q.toLinearEquiv.toLinearMap)).comp
        (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm Q.symm.toLinearEquiv.toLinearMap)) = _
    simp
  let G := Matrix.gram ℝ r
  let G' := Matrix.gram ℝ (mixRows Q r)
  have hG : G' = U * G * W := by
    dsimp only [G', G]
    rw [gram_eq_rowMatrix_mul_transpose (mixRows Q r), rowMatrix_mixRows,
      gram_eq_rowMatrix_mul_transpose r]
    change (U * rowMatrix r) * (U * rowMatrix r)ᵀ = _
    rw [Matrix.transpose_mul, hUt]
    simp only [Matrix.mul_assoc]
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hr)
  have hp : G' * (U * G⁻¹ * W) = 1 := by
    rw [hG]
    calc
      _ = U * (G * ((W * U) * G⁻¹)) * W := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWU, Matrix.one_mul, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, hUW]
  have hinv : G'⁻¹ = U * G⁻¹ * W := by
    have h := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => G'⁻¹ * X) hp
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ (Matrix.isUnit_det_of_right_inverse hp),
      Matrix.mul_one] using h.symm
  change rowInverse (mixRows Q r) * U = _
  unfold rowInverse
  rw [rowMatrix_mixRows]
  change ((U * rowMatrix r)ᵀ * G'⁻¹) * U = (rowMatrix r)ᵀ * G⁻¹
  rw [Matrix.transpose_mul, hUt, hinv]
  calc
    _ = (rowMatrix r)ᵀ * ((W * U) * (G⁻¹ * (W * U))) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hWU, Matrix.one_mul, Matrix.mul_one]

private lemma norm_rowInverse_rotate {k l : ℕ} (Q : V k ≃ₗᵢ[ℝ] V k) (r : Fin k → V l)
    (hr : LinearIndependent ℝ r) (x : V k) :
    ‖Matrix.toEuclideanLin (rowInverse (mixRows Q r)) (Q x)‖ =
      ‖Matrix.toEuclideanLin (rowInverse r) x‖ := by
  let U : Matrix (Fin k) (Fin k) ℝ := Matrix.toEuclideanLin.symm Q.toLinearEquiv.toLinearMap
  have hm : rowInverse (mixRows Q r) * U = rowInverse r := rowInverse_mixRows_mul Q r hr
  have h := congrArg (fun M : Matrix (Fin l) (Fin k) ℝ => Matrix.toLpLin 2 2 M x) hm
  change Matrix.toLpLin 2 2 (rowInverse (mixRows Q r) * U) x = _ at h
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply] at h
  have hU : Matrix.toLpLin 2 2 U = Q.toLinearEquiv.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  rw [hU] at h
  exact congrArg norm h

private lemma measurable_toEuclideanOp_rowInverse {k l : ℕ} :
    Measurable (fun r : Fin k → V l =>
      (Matrix.toEuclideanLin (rowInverse r)).toContinuousLinearMap) := by
  let T : Matrix (Fin l) (Fin k) ℝ →ₗ[ℝ] (V k →L[ℝ] V l) :=
    { toFun := fun M => (Matrix.toEuclideanLin M).toContinuousLinearMap
      map_add' := by
        intro M N
        apply ContinuousLinearMap.ext
        intro x
        change Matrix.toEuclideanLin (M + N) x = _
        simp
      map_smul' := by
        intro c M
        apply ContinuousLinearMap.ext
        intro x
        change Matrix.toEuclideanLin (c • M) x = _
        simp }
  change Measurable (T ∘ rowInverse)
  exact T.continuous_of_finiteDimensional.measurable.comp measurable_rowInverse

private lemma integral_norm_pow_rowInverse_apply {k l p : ℕ} (hkl : k < l)
    (hp : (p : ℝ) < l - k) (i : Fin (k + 1)) (x : V (k + 1)) :
    ∫ r, ‖Matrix.toEuclideanLin (rowInverse r) x‖ ^ p ∂rowsLaw (k + 1) l =
      (Real.Gamma (((l : ℝ) - k) / 2 - (p : ℝ) / 2) /
        (Real.Gamma (((l : ℝ) - k) / 2) * (1 / 2 : ℝ) ^ (-(p : ℝ) / 2))) * ‖x‖ ^ p := by
  let c := Real.Gamma (((l : ℝ) - k) / 2 - (p : ℝ) / 2) /
        (Real.Gamma (((l : ℝ) - k) / 2) * (1 / 2 : ℝ) ^ (-(p : ℝ) / 2))
  have hnat (u : V l) : (‖u‖ ^ 2) ^ ((p : ℝ) / 2) = ‖u‖ ^ p := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num only [Nat.cast_ofNat]
    rw [show 2 * ((p : ℝ) / 2) = p by ring, Real.rpow_natCast]
  have hi : (∫ r, ‖Matrix.toEuclideanLin (rowInverse r) (EuclideanSpace.single i 1)‖ ^ p
      ∂rowsLaw (k + 1) l) = c := by
    have h := integral_rpow_norm_sq_column_rowInverse hkl ((p : ℝ) / 2) (by linarith) i
    simpa only [hnat, neg_div, c] using h
  change _ = c * ‖x‖ ^ p
  by_cases h0 : p = 0
  · subst p
    simp only [pow_zero, integral_const, probReal_univ, one_smul] at hi ⊢
    simpa only [mul_one] using hi
  by_cases hx : x = 0
  · simp [hx, h0]
  let e := EuclideanSpace.single i (1 : ℝ)
  let x' := ‖x‖⁻¹ • x
  have hx' : ‖x'‖ = 1 := by simp [x', norm_smul, norm_pos_iff.mpr hx |>.ne']
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  let Q := (ℝ ∙ (x' - e))ᗮ.reflection
  have hQ : Q x' = e := Submodule.reflection_sub (hx'.trans he.symm)
  have hQx : Q x = ‖x‖ • e := by
    have h : ‖x‖ • x' = x := by simp [x', smul_smul, norm_ne_zero_iff.mpr hx]
    calc
      Q x = Q (‖x‖ • x') := congrArg Q h.symm
      _ = ‖x‖ • e := by rw [map_smul, hQ]
  let f (r : Fin (k + 1) → V l) := ‖Matrix.toEuclideanLin (rowInverse r) e‖ ^ p
  have hm := mixRows_preserving (l := l) Q
  have hae : ∀ᵐ r ∂rowsLaw (k + 1) l, LinearIndependent ℝ r := ae_independent_rows (by omega)
  have hpoint : (fun r => ‖Matrix.toEuclideanLin (rowInverse r) x‖ ^ p) =ᵐ[rowsLaw (k + 1) l]
      (fun r => ‖x‖ ^ p * f (mixRows Q r)) := by
    filter_upwards [hae] with r hr
    rw [← norm_rowInverse_rotate Q r hr x, hQx, map_smul, norm_smul, mul_pow, norm_norm]
  rw [integral_congr_ae hpoint, integral_const_mul, hm.integral_comp' f, hi, mul_comm]

/-! ### Gaussian moments and the operator-norm probe -/

-- The exponent bound follows by comparing the secant to a unit step of log Gamma.
private lemma gamma_ratio_le_rpow {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Gamma (x + a) / Gamma x ≤ (x + a) ^ a := by
  let y := x + a
  have hy : 0 < y := by dsimp [y]; positivity
  have hxy : x < y := by dsimp [y]; linarith
  have hy1 : y < y + 1 := by linarith
  have hs := convexOn_log_Gamma.slope_mono_adjacent (x := x) (y := y) (z := y + 1)
    (mem_Ioi.mpr hx) (mem_Ioi.mpr (by positivity)) hxy hy1
  simp only [Function.comp_apply] at hs
  rw [Gamma_add_one hy.ne', log_mul hy.ne' (Gamma_pos_of_pos hy).ne'] at hs
  have hs' : (log (Gamma y) - log (Gamma x)) / a ≤ log y := by
    have hdiff : y - x = a := by dsimp [y]; ring
    rwa [hdiff, add_sub_cancel_left, div_one, add_sub_cancel_right] at hs
  rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos hy _), log_div (Gamma_pos_of_pos hy).ne'
    (Gamma_pos_of_pos hx).ne', log_rpow hy]
  linarith only [(div_le_iff₀ ha).mp hs']

private lemma gamma_add_half_le {x : ℝ} (hx : 0 < x) :
    Gamma (x + 1 / 2) ≤ Real.sqrt x * Gamma x := by
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx (show 0 < x + 1 by positivity)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  rw [show 1 / 2 * x + 1 / 2 * (x + 1) = x + 1 / 2 by ring, Gamma_add_one hx.ne',
    ← sqrt_eq_rpow, ← sqrt_eq_rpow, sqrt_mul hx.le, ← mul_assoc, mul_comm (√(Gamma x)) (√x),
    mul_assoc, ← sq, sq_sqrt (Gamma_pos_of_pos hx).le] at h
  exact h

-- Half-integer Gamma lower bound with the normalization needed for the Gaussian probe.
private lemma rpow_le_gamma_sq_div_pi (p : ℕ) (hp : 1 ≤ p) :
    ((p : ℝ) / (2 * exp 1)) ^ p ≤ Gamma (((p : ℝ) + 1) / 2) ^ 2 / π := by
  let x : ℝ := ((p : ℝ) + 1) / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hg := Gamma_pos_of_pos hx
  have hdup := Gamma_mul_Gamma_add_half x
  rw [show 2 * x = (p : ℝ) + 1 by dsimp [x]; ring, Gamma_nat_eq_factorial,
    show 1 - ((p : ℝ) + 1) = -(p : ℝ) by ring, rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    rpow_natCast] at hdup
  have hst := Stirling.le_factorial_stirling p
  have hfactor : √x * √π ≤ √(2 * π * (p : ℝ)) := by
    rw [← sqrt_mul hx.le]
    apply sqrt_le_sqrt
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hx' : x ≤ 2 * p := by dsimp [x]; linarith
    convert mul_le_mul_of_nonneg_right hx' pi_pos.le using 1; ring
  have hpre : (√x * √π) * ((p : ℝ) / exp 1) ^ p ≤ (p.factorial : ℝ) :=
    (mul_le_mul_of_nonneg_right hfactor (by positivity)).trans hst
  have hpre' : ((√x * √π) * ((p : ℝ) / exp 1) ^ p) * ((2 : ℝ) ^ p)⁻¹ * √π ≤
      (p.factorial : ℝ) * ((2 : ℝ) ^ p)⁻¹ * √π := by gcongr
  have hpost : (p.factorial : ℝ) * ((2 : ℝ) ^ p)⁻¹ * √π ≤ √x * Gamma x ^ 2 := by
    rw [← hdup]
    calc
      _ ≤ Gamma x * (√x * Gamma x) := mul_le_mul_of_nonneg_left (gamma_add_half_le hx) hg.le
      _ = _ := by ring
  apply (le_div_iff₀ pi_pos).mpr
  apply le_of_mul_le_mul_left _ (sqrt_pos.2 hx)
  have hsimp : ((√x * √π) * ((p : ℝ) / exp 1) ^ p) * ((2 : ℝ) ^ p)⁻¹ * √π =
      √x * (((p : ℝ) / (2 * exp 1)) ^ p * π) := by
    rw [show (p : ℝ) / (2 * exp 1) = ((p : ℝ) / exp 1) / 2 by ring, div_pow]
    calc
      _ = √x * (((p : ℝ) / exp 1) ^ p * ((2 : ℝ) ^ p)⁻¹ * (√π * √π)) := by ring
      _ = _ := by
        rw [mul_self_sqrt pi_pos.le]
        have hpow : (((p : ℝ) / exp 1) / 2) ^ p =
            ((p : ℝ) / exp 1) ^ p * ((2 : ℝ) ^ p)⁻¹ := div_pow _ _ _ |>.trans (div_eq_mul_inv _ _)
        rw [hpow]
  rw [← hsimp]
  exact hpre'.trans hpost

-- Constants in the random-direction bound for the operator norm of a Gaussian pseudoinverse.
private lemma gaussian_probe_constant (k p : ℕ) (hk : 0 < k) (hp : 1 ≤ p) :
    (Gamma (((k : ℝ) + p) / 2) / Gamma ((k : ℝ) / 2)) *
      (π / ((2 : ℝ) ^ ((p : ℝ) / 2) * Gamma (((p : ℝ) + 1) / 2) ^ 2)) ≤
      (exp 1 * √((k : ℝ) + p) / p) ^ p := by
  let a := ((k : ℝ) + p) / 2
  let b := (p : ℝ) / (2 * exp 1)
  let d := Gamma (((p : ℝ) + 1) / 2) ^ 2
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hratio := gamma_ratio_le_rpow (x := (k : ℝ) / 2) (a := (p : ℝ) / 2)
    (by positivity) (by positivity)
  rw [show (k : ℝ) / 2 + (p : ℝ) / 2 = a by dsimp [a]; ring] at hratio
  have hd := rpow_le_gamma_sq_div_pi p hp
  change b ^ p ≤ d / π at hd
  have hd' : 0 < d := sq_pos_of_pos (Gamma_pos_of_pos (by positivity))
  have hupper : π / d ≤ (b ^ p)⁻¹ := by
    rw [← one_div]
    exact (div_le_div_iff₀ hd' (by positivity)).2 (by nlinarith [(le_div_iff₀ pi_pos).mp hd])
  have htwo : (0 : ℝ) < (2 : ℝ) ^ ((p : ℝ) / 2) := by positivity
  change _ * (π / (_ * d)) ≤ _
  rw [mul_comm ((2 : ℝ) ^ ((p : ℝ) / 2)) d, ← div_div]
  calc
    _ ≤ a ^ ((p : ℝ) / 2) * ((b ^ p)⁻¹ / (2 : ℝ) ^ ((p : ℝ) / 2)) := by
      exact mul_le_mul hratio (div_le_div_of_nonneg_right hupper htwo.le) (by positivity)
        (by positivity)
    _ = _ := by
      have hhalf (t : ℝ) (ht : 0 ≤ t) : t ^ ((p : ℝ) / 2) = √t ^ p := by
        rw [sqrt_eq_rpow, ← rpow_natCast (t ^ (1 / 2 : ℝ)) p, ← rpow_mul ht,
          show (1 / 2 : ℝ) * p = p / 2 by ring]
      rw [hhalf a ha, hhalf 2 (by norm_num), ← inv_pow, ← div_pow, ← mul_pow]
      congr 1
      have ha' : √a = √((k : ℝ) + p) / √2 := by
        exact sqrt_div (by positivity) _
      rw [ha']
      dsimp only [b]
      rw [inv_div]
      have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
      field_simp [ne_of_gt hp', ne_of_gt (sqrt_pos.2 (by norm_num : 0 < (2 : ℝ)))]
      simp [h2]

private lemma integral_rpow_sq_projected_gaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : Submodule ℝ E) {q : ℝ} (hr : 0 < Module.finrank ℝ K)
    (hq : -(Module.finrank ℝ K : ℝ) / 2 < q) :
    ∫ x, (‖K.starProjection x‖ ^ 2) ^ q ∂stdGaussian E =
      Gamma ((Module.finrank ℝ K : ℝ) / 2 + q) /
        (Gamma ((Module.finrank ℝ K : ℝ) / 2) * (1 / 2 : ℝ) ^ q) := by
  rw [← integral_map (φ := fun x => ‖K.starProjection x‖ ^ 2) (f := fun t : ℝ => t ^ q)
    (by fun_prop) (by fun_prop), stdGaussian_map_norm_sq_starProjection K hr]
  have hr' : 0 < (Module.finrank ℝ K : ℝ) := by exact_mod_cast hr
  exact integral_rpow_gammaMeasure (by linarith) (by norm_num) (by linarith)

private lemma integral_abs_pow_gaussian (p : ℕ) :
    ∫ x : ℝ, |x| ^ p ∂gaussianReal 0 1 =
      Gamma (((p : ℝ) + 1) / 2) / (√π * (1 / 2 : ℝ) ^ ((p : ℝ) / 2)) := by
  have hsq : (gaussianReal 0 1).map (fun x : ℝ => x ^ 2) = chiSquareMeasure 1 := by
    have h := pi_gaussianReal_map_sum_sq (s := (Finset.univ : Finset (Fin 1))) Finset.univ_nonempty
    simp only [Fin.sum_univ_one, Finset.card_univ, Fintype.card_fin] at h
    have he := (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq
    rw [← he, Measure.map_map (by fun_prop) (by fun_prop)]
    exact h
  have he (x : ℝ) : |x| ^ p = (x ^ 2) ^ ((p : ℝ) / 2) := by
    rw [← sq_abs, ← rpow_natCast_mul (abs_nonneg _)]
    norm_num only [Nat.cast_ofNat]
    rw [show 2 * ((p : ℝ) / 2) = p by ring, rpow_natCast]
  simp_rw [he]
  rw [← integral_map (φ := fun x : ℝ => x ^ 2) (f := fun y : ℝ => y ^ ((p : ℝ) / 2))
    (by fun_prop) (by fun_prop), hsq]
  change (∫ y : ℝ, y ^ ((p : ℝ) / 2) ∂gammaMeasure ((1 : ℕ) / 2) (1 / 2)) = _
  norm_num only [Nat.cast_one]
  have hq : -(1 / 2 : ℝ) < (p : ℝ) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) p]
  rw [integral_rpow_gammaMeasure (by norm_num) (by norm_num) hq,
    Gamma_one_half_eq, show 1 / 2 + (p : ℝ) / 2 = ((p : ℝ) + 1) / 2 by ring]

private lemma integral_norm_pow_stdGaussian {k : ℕ} (hk : 0 < k) (p : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin k), ‖x‖ ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin k)) =
      Gamma (((k : ℝ) + p) / 2) / (Gamma ((k : ℝ) / 2) * (1 / 2 : ℝ) ^ ((p : ℝ) / 2)) := by
  let E := EuclideanSpace ℝ (Fin k)
  let K : Submodule ℝ E := ⊤
  have hK : Module.finrank ℝ K = k := by simp [K, E]
  have he (x : E) : (‖x‖ ^ 2) ^ ((p : ℝ) / 2) = ‖x‖ ^ p := by
    rw [← rpow_natCast_mul (norm_nonneg _)]
    norm_num only [Nat.cast_ofNat]
    rw [show 2 * ((p : ℝ) / 2) = p by ring, rpow_natCast]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := integral_rpow_sq_projected_gaussian K (q := (p : ℝ) / 2) (by rwa [hK]) (by
    rw [hK]; linarith [Nat.cast_nonneg (α := ℝ) p])
  rw [hK, show (k : ℝ) / 2 + (p : ℝ) / 2 = ((k : ℝ) + p) / 2 by ring] at h
  simpa only [K, Submodule.starProjection_top, ContinuousLinearMap.id_apply, he] using h

-- A fixed Gaussian probe controls the operator norm through the adjoint, without
-- choosing maximizing directions measurably.
private lemma integral_abs_stdGaussian_inner_pow (k p : ℕ) (u : V k) :
    ∫ x, |⟪u, x⟫| ^ p ∂stdGaussian (V k) =
      ‖u‖ ^ p * ∫ t, |t| ^ p ∂gaussianReal 0 1 := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hu : u = 0
  · simp [hu, hp]
  let e := ‖u‖⁻¹ • u
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hpos.ne']
  have hue : u = ‖u‖ • e := by simp [e, smul_smul, hpos.ne']
  have h : HasLaw (fun x : V k => ⟪e, x⟫) (gaussianReal 0 1) (stdGaussian (V k)) :=
    ⟨by fun_prop, MathlibExt.Probability.Distributions.StdGaussianHyperplane.map_inner_stdGaussian
      he⟩
  conv_lhs => rw [hue]
  simp only [real_inner_smul_left, abs_mul, abs_norm, mul_pow, integral_const_mul]
  congr 1
  exact h.integral_comp (f := fun t : ℝ => |t| ^ p) (by fun_prop)

private lemma opNorm_pow_mul_gaussian_scalar_moment_le {k l p : ℕ} (hp : 0 < p)
    (C : V k →L[ℝ] V l) (hf : Integrable (fun x => ‖C x‖ ^ p) (stdGaussian (V k)))
    (hc : 0 < ∫ t : ℝ, |t| ^ p ∂gaussianReal 0 1) :
    ‖C‖ ^ p * (∫ t : ℝ, |t| ^ p ∂gaussianReal 0 1) ≤
      ∫ x, ‖C x‖ ^ p ∂stdGaussian (V k) := by
  let c := ∫ t : ℝ, |t| ^ p ∂gaussianReal 0 1
  let I := ∫ x, ‖C x‖ ^ p ∂stdGaussian (V k)
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  have hnorm : ‖C†‖ ≤ (I / c) ^ (1 / (p : ℝ)) := by
    apply (C†).opNorm_le_bound (rpow_nonneg (div_nonneg hI hc.le) _)
    intro v
    have hnorm' : ∀ x : V k, |⟪(C†) v, x⟫| ≤ ‖v‖ * ‖C x‖ := by
      intro x
      rw [C.adjoint_inner_left]
      exact abs_real_inner_le_norm _ _
    have hupper (x : V k) : |⟪(C†) v, x⟫| ^ p ≤ ‖v‖ ^ p * ‖C x‖ ^ p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hnorm' x) _
    have hint : Integrable (fun x => |⟪(C†) v, x⟫| ^ p) (stdGaussian (V k)) :=
      (hf.const_mul _).mono' (by fun_prop) <| ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hupper x
    have h := integral_mono hint (hf.const_mul _) hupper
    rw [integral_abs_stdGaussian_inner_pow, integral_const_mul] at h
    have hpow : ‖(C†) v‖ ^ p ≤ (I / c * ‖v‖ ^ p) := by
      apply (mul_le_mul_iff_right₀ (show 0 < c from hc)).1
      calc
        c * ‖(C†) v‖ ^ p ≤ ‖v‖ ^ p * I := by simpa only [mul_comm c] using h
        _ = c * (I / c * ‖v‖ ^ p) := by
          rw [← mul_assoc, mul_div_cancel₀ _ (show c ≠ 0 from hc.ne'), mul_comm]
    have hroot : ((I / c) ^ (1 / (p : ℝ)) * ‖v‖) ^ p = (I / c) * ‖v‖ ^ p := by
      rw [mul_pow, ← rpow_natCast, ← rpow_mul (div_nonneg hI hc.le),
        one_div_mul_cancel (by positivity : (p : ℝ) ≠ 0), rpow_one]
    rw [← hroot] at hpow
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hp.ne').mp hpow
  have ha : ‖C†‖ = ‖C‖ := LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint C
  rw [ha] at hnorm
  have h := pow_le_pow_left₀ (norm_nonneg _) hnorm p
  rw [← rpow_natCast ((I / c) ^ (1 / (p : ℝ))) p, ← rpow_mul (div_nonneg hI hc.le),
    one_div_mul_cancel (by positivity : (p : ℝ) ≠ 0), rpow_one] at h
  exact (le_div_iff₀ hc).1 h

private lemma mean_le_rpow_of_nat_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    {p : ℕ} (hp : 1 ≤ p) (hi : Integrable (fun x => f x ^ p) μ) :
    (∫ x, f x ∂μ) ≤ (∫ x, f x ^ p ∂μ) ^ (1 / (p : ℝ)) := by
  have hpm : MemLp f (p : ENNReal) μ := by
    rw [← integrable_norm_rpow_iff (p := (p : ENNReal)) hf.aestronglyMeasurable
      (by positivity) (by simp)]
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast,
      Real.norm_of_nonneg (hfn _)] using hi
  have hp' : 1 ≤ (p : ENNReal) := by exact_mod_cast hp
  have hfi := hpm.integrable hp'
  have hconv := convexOn_pow (𝕜 := ℝ) p
  have hle : (∫ x, f x ∂μ) ^ p ≤ ∫ x, f x ^ p ∂μ :=
    hconv.map_integral_le (by fun_prop) isClosed_Ici (ae_of_all _ hfn) hfi hi
  have hnonneg : 0 ≤ ∫ x, f x ∂μ := integral_nonneg (f := f) hfn
  have hinonneg : 0 ≤ ∫ x, f x ^ p ∂μ := integral_nonneg fun x => pow_nonneg (hfn x) _
  apply (pow_le_pow_iff_left₀ hnonneg (Real.rpow_nonneg hinonneg _) (by omega : p ≠ 0)).mp
  rw [one_div, Real.rpow_inv_natCast_pow hinonneg (by omega : p ≠ 0)]
  exact hle

/-! ### Gaussian comparison on finite and countable index sets -/

section GaussianComparison

private abbrev entryLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

private def score {d : ℕ} (a z : Fin d → ℝ) : ℝ := ∑ j, a j * z j

private def cov {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∑ j, a j * b j

private def spread {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∑ j, (a j - b j) ^ 2

private lemma abs_score_le {d : ℕ} (a z : Fin d → ℝ) :
    |score a z| ≤ (∑ j, |a j|) * ‖z‖ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul]
    gcongr
    exact norm_le_pi_norm z j

private lemma integrable_norm_entries {d : ℕ} : Integrable (fun z : Fin d → ℝ => ‖z‖)
    (entryLaw d) := by
  have hi (j : Fin d) : Integrable (fun z : Fin d → ℝ => |z j|) (entryLaw d) := by
    have h := ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
    exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j)
      |>.integrable_comp_of_integrable h
  refine (integrable_finsetSum Finset.univ fun j _ => hi j).mono'
    (show AEStronglyMeasurable (fun z : Fin d → ℝ => ‖z‖) _ by fun_prop) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg (z j))).2 ?_
  intro j
  exact Finset.single_le_sum (fun i _ => abs_nonneg (z i)) (Finset.mem_univ j)

variable {T : Type*} [Fintype T] [Nonempty T] {d : ℕ}

private def mix (A B : T → Fin d → ℝ) (t : ℝ) (i : T) (j : Fin d) : ℝ :=
  cos t * A i j + sin t * B i j

private def speed (A B : T → Fin d → ℝ) (t : ℝ) (i : T) (j : Fin d) : ℝ :=
  -sin t * A i j + cos t * B i j

private def weights (b : ℝ) (c : T → Fin d → ℝ) (z : Fin d → ℝ) (i : T) : ℝ :=
  softmax (fun i => b * score (c i) z) i

private lemma weights_nn (b : ℝ) (c : T → Fin d → ℝ) (z : Fin d → ℝ) (i : T) :
    0 ≤ weights b c z i := (softmax_pos _ _).le

private lemma weights_sum (b : ℝ) (c : T → Fin d → ℝ) (z : Fin d → ℝ) :
    ∑ i, weights b c z i = 1 := sum_softmax _

private lemma weights_le_one (b : ℝ) (c : T → Fin d → ℝ) (z : Fin d → ℝ) (i : T) :
    weights b c z i ≤ 1 := by
  rw [← weights_sum b c z]
  exact Finset.single_le_sum (fun j _ => weights_nn b c z j) (Finset.mem_univ i)

private lemma continuous_score (a : Fin d → ℝ) : Continuous (fun z => score a z) := by
  unfold score
  fun_prop

private lemma continuous_weights (b : ℝ) (c : T → Fin d → ℝ) (i : T) :
    Continuous (fun z => weights b c z i) := by
  have hc (j : T) := continuous_score (c j)
  unfold weights softmax
  exact (by fun_prop : Continuous (fun z => exp (b * score (c i) z))).div
    (by fun_prop) (fun z => (sum_exp_pos (fun j => b * score (c j) z)).ne')

private lemma score_update (a z : Fin d → ℝ) (j : Fin d) (x : ℝ) :
    score a (Function.update z j x) = score a z + a j * (x - z j) := by
  have hsum : ∀ i,
      a i * Function.update z j x i = a i * z i + (if i = j then a j * (x - z j) else 0) := by
    intro i
    by_cases h : i = j
    · subst i
      simp
      ring
    · simp [h, Function.update_of_ne]
  simp [score, hsum, Finset.sum_add_distrib]

private lemma weights_slice_hasDerivAt (b : ℝ) (c : T → Fin d → ℝ) (i : T)
    (z : Fin d → ℝ) (j : Fin d) (x : ℝ) :
    HasDerivAt (fun t => weights b c (Function.update z j t) i)
      (b * weights b c (Function.update z j x) i * (c i j -
        ∑ q, weights b c (Function.update z j x) q * c q j)) x := by
  let h (t : ℝ) (q : T) := exp (b * score (c q) (Function.update z j t))
  have hd (q : T) : HasDerivAt (fun t => h t q) (h x q * (b * c q j)) x := by
    unfold h
    simp_rw [score_update]
    exact (((hasDerivAt_const x (score (c q) z)).add
      (((hasDerivAt_id x).sub_const (z j)).const_mul (c q j))).const_mul b).exp.congr_deriv (by
        simp only [Pi.add_apply, id_eq]; ring)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun q _ => hd q)
  have hp : 0 < ∑ q, h x q := sum_exp_pos (fun q => b * score (c q) (Function.update z j x))
  apply ((hd i).div hs hp.ne').congr_deriv
  change _ = b * (h x i / ∑ q, h x q) * (c i j - ∑ q, h x q / (∑ s, h x s) * c q j)
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have he : ∑ q, h x q * (b * c q j) = b * ∑ q, h x q * c q j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [he]
  field_simp

private lemma integral_weight_mul_coordinate (b : ℝ) (c : T → Fin d → ℝ) (i : T)
    (j : Fin d) :
    ∫ z, weights b c z i * z j ∂entryLaw d =
      ∫ z, b * weights b c z i * (c i j - ∑ q, weights b c z q * c q j) ∂entryLaw d := by
  let dh (z : Fin d → ℝ) := b * weights b c z i * (c i j - ∑ q, weights b c z q * c q j)
  have hwt (q : T) := continuous_weights b c q
  have hdi : Integrable dh (entryLaw d) := by
    have hcont : Continuous dh := by unfold dh; fun_prop (disch := assumption)
    apply (integrable_const (|b| * (|c i j| + ∑ q, |c q j|))).mono' hcont.aestronglyMeasurable
    filter_upwards with z
    have h (q : T) : |weights b c z q| ≤ 1 :=
      (abs_of_nonneg (weights_nn b c z q)).trans_le (weights_le_one b c z q)
    change |dh z| ≤ _
    unfold dh
    grw [abs_mul, abs_mul, abs_sub, h i, mul_one, Finset.abs_sum_le_sum_abs]
    simp_rw [abs_mul]
    gcongr with q _
    simpa using (mul_le_mul_of_nonneg_right (h q) (abs_nonneg (c q j)))
  have hhi : Integrable (fun z => (z j - (0 : ℝ)) * weights b c z i) (entryLaw d) := by
    apply integrable_norm_entries.mono' (by fun_prop (disch := assumption))
    filter_upwards with z
    simp only [sub_zero, Real.norm_eq_abs, abs_mul]
    simpa only [mul_one, Real.norm_eq_abs] using (mul_le_mul (norm_le_pi_norm z j)
      ((abs_of_nonneg (weights_nn b c z i)).trans_le (weights_le_one b c z i))
      (abs_nonneg _) (norm_nonneg _))
  have h := ProbabilityTheory.integral_sub_mul_pi_gaussianReal
    (fun _ : Fin d => (0 : ℝ)) j (h := fun z => weights b c z i) (dh := dh)
    (ae_of_all _ fun z x => weights_slice_hasDerivAt b c i z j x) hdi hhi
  simpa only [sub_zero, dh, mul_comm (weights b c _ i)] using h

-- For a common vector of independent Gaussian coordinates the expected derivative is a
-- positive weighted average of pairwise covariance-increment derivatives.
private lemma integral_weight_score (b : ℝ) (c a : T → Fin d → ℝ) :
    ∫ z, (∑ i, weights b c z i * score (a i) z) ∂entryLaw d =
      ∫ z, (b * ∑ i, ∑ q, weights b c z i * weights b c z q *
        cov (a i) (fun j => c i j - c q j)) ∂entryLaw d := by
  have hw (i : T) := continuous_weights b c i
  have hint (i : T) (j : Fin d) : Integrable (fun z => weights b c z i * z j) (entryLaw d) := by
    apply integrable_norm_entries.mono' (by fun_prop (disch := assumption))
    filter_upwards with z
    rw [norm_mul]
    have h : ‖weights b c z i‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (weights_nn b c z i)]
      exact weights_le_one b c z i
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (one_mul _)
      |>.trans (norm_le_pi_norm z j)
  have hc (i : T) (j : Fin d) : Integrable (fun z => b * weights b c z i *
      (c i j - ∑ q, weights b c z q * c q j)) (entryLaw d) := by
    have hcont : Continuous (fun z => b * weights b c z i *
        (c i j - ∑ q, weights b c z q * c q j)) := by fun_prop (disch := assumption)
    apply (integrable_const (|b| * (|c i j| + ∑ q, |c q j|))).mono' hcont.aestronglyMeasurable
    filter_upwards with z
    have h (q : T) : |weights b c z q| ≤ 1 :=
      (abs_of_nonneg (weights_nn b c z q)).trans_le (weights_le_one b c z q)
    simp only [Real.norm_eq_abs]
    grw [abs_mul, abs_mul, abs_sub, h i, mul_one, Finset.abs_sum_le_sum_abs]
    simp_rw [abs_mul]
    gcongr with q _
    simpa using (mul_le_mul_of_nonneg_right (h q) (abs_nonneg (c q j)))
  have hf (z : Fin d → ℝ) : (∑ i, weights b c z i * score (a i) z) =
      ∑ i, ∑ j, a i j * (weights b c z i * z j) := by
    simp only [score, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hg (z : Fin d → ℝ) : (b * ∑ i, ∑ q, weights b c z i * weights b c z q *
        cov (a i) (fun j => c i j - c q j)) =
      ∑ i, ∑ j, a i j * (b * weights b c z i * (c i j - ∑ q, weights b c z q * c q j)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [cov, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have he : c i j - ∑ q, weights b c z q * c q j =
        ∑ q, weights b c z q * (c i j - c q j) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weights_sum, one_mul]
    rw [he]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  simp_rw [hf, hg]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hint i j).const_mul _)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hc i j).const_mul _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (hint i j).const_mul _),
    integral_finsetSum _ (fun j _ => (hc i j).const_mul _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_const_mul, integral_weight_mul_coordinate]

private lemma integral_weight_score_symm (b : ℝ) (c a : T → Fin d → ℝ) :
    ∫ z, (∑ i, weights b c z i * score (a i) z) ∂entryLaw d =
      ∫ z, (b / 2 * ∑ i, ∑ q, weights b c z i * weights b c z q *
        cov (fun j => a i j - a q j) (fun j => c i j - c q j)) ∂entryLaw d := by
  rw [integral_weight_score]
  apply integral_congr_ae
  filter_upwards with z
  let w := weights b c z
  let term (i q : T) := w i * w q * cov (a i) (fun j => c i j - c q j)
  have hterm (i q : T) : term i q + term q i =
      w i * w q * cov (fun j => a i j - a q j) (fun j => c i j - c q j) := by
    unfold term cov
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  change b * (∑ i, ∑ q, term i q) = b / 2 * ∑ i, ∑ q, w i * w q *
    cov (fun j => a i j - a q j) (fun j => c i j - c q j)
  simp_rw [← hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i q => term q i)]
  ring

omit [Fintype T] [Nonempty T] in
private lemma cov_speed_mix (A B : T → Fin d → ℝ)
    (horth : ∀ i j, cov (A i) (B j) = 0) (t : ℝ) (i q : T) :
    cov (fun j => speed A B t i j - speed A B t q j)
        (fun j => mix A B t i j - mix A B t q j) =
      sin t * cos t * (spread (B i) (B q) - spread (A i) (A q)) := by
  have hcross : (∑ j, (A i j - A q j) * (B i j - B q j)) = 0 := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    change cov (A i) (B i) - cov (A q) (B i) - (cov (A i) (B q) - cov (A q) (B q)) = 0
    simp [horth]
  have he (j : Fin d) : (speed A B t i j - speed A B t q j) *
        (mix A B t i j - mix A B t q j) =
      sin t * cos t * ((B i j - B q j) ^ 2 - (A i j - A q j) ^ 2) +
        (cos t ^ 2 - sin t ^ 2) * ((A i j - A q j) * (B i j - B q j)) := by
    unfold speed mix
    ring
  simp only [cov, he, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero,
    Finset.sum_sub_distrib, spread]

private def potential (b : ℝ) (c : T → Fin d → ℝ) (z : Fin d → ℝ) : ℝ :=
  logSumExp (fun i => b * score (c i) z)

omit [Fintype T] [Nonempty T] in
private lemma mixBound (A B : T → Fin d → ℝ) (t : ℝ) (i : T) (j : Fin d) :
    |mix A B t i j| ≤ |A i j| + |B i j| ∧ |speed A B t i j| ≤ |A i j| + |B i j| := by
  constructor
  · unfold mix
    grw [abs_add_le, abs_mul, abs_mul, abs_cos_le_one, abs_sin_le_one]
    simp
  · unfold speed
    grw [abs_add_le, abs_mul, abs_mul, abs_neg, abs_cos_le_one, abs_sin_le_one]
    simp

private lemma potential_bounds (b : ℝ) (c : T → Fin d → ℝ) (z : Fin d → ℝ) :
    (⨆ i, b * score (c i) z) ≤ potential b c z ∧
      potential b c z ≤ (⨆ i, b * score (c i) z) + log (Fintype.card T) := by
  let v : T → ℝ := fun i => b * score (c i) z
  let m := ⨆ i, v i
  have hle (i : T) : v i ≤ m := le_ciSup (Set.finite_range v).bddAbove i
  have hs : 0 < ∑ i, exp (v i) := sum_exp_pos v
  change m ≤ log (∑ i, exp (v i)) ∧ log (∑ i, exp (v i)) ≤ m + log (Fintype.card T)
  constructor
  · apply ciSup_le
    intro i
    rw [← log_exp (v i), log_le_log_iff (exp_pos _) hs]
    exact Finset.single_le_sum (fun j _ => (exp_pos (v j)).le) (Finset.mem_univ i)
  · rw [← log_exp m, ← log_mul (exp_pos _).ne' (by positivity),
      log_le_log_iff hs (by positivity)]
    calc
      _ ≤ ∑ _ : T, exp m := Finset.sum_le_sum fun i _ => exp_le_exp.mpr (hle i)
      _ = _ := by simp [mul_comm]

omit [Fintype T] [Nonempty T] in
private lemma abs_score_mix_le (A B : T → Fin d → ℝ) (t : ℝ) (i : T) (z : Fin d → ℝ) :
    |score (mix A B t i) z| ≤ (∑ j, (|A i j| + |B i j|)) * ‖z‖ ∧
      |score (speed A B t i) z| ≤ (∑ j, (|A i j| + |B i j|)) * ‖z‖ := by
  exact ⟨(abs_score_le _ _).trans (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun j _ => (mixBound A B t i j).1) (norm_nonneg _)),
    (abs_score_le _ _).trans (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun j _ => (mixBound A B t i j).2) (norm_nonneg _))⟩

private lemma potential_hasDerivAt (b : ℝ) (A B : T → Fin d → ℝ) (t : ℝ) (z : Fin d → ℝ) :
    HasDerivAt (fun s => potential b (mix A B s) z)
      (b * (∑ i, weights b (mix A B t) z i * score (speed A B t i) z)) t := by
  let v (s : ℝ) (i : T) := b * score (mix A B s i) z
  let v' (i : T) := b * score (speed A B t i) z
  have hd (i : T) : HasDerivAt (fun s => v s i) (v' i) t := by
    unfold v v' score
    refine (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => ?_)).const_mul b
    exact ((((hasDerivAt_cos t).mul_const (A i j)).add
      ((hasDerivAt_sin t).mul_const (B i j))).mul_const (z j))
  have he (i : T) : HasDerivAt (fun s => exp (v s i)) (exp (v t i) * v' i) t := (hd i).exp
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => he i
  have hp : 0 < ∑ i, exp (v t i) := sum_exp_pos _
  apply (hs.log hp.ne').congr_deriv
  simp only [weights, softmax, Finset.mul_sum, v, v']
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def budget (A B : T → Fin d → ℝ) : ℝ := ∑ i, ∑ j, (|A i j| + |B i j|)

omit [Nonempty T] in
private lemma budget_le {A B : T → Fin d → ℝ} (i : T) :
    (∑ j, (|A i j| + |B i j|)) ≤ budget A B := by
  unfold budget
  exact Finset.single_le_sum (f := fun i => ∑ j, (|A i j| + |B i j|))
    (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)

private lemma integrable_potential (b : ℝ) (A B : T → Fin d → ℝ) (t : ℝ) :
    Integrable (potential b (mix A B t)) (entryLaw d) := by
  have hsc (i : T) := continuous_score (mix A B t i)
  have hc : Continuous (potential b (mix A B t)) := by
    unfold potential logSumExp
    exact (by fun_prop : Continuous (fun z : Fin d → ℝ =>
      ∑ i, exp (b * score (mix A B t i) z))).log (fun z => (sum_exp_pos _).ne')
  refine (integrable_norm_entries.const_mul (|b| * budget A B)).add
    (integrable_const (log (Fintype.card T))) |>.mono' hc.aestronglyMeasurable ?_
  filter_upwards with z
  have hcard : 0 ≤ log (Fintype.card T) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have h (i : T) : |b * score (mix A B t i) z| ≤ |b| * budget A B * ‖z‖ := by
    rw [abs_mul, mul_assoc]
    gcongr
    exact (abs_score_mix_le A B t i z).1.trans
      (mul_le_mul_of_nonneg_right (budget_le i) (norm_nonneg _))
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : T => b * score (mix A B t i) z)
  have hb := potential_bounds b (mix A B t) z
  rw [← hi] at hb
  simp only [Real.norm_eq_abs, Pi.add_apply]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h i)).1, hb.1],
    by linarith [(abs_le.mp (h i)).2, hb.2]⟩

private lemma hasDerivAt_expected_potential (b : ℝ) (A B : T → Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, potential b (mix A B s) z ∂entryLaw d)
      (b * ∫ z, (∑ i, weights b (mix A B t) z i * score (speed A B t i) z) ∂entryLaw d) t := by
  let H (s : ℝ) (z : Fin d → ℝ) := b * ∑ i, weights b (mix A B s) z i * score (speed A B s i) z
  have hc (s : ℝ) : Continuous (H s) := by
    have hw (i : T) := continuous_weights b (mix A B s) i
    have hsc (i : T) := continuous_score (speed A B s i)
    unfold H
    fun_prop (disch := assumption)
  have hb : ∀ z s, ‖H s z‖ ≤ (|b| * budget A B) * ‖z‖ := by
    intro z s
    simp only [H, Real.norm_eq_abs, abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp_rw [abs_mul, abs_of_nonneg (weights_nn b (mix A B s) z _)]
    calc
      _ ≤ ∑ i, weights b (mix A B s) z i * (budget A B * ‖z‖) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          ((abs_score_mix_le A B s i z).2.trans
            (mul_le_mul_of_nonneg_right (budget_le i) (norm_nonneg _))) (weights_nn _ _ _ _)
      _ = _ := by rw [← Finset.sum_mul, weights_sum, one_mul]
  rw [← integral_const_mul]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := entryLaw d)
      (F := fun s z => potential b (mix A B s) z) (s := univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun s => (integrable_potential b A B s).aestronglyMeasurable)
      (integrable_potential b A B t) (F' := H) (hc t).aestronglyMeasurable
      (ae_of_all _ fun z s _ => hb z s) (integrable_norm_entries.const_mul _)
      (ae_of_all _ fun z s _ => potential_hasDerivAt b A B s z)).2

private lemma integral_potential_mono {b : ℝ} (hb : 0 ≤ b) (A B : T → Fin d → ℝ)
    (horth : ∀ i j, cov (A i) (B j) = 0)
    (hspread : ∀ i j, spread (A i) (A j) ≤ spread (B i) (B j)) :
    (∫ z, potential b A z ∂entryLaw d) ≤ ∫ z, potential b B z ∂entryLaw d := by
  let F (t : ℝ) := ∫ z, potential b (mix A B t) z ∂entryLaw d
  have hdiff (t : ℝ) := hasDerivAt_expected_potential b A B t
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun t => (hdiff t).continuousAt
  have hmono : MonotoneOn F (Icc 0 (π / 2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont.continuousOn
      (fun t _ => (hdiff t).hasDerivWithinAt)
    intro t ht
    apply mul_nonneg hb
    rw [integral_weight_score_symm]
    apply integral_nonneg
    intro z
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => ?_)
    rw [cov_speed_mix A B horth]
    have ht' : t ∈ Icc 0 (π / 2) := interior_subset ht
    have hs := sin_nonneg_of_nonneg_of_le_pi ht'.1 (by linarith [ht'.2, pi_pos])
    have hc := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π / 2)) (π / 2) from
      ⟨by linarith [ht'.1, pi_pos], ht'.2⟩)
    exact mul_nonneg (mul_nonneg (weights_nn b (mix A B t) z i)
      (weights_nn b (mix A B t) z j))
      (mul_nonneg (mul_nonneg hs hc) (sub_nonneg.mpr (hspread i j)))
  have hp : 0 ≤ π / 2 := by positivity
  have h := hmono (show (0 : ℝ) ∈ Icc 0 (π / 2) from ⟨le_rfl, hp⟩)
    (show π / 2 ∈ Icc 0 (π / 2) from ⟨hp, le_rfl⟩) hp
  have h0 : mix A B 0 = A := by funext i j; simp [mix]
  have h1 : mix A B (π / 2) = B := by funext i j; simp [mix, cos_pi_div_two, sin_pi_div_two]
  change (∫ z, potential b (mix A B 0) z ∂entryLaw d) ≤
    ∫ z, potential b (mix A B (π / 2)) z ∂entryLaw d at h
  rwa [h0, h1] at h

section Maximum

omit [Fintype T]
variable [Finite T]

private def maximum (c : T → Fin d → ℝ) (z : Fin d → ℝ) : ℝ := ⨆ i, score (c i) z

private lemma integrable_maximum (c : T → Fin d → ℝ) : Integrable (maximum c) (entryLaw d) := by
  let _ := Fintype.ofFinite T
  have hm : Measurable (maximum c) := Measurable.iSup fun i => (continuous_score (c i)).measurable
  refine (integrable_norm_entries.const_mul (budget c 0)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : T => score (c i) z)
  change |⨆ i, score (c i) z| ≤ _
  rw [← hi]
  exact (abs_score_le _ _).trans (mul_le_mul_of_nonneg_right
    (by simpa using (budget_le (A := c) (B := 0) i)) (norm_nonneg _))

private lemma iSup_mul_positive {b : ℝ} (hb : 0 < b) (f : T → ℝ) :
    (⨆ i, b * f i) = b * ⨆ i, f i := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := f)
  have hbounded := (Set.finite_range (fun i => b * f i)).bddAbove
  refine le_antisymm (ciSup_le fun j => mul_le_mul_of_nonneg_left
      (le_ciSup (Set.finite_range f).bddAbove j) hb.le) ?_
  rw [← hi]
  exact le_ciSup hbounded i

-- Finite Sudakov–Fernique comparison for independent linear Gaussian processes,
-- expressed using orthogonal coefficient families in a common Gaussian space.
private lemma integral_maximum_le (A B : T → Fin d → ℝ)
    (horth : ∀ i j, cov (A i) (B j) = 0)
    (hspread : ∀ i j, spread (A i) (A j) ≤ spread (B i) (B j)) :
    (∫ z, maximum A z ∂entryLaw d) ≤ ∫ z, maximum B z ∂entryLaw d := by
  let _ := Fintype.ofFinite T
  by_contra! hbad
  let a := ∫ z, maximum A z ∂entryLaw d
  let b := ∫ z, maximum B z ∂entryLaw d
  let C := log (Fintype.card T : ℝ)
  have hgap : 0 < a - b := sub_pos.mpr hbad
  have hC : 0 ≤ C := log_nonneg (by exact_mod_cast Fintype.card_pos)
  let β := (C + 1) / (a - b)
  have hβ : 0 < β := div_pos (by linarith) hgap
  have hBounds (F : T → Fin d → ℝ) (z : Fin d → ℝ) :
      β * maximum F z ≤ potential β F z ∧ potential β F z ≤ β * maximum F z + C := by
    simpa only [iSup_mul_positive hβ, maximum, C] using potential_bounds β F z
  have hP (F : T → Fin d → ℝ) : Integrable (potential β F) (entryLaw d) := by
    have he : mix F (0 : T → Fin d → ℝ) 0 = F := by funext i j; simp [mix]
    rw [← he]
    exact integrable_potential β F 0 0
  have ha := integral_mono ((integrable_maximum A).const_mul β) (hP A) fun z => (hBounds A z).1
  have hb := integral_mono (hP B) (((integrable_maximum B).const_mul β).add (integrable_const C))
    fun z => (hBounds B z).2
  have hInt : (∫ z, (β * maximum B z + C) ∂entryLaw d) = β * b + C := by
    rw [integral_add ((integrable_maximum B).const_mul β) (integrable_const C), integral_const_mul]
    simp [b, entryLaw]
  rw [integral_const_mul] at ha
  simp only [Pi.add_apply] at hb
  rw [hInt] at hb
  have hle : β * a ≤ β * b + C :=
    (ha.trans (integral_potential_mono hβ.le A B horth hspread)).trans hb
  have heq : β * (a - b) = C + 1 := div_mul_cancel₀ _ hgap.ne'
  nlinarith only [hle, heq]

omit [Finite T] [Nonempty T] in
private lemma gaussian_tensor_increment {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (a a' : E) (b b' : F) :
    ‖a‖ ^ 2 * ‖b‖ ^ 2 + ‖a'‖ ^ 2 * ‖b'‖ ^ 2 - 2 * ⟪a, a'⟫ * ⟪b, b'⟫ ≤
      ‖‖b‖ • a - ‖b'‖ • a'‖ ^ 2 + ‖‖a‖ • b - ‖a'‖ • b'‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_smul, norm_smul]
  simp only [norm_norm, real_inner_smul_left, real_inner_smul_right]
  have h : 0 ≤ (‖a‖ * ‖a'‖ - ⟪a, a'⟫) * (‖b‖ * ‖b'‖ - ⟪b, b'⟫) :=
    mul_nonneg (sub_nonneg.mpr (real_inner_le_norm _ _)) (sub_nonneg.mpr (real_inner_le_norm _ _))
  nlinarith only [h, sq_nonneg (‖a‖ * ‖b‖ - ‖a'‖ * ‖b'‖)]

private lemma integral_ciSup_le_of_finite_comparisons {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : ℕ → X → ℝ) (g D : X → ℝ) (hD : Integrable D μ)
    (hfm : ∀ n, Measurable (F n)) (hmon : ∀ x, Monotone (fun n => F n x))
    (hbound : ∀ n x, ‖F n x‖ ≤ D x) (hlim : ∀ x, (⨆ n, F n x) = g x)
    {C : ℝ} (hle : ∀ n, (∫ x, F n x ∂μ) ≤ C) : (∫ x, g x ∂μ) ≤ C := by
  apply le_of_tendsto' (f := fun n => ∫ x, F n x ∂μ) (x := Filter.atTop) _ hle
  apply tendsto_integral_of_dominated_convergence D (fun n => (hfm n).aestronglyMeasurable)
    hD (fun n => ae_of_all _ (hbound n))
  refine ae_of_all _ fun x => ?_
  rw [← hlim x]
  refine tendsto_atTop_ciSup (hmon x) ⟨D x, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (le_abs_self _).trans (hbound n x)

omit [Finite T] [Nonempty T] in
private lemma integral_countable_maximum_le {X Y : ℕ → Fin d → ℝ}
    (horth : ∀ i j, cov (X i) (Y j) = 0)
    (hspread : ∀ i j, spread (X i) (X j) ≤ spread (Y i) (Y j))
    (D : (Fin d → ℝ) → ℝ) (hD : Integrable D (entryLaw d))
    (hbound : ∀ i z, |score (X i) z| ≤ D z)
    (M : (Fin d → ℝ) → ℝ) (hM : Integrable M (entryLaw d))
    (hY : ∀ i z, score (Y i) z ≤ M z) :
    (∫ z, ⨆ i, score (X i) z ∂entryLaw d) ≤ ∫ z, M z ∂entryLaw d := by
  let F (n : ℕ) (z : Fin d → ℝ) := ⨆ i : Fin (n + 1), score (X i) z
  have hB (n : ℕ) (z : Fin d → ℝ) : BddAbove (range fun i : Fin (n + 1) => score (X i) z) :=
    (Set.finite_range _).bddAbove
  have hF (n : ℕ) (z : Fin d → ℝ) : ‖F n z‖ ≤ D z := by
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin (n + 1) => score (X i) z)
    change ‖⨆ i : Fin (n + 1), score (X i) z‖ ≤ _
    rw [← hi]
    exact hbound i z
  refine integral_ciSup_le_of_finite_comparisons (entryLaw d) F _ D hD
    (fun n => Measurable.iSup fun i : Fin (n + 1) => (continuous_score (X i)).measurable)
    (fun z n m h => ciSup_le fun i : Fin (n + 1) => le_ciSup (hB m z) (i.castLE (by omega)))
    hF ?_ ?_
  · intro z
    have hb : BddAbove (range fun i : ℕ => score (X i) z) :=
      ⟨D z, by rintro _ ⟨i, rfl⟩; exact (le_abs_self _).trans (hbound i z)⟩
    have hf : BddAbove (range fun n => F n z) :=
      ⟨D z, by rintro _ ⟨n, rfl⟩; exact (le_abs_self _).trans (hF n z)⟩
    refine le_antisymm (ciSup_le fun n => ciSup_le fun i : Fin (n + 1) => le_ciSup hb i) ?_
    exact ciSup_le fun i => (le_ciSup (hB i z) ⟨i, Nat.lt_succ_self i⟩).trans (le_ciSup hf i)
  · intro n
    have h := integral_maximum_le (T := Fin (n + 1)) (fun i => X i) (fun i => Y i)
      (fun i j => horth i j) (fun i j => hspread i j)
    refine h.trans (integral_mono (integrable_maximum (fun i : Fin (n + 1) => Y i)) hM fun z => ?_)
    exact ciSup_le fun i : Fin (n + 1) => hY i z

private abbrev stdEntries (J : Type*) [Fintype J] : Measure (J → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

private lemma integral_countable_linear_le {J : Type*} [Fintype J] {X Y : ℕ → J → ℝ}
    (horth : ∀ i j, (∑ k, X i k * Y j k) = 0)
    (hspread : ∀ i j, (∑ k, (X i k - X j k) ^ 2) ≤ ∑ k, (Y i k - Y j k) ^ 2)
    (D : (J → ℝ) → ℝ) (hD : Integrable D (stdEntries J))
    (hbound : ∀ i z, |∑ k, X i k * z k| ≤ D z)
    (M : (J → ℝ) → ℝ) (hM : Integrable M (stdEntries J))
    (hY : ∀ i z, (∑ k, Y i k * z k) ≤ M z) :
    (∫ z, ⨆ i, ∑ k, X i k * z k ∂stdEntries J) ≤ ∫ z, M z ∂stdEntries J := by
  let e := Fintype.equivFin J
  let E : (Fin (Fintype.card J) → ℝ) ≃ᵐ (J → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm
  have hE : MeasurePreserving E (stdEntries (Fin (Fintype.card J))) (stdEntries J) :=
    measurePreserving_piCongrLeft (fun _ : J => gaussianReal 0 1) e.symm
  rw [← hE.integral_comp' (fun z => ⨆ i, ∑ k, X i k * z k), ← hE.integral_comp' M]
  let X' (i : ℕ) (k : Fin (Fintype.card J)) := X i (e.symm k)
  let Y' (i : ℕ) (k : Fin (Fintype.card J)) := Y i (e.symm k)
  have hE' (z : Fin (Fintype.card J) → ℝ) (k : J) : E z k = z (e k) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => ℝ) z (e k)
    simpa only [Equiv.symm_apply_apply] using h
  have hX (i : ℕ) (z : Fin (Fintype.card J) → ℝ) : (∑ k, X i k * E z k) = score (X' i) z := by
    change _ = ∑ k, X i (e.symm k) * z k
    simpa only [hE', Equiv.apply_symm_apply] using (e.symm.sum_comp (fun k => X i k * E z k)).symm
  have hY' (i : ℕ) (z : Fin (Fintype.card J) → ℝ) : (∑ k, Y i k * E z k) = score (Y' i) z := by
    change _ = ∑ k, Y i (e.symm k) * z k
    simpa only [hE', Equiv.apply_symm_apply] using (e.symm.sum_comp (fun k => Y i k * E z k)).symm
  simp only [hX]
  apply integral_countable_maximum_le (X := X') (Y := Y')
  · intro i j
    change (∑ k, X i (e.symm k) * Y j (e.symm k)) = 0
    simpa only [e.symm.sum_comp (fun k => X i k * Y j k)] using horth i j
  · intro i j
    change (∑ k, (X i (e.symm k) - X j (e.symm k)) ^ 2) ≤
      ∑ k, (Y i (e.symm k) - Y j (e.symm k)) ^ 2
    simpa only [e.symm.sum_comp (fun k => (X i k - X j k) ^ 2),
      e.symm.sum_comp (fun k => (Y i k - Y j k) ^ 2)] using hspread i j
  · exact hE.integrable_comp_of_integrable hD
  · intro i z
    rw [← hX]
    exact hbound i (E z)
  · exact hE.integrable_comp_of_integrable hM
  · intro i z
    rw [← hY']
    exact hY i (E z)

end Maximum

end GaussianComparison

/-! ### The two Gaussian inverse bounds -/

private lemma integral_rowInverse_frobenius_sq {k l : ℕ} (hk : k + 2 < l) :
    ∫ r, (∑ i : Fin (k + 1), ‖Matrix.toEuclideanLin (rowInverse r) (EuclideanSpace.single i 1)‖ ^ 2)
      ∂rowsLaw (k + 1) l = (k + 1 : ℝ) / ((l : ℝ) - k - 2) := by
  have h (i : Fin (k + 1)) := integral_norm_sq_column_rowInverse hk i
  have hl : (k : ℝ) + 2 < l := by exact_mod_cast hk
  rw [integral_finsetSum _ (fun i _ => Integrable.of_integral_ne_zero
    ((h i).trans_ne (inv_ne_zero (by linarith)))), Finset.sum_congr rfl (fun i _ => h i)]
  simp [div_eq_mul_inv]

private lemma integral_rowInverse_operator_le {k p : ℕ} (hp : 2 ≤ p) :
    (∫ r, ‖(Matrix.toEuclideanLin (rowInverse r)).toContinuousLinearMap‖
        ∂rowsLaw (k + 1) (k + 1 + p)) ≤ exp 1 * √((k + 1 : ℝ) + p) / p := by
  let l := k + 1 + p
  let μ := rowsLaw (k + 1) l
  let ν := stdGaussian (V (k + 1))
  let C (r : Fin (k + 1) → V l) := (Matrix.toEuclideanLin (rowInverse r)).toContinuousLinearMap
  let f (z : (Fin (k + 1) → V l) × V (k + 1)) := ‖C z.1 z.2‖ ^ p
  let i : Fin (k + 1) := 0
  let d := ((p : ℝ) + 1) / 2
  let a := sqrt π / (Gamma d * (1 / 2 : ℝ) ^ (-(p : ℝ) / 2))
  let b := (∫ t : ℝ, |t| ^ p ∂gaussianReal 0 1)
  have hCm : Measurable C := measurable_toEuclideanOp_rowInverse
  have hfm : Measurable f := by
    have hm : Measurable (fun z : (Fin (k + 1) → V l) × V (k + 1) => C z.1) :=
      hCm.comp measurable_fst
    have he : Continuous (fun z : (V (k + 1) →L[ℝ] V l) × V (k + 1) => z.1 z.2) := by
      fun_prop
    exact ((he.measurable.comp (hm.prodMk measurable_snd)).norm).pow_const p
  have hpp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hl : (l : ℝ) - k = p + 1 := by push_cast [l]; ring
  have hpositive : 0 < a := by dsimp [a, d]; positivity
  have hb₀ : b = Gamma d / (√π * (1 / 2 : ℝ) ^ ((p : ℝ) / 2)) := integral_abs_pow_gaussian p
  have hb : 0 < b := by rw [hb₀]; dsimp [d]; positivity
  have hmoment (x : V (k + 1)) : (∫ r, f (r, x) ∂μ) = a * ‖x‖ ^ p := by
    dsimp only [f, C, μ]
    have h := integral_norm_pow_rowInverse_apply (k := k) (l := l) (p := p)
      (by dsimp [l]; omega) (by rw [hl]; linarith) i x
    rw [hl, show ((p : ℝ) + 1) / 2 - (p : ℝ) / 2 = 1 / 2 by ring, Gamma_one_half_eq] at h
    exact h
  have hnu : Integrable (fun x : V (k + 1) => ‖x‖ ^ p) ν :=
    (IsGaussian.memLp_id ν (p : ENNReal) (by simp)).integrable_norm_pow'
  have hf : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff' hfm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with x
      by_cases hx : x = 0
      · simp [f, hx, (show p ≠ 0 by omega)]
      · have hx' : 0 < ‖x‖ ^ p := pow_pos (norm_pos_iff.mpr hx) _
        exact Integrable.of_integral_ne_zero ((hmoment x).trans_ne (mul_pos hpositive hx').ne')
    · apply (hnu.const_mul a).congr
      filter_upwards with x
      have he (r : Fin (k + 1) → V l) : 0 ≤ f (r, x) := pow_nonneg (norm_nonneg _) _
      simpa only [Real.norm_of_nonneg (he _)] using (hmoment x).symm
  have hpt : ∀ᵐ r ∂μ, ‖C r‖ ^ p * b ≤ ∫ x, f (r, x) ∂ν := by
    filter_upwards [hf.prod_right_ae] with r hr
    exact opNorm_pow_mul_gaussian_scalar_moment_le (by omega) (C r) hr hb
  have hInt : Integrable (fun r => ‖C r‖ ^ p) μ := by
    apply (hf.integral_prod_left.div_const b).mono' (hCm.norm.pow_const p).aestronglyMeasurable
    filter_upwards [hpt] with r hr
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact (le_div_iff₀ hb).2 hr
  have hpow : (∫ r, ‖C r‖ ^ p ∂μ) * b ≤ a * ∫ x, ‖x‖ ^ p ∂ν := by
    have h := integral_mono_ae (hInt.mul_const b) hf.integral_prod_left hpt
    simp only [integral_mul_const] at h
    rw [← integral_prod f hf, integral_prod_symm f hf] at h
    have he : (∫ x, (∫ r, f (r, x) ∂μ) ∂ν) = a * ∫ x, ‖x‖ ^ p ∂ν := by
      rw [integral_congr_ae (ae_of_all _ hmoment), integral_const_mul]
    exact h.trans_eq he
  let K := exp 1 * √((k + 1 : ℝ) + p) / p
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hg : (a * ∫ x, ‖x‖ ^ p ∂ν) / b ≤ K ^ p := by
    have hn := integral_norm_pow_stdGaussian (k := k + 1) (by omega) p
    change (a * ∫ x, ‖x‖ ^ p ∂stdGaussian (V (k + 1))) / b ≤ _
    rw [hn, hb₀]
    push_cast
    have hGd := Gamma_pos_of_pos (show 0 < d by dsimp [d]; positivity)
    have hGk := Gamma_pos_of_pos (show 0 < ((k + 1 : ℝ) / 2) by positivity)
    have hs := sqrt_pos.mpr pi_pos
    have htwo : 0 < (1 / 2 : ℝ) ^ ((p : ℝ) / 2) := by positivity
    have hi : (1 / 2 : ℝ) ^ (-(p : ℝ) / 2) = (2 : ℝ) ^ ((p : ℝ) / 2) := by
      rw [neg_div, rpow_neg (by norm_num : 0 ≤ (1 / 2 : ℝ)),
        ← inv_rpow (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      norm_num
    have hidentity : (a * (Gamma (((k + 1 : ℝ) + p) / 2) /
        (Gamma ((k + 1 : ℝ) / 2) * (1 / 2 : ℝ) ^ ((p : ℝ) / 2)))) /
        (Gamma d / (√π * (1 / 2 : ℝ) ^ ((p : ℝ) / 2))) =
      (Gamma (((k + 1 : ℝ) + p) / 2) / Gamma ((k + 1 : ℝ) / 2)) *
        (π / ((2 : ℝ) ^ ((p : ℝ) / 2) * Gamma d ^ 2)) := by
      dsimp only [a]
      rw [hi]
      have hh : (√π) ^ 2 = π := sq_sqrt pi_pos.le
      have htwo' : (2 : ℝ) ^ ((p : ℝ) / 2) ≠ 0 := by positivity
      field_simp [hGd.ne', hGk.ne', hs.ne', htwo.ne', htwo']
      linear_combination hh
    rw [hidentity]
    simpa only [Nat.cast_add, Nat.cast_one] using
      gaussian_probe_constant (k + 1) p (by omega) (by omega)
  have hpow' : (∫ r, ‖C r‖ ^ p ∂μ) ≤ K ^ p := ((le_div_iff₀ hb).2 hpow).trans hg
  calc
    _ ≤ (∫ r, ‖C r‖ ^ p ∂μ) ^ (1 / (p : ℝ)) :=
      mean_le_rpow_of_nat_moment μ hCm.norm (fun _ => norm_nonneg _) (by omega) hInt
    _ ≤ (K ^ p) ^ (1 / (p : ℝ)) :=
      rpow_le_rpow (integral_nonneg fun _ => by positivity) hpow' (by positivity)
    _ = _ := by rw [one_div, pow_rpow_inv_natCast hK (by omega : p ≠ 0)]

/-! ### The scaled Gaussian operator estimate -/

private abbrev Vι (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

private lemma score_entries_eq_inner {ι : Type*} [Fintype ι] (x y : Vι ι) :
    (∑ i, x i * y i) = ⟪x, y⟫ := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma sum_sq_gaussian_tensor {a b : ℕ} (u u' : V a) (v v' : V b) :
    (∑ i : Fin a × Fin b, (u i.1 * v i.2 - u' i.1 * v' i.2) ^ 2) =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 + ‖u'‖ ^ 2 * ‖v'‖ ^ 2 - 2 * ⟪u, u'⟫ * ⟪v, v'⟫ := by
  have he (i : Fin a × Fin b) : (u i.1 * v i.2 - u' i.1 * v' i.2) ^ 2 =
      (u i.1 ^ 2 * v i.2 ^ 2 + u' i.1 ^ 2 * v' i.2 ^ 2) -
        2 * ((u i.1 * u' i.1) * (v i.2 * v' i.2)) := by ring
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum (a := (2 : ℝ)),
    Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
    ← EuclideanSpace.real_norm_sq_eq, score_entries_eq_inner]
  ring

private def bilinearGaussian {a b : ℕ} (z : Fin a × Fin b → ℝ) : V b →L[ℝ] V a :=
  (Matrix.toEuclideanLin (Matrix.of fun i j => z (i, j))).toContinuousLinearMap

private lemma bilinearGaussian_inner {a b : ℕ} (r : Fin a × Fin b → ℝ) (u : V a) (v : V b) :
    ⟪u, bilinearGaussian r v⟫ = ∑ i : Fin a × Fin b, (u i.1 * v i.2) * r i := by
  simp only [bilinearGaussian, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma measurable_bilinearGaussian {a b : ℕ} :
    Measurable (bilinearGaussian (a := a) (b := b)) := by
  let T : (Fin a × Fin b → ℝ) →ₗ[ℝ] (V b →L[ℝ] V a) :=
    { toFun := bilinearGaussian
      map_add' := by
        intro x y
        have h : (Matrix.of fun i j => (x + y) (i, j)) =
            (Matrix.of fun i j => x (i, j)) + Matrix.of (fun i j => y (i, j)) := rfl
        apply ContinuousLinearMap.ext
        intro z
        change Matrix.toEuclideanLin (Matrix.of fun i j => (x + y) (i, j)) z = _
        rw [h]
        simp only [map_add, LinearMap.add_apply, bilinearGaussian, add_apply,
          LinearMap.coe_toContinuousLinearMap']
      map_smul' := by
        intro c x
        have h : (Matrix.of fun i j => (c • x) (i, j)) = c • Matrix.of (fun i j => x (i, j)) := rfl
        apply ContinuousLinearMap.ext
        intro z
        change Matrix.toEuclideanLin (Matrix.of fun i j => (c • x) (i, j)) z = _
        rw [h]
        simp only [map_smul, LinearMap.smul_apply, bilinearGaussian, smul_apply,
          RingHom.id_apply, LinearMap.coe_toContinuousLinearMap'] }
  exact T.continuous_of_finiteDimensional.measurable

private def frob {a b : ℕ} (L : V a →L[ℝ] V b) : ℝ :=
  √(∑ i, ‖L (EuclideanSpace.single i 1)‖ ^ 2)

private lemma integral_norm_sq_apply_stdGaussian {a b : ℕ} (L : V a →L[ℝ] V b) :
    ∫ x, ‖L x‖ ^ 2 ∂stdGaussian (V a) = (frob L) ^ 2 := by
  have hin (z : V a) : ∫ x, ⟪z, x⟫ ^ 2 ∂stdGaussian (V a) = ‖z‖ ^ 2 := by
    have H := variance_dual_stdGaussian (innerSL ℝ z)
    rw [variance_of_integral_eq_zero (by fun_prop) (integral_strongDual_stdGaussian _)] at H
    simpa only [innerSL_apply_apply, innerSL_apply_norm] using H
  have hint (z : V a) : Integrable (fun x : V a => ⟪z, x⟫ ^ 2) (stdGaussian (V a)) := by
    by_cases h : z = 0
    · simp [h]
    apply Integrable.of_integral_ne_zero
    rw [hin]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  let e (j : Fin b) := EuclideanSpace.single j (1 : ℝ)
  have hcoord (x : V a) (j : Fin b) : (L x) j = ⟪(L†) (e j), x⟫ := by
    rw [L.adjoint_inner_left]
    simp [e, EuclideanSpace.single, PiLp.inner_apply, RCLike.inner_apply]
  have hsum (x : V a) : ‖L x‖ ^ 2 = ∑ j, ⟪(L†) (e j), x⟫ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [hcoord]
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun j _ => hint _)]
  simp_rw [hin, frob, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hleft (j : Fin b) : ‖(L†) (e j)‖ ^ 2 = ∑ i, (L (EuclideanSpace.single i 1) j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    have hc (z : V a) : z i = ⟪EuclideanSpace.single i 1, z⟫ := by
      simp [EuclideanSpace.single, PiLp.inner_apply, RCLike.inner_apply]
    rw [hc, real_inner_comm, L.adjoint_inner_left]
    simp [e, EuclideanSpace.single, PiLp.inner_apply, RCLike.inner_apply]
  simp_rw [hleft, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_comm

private lemma integral_norm_apply_stdGaussian_le {a b : ℕ} (L : V a →L[ℝ] V b) :
    (∫ x, ‖L x‖ ∂stdGaussian (V a)) ≤ frob L := by
  have hi : Integrable (fun x : V a => ‖L x‖ ^ 2) (stdGaussian (V a)) :=
    (IsGaussian.memLp_two_id.norm.integrable_sq.const_mul (‖L‖ ^ 2)).mono' (by fun_prop) <|
      ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2
  have h := mean_le_rpow_of_nat_moment (stdGaussian (V a))
    (f := fun x => ‖L x‖) (by fun_prop) (fun _ => norm_nonneg _) (by decide : 1 ≤ 2) hi
  rw [integral_norm_sq_apply_stdGaussian L] at h
  norm_num only [Nat.cast_ofNat] at h
  have hnonneg : 0 ≤ frob L := sqrt_nonneg _
  rw [← sqrt_eq_rpow, sqrt_sq hnonneg] at h
  exact h

private lemma bilinear_norm_le_of_unit_bounds {a b : ℕ} (L : V b →L[ℝ] V a) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ u : V a, ∀ v : V b, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ⟪u, L v⟫ ≤ C) :
    ‖L‖ ≤ C := by
  apply L.opNorm_le_bound hC
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let v' := ‖v‖⁻¹ • v
  have hv' : ‖v'‖ = 1 := by simp [v', norm_smul, hvn.ne']
  by_cases hL : L v' = 0
  · have h : ‖v‖ • v' = v := by simp [v', smul_smul, hvn.ne']
    rw [← h, map_smul, hL, smul_zero, norm_zero]
    positivity
  have hLn : 0 < ‖L v'‖ := norm_pos_iff.mpr hL
  let u := ‖L v'‖⁻¹ • L v'
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hLn.ne']
  have hinner : ⟪u, L v'⟫ = ‖L v'‖ := by
    dsimp [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have h := hb u v' hu.le hv'.le
  rw [hinner] at h
  have he : ‖L v'‖ = ‖L v‖ / ‖v‖ := by
    simp [v', norm_smul, div_eq_mul_inv, mul_comm]
  exact (div_le_iff₀ hvn).mp (he ▸ h)

private lemma opNorm_eq_sup_pair_dense {a b : ℕ} (L : V b →L[ℝ] V a)
    (u : ℕ → Metric.closedBall (0 : V a) 1 × Metric.closedBall (0 : V b) 1) (hu : DenseRange u) :
    ‖L‖ = ⨆ i, ⟪(u i).1.1, L (u i).2.1⟫ := by
  let B := Metric.closedBall (0 : V a) 1 × Metric.closedBall (0 : V b) 1
  let s (q : B) := ⟪q.1.1, L q.2.1⟫
  have hbound (q : B) : |s q| ≤ ‖L‖ := by
    have h1 : ‖q.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
    have h2 : ‖q.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
    calc
      _ ≤ ‖q.1.1‖ * ‖L q.2.1‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (‖L‖ * 1) := mul_le_mul h1
        ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
        (norm_nonneg _) zero_le_one
      _ = _ := by simp
  let C := ⨆ i, s (u i)
  have hb : BddAbove (Set.range fun i => s (u i)) := ⟨‖L‖, by
    rintro _ ⟨i, rfl⟩; exact (le_abs_self _).trans (hbound (u i))⟩
  have hc : Continuous s := by
    change Continuous (fun q : Metric.closedBall (0 : V a) 1 × Metric.closedBall (0 : V b) 1 =>
      ⟪q.1.1, L q.2.1⟫)
    fun_prop
  have hclosed : IsClosed {q | s q ≤ C} := isClosed_le hc continuous_const
  have hsub : Set.range u ⊆ {q | s q ≤ C} := by
    rintro _ ⟨i, rfl⟩
    exact le_ciSup hb i
  have hall (q : B) : s q ≤ C := (closure_minimal hsub hclosed) (hu q)
  have hC : 0 ≤ C := by simpa [s] using hall ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  refine le_antisymm (bilinear_norm_le_of_unit_bounds L hC fun x y hx hy => ?_)
    (ciSup_le fun i => (le_abs_self _).trans (hbound (u i)))
  exact hall ⟨⟨x, by simpa using hx⟩, ⟨y, by simpa using hy⟩⟩

private lemma frob_adjoint {a b : ℕ} (L : V a →L[ℝ] V b) : frob (L†) = frob L := by
  unfold frob
  congr 1
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h (n : ℕ) (v : V n) (a : Fin n) : v a = ⟪EuclideanSpace.single a 1, v⟫ := by
    simp [EuclideanSpace.single, PiLp.inner_apply, RCLike.inner_apply]
  rw [h a, h b, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

private lemma integral_norm_gaussian_entries {J : Type*} [Fintype J] :
    Integrable (fun z : J → ℝ => ‖z‖) (stdEntries J) := by
  have hi (j : J) : Integrable (fun z : J → ℝ => |z j|) (stdEntries J) :=
    (measurePreserving_eval (fun _ : J => gaussianReal 0 1) j).integrable_comp_of_integrable
      (((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm)
  refine (integrable_finsetSum Finset.univ fun j _ => hi j).mono'
    (show AEStronglyMeasurable (fun z : J → ℝ => ‖z‖) _ by fun_prop) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg (z j))).2 ?_
  intro j
  exact Finset.single_le_sum (fun i _ => abs_nonneg (z i)) (Finset.mem_univ j)

private lemma stdEntries_projLeft {J K : Type*} [Fintype J] [Fintype K] :
    MeasurePreserving (fun z : J ⊕ K → ℝ => z ∘ Sum.inl) (stdEntries (J ⊕ K)) (stdEntries J) :=
  (measurePreserving_fst (μ := stdEntries J) (ν := stdEntries K)).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ K => gaussianReal 0 1))

private lemma stdEntries_projRight {J K : Type*} [Fintype J] [Fintype K] :
    MeasurePreserving (fun z : J ⊕ K → ℝ => z ∘ Sum.inr) (stdEntries (J ⊕ K)) (stdEntries K) :=
  (measurePreserving_snd (μ := stdEntries J) (ν := stdEntries K)).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ K => gaussianReal 0 1))

private lemma toLp_preserving (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (stdEntries (Fin n)) (stdGaussian (V n)) :=
  ⟨by fun_prop, map_pi_eq_stdGaussian⟩

private lemma abs_scaled_gaussian_inner_le {a b m n : ℕ} (S : V a →L[ℝ] V m)
    (T : V n →L[ℝ] V b) (g : Fin a × Fin b → ℝ) (u : V m) (v : V n)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |⟪u, S (bilinearGaussian g (T v))⟫| ≤
      (∑ _ : Fin a × Fin b, ‖S‖ * ‖T‖) * ‖g‖ := by
  rw [← S.adjoint_inner_left, bilinearGaussian_inner]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hS : ‖(S†) u‖ ≤ ‖S‖ := by
    have hAdj : ‖S†‖ = ‖S‖ := LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint S
    exact ((S†).le_opNorm u).trans (by
      rw [hAdj]
      simpa using mul_le_mul_of_nonneg_left hu (norm_nonneg S))
  have hT : ‖T v‖ ≤ ‖T‖ := (T.le_opNorm v).trans (by
    simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg T))
  have hx : |((S†) u) j.1| ≤ ‖S‖ := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans hS
  have hy : |(T v) j.2| ≤ ‖T‖ := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans hT
  simp only [abs_mul]
  exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) (norm_nonneg _)) (norm_le_pi_norm g j)
    (abs_nonneg _) (by positivity)

set_option maxHeartbeats 800000 in
-- The Gaussian coordinate reindexing and operator-norm elaboration exceed the default budget.
private lemma integral_norm_scaled_gaussian_le {a b m n : ℕ} (S : V a →L[ℝ] V m)
    (T : V n →L[ℝ] V b) :
    (∫ g, ‖S ∘L bilinearGaussian g ∘L T‖ ∂stdEntries (Fin a × Fin b)) ≤
      ‖S‖ * frob T + frob S * ‖T‖ := by
  let A := Fin a × Fin b
  let B := Fin a ⊕ Fin b
  let J := (Fin a × Fin b) ⊕ (Fin a ⊕ Fin b)
  let H := Metric.closedBall (0 : V m) 1 × Metric.closedBall (0 : V n) 1
  have : Nonempty H := ⟨⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩
  let q := TopologicalSpace.denseSeq H
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq H
  let u (i : ℕ) : V m := (q i).1.1
  let v (i : ℕ) : V n := (q i).2.1
  let s (i : ℕ) := (S†) (u i)
  let t (i : ℕ) := T (v i)
  let X (i : ℕ) : J → ℝ := Sum.elim (fun j => s i j.1 * t i j.2) 0
  let Y (i : ℕ) : J → ℝ := Sum.elim 0 (Sum.elim
    (fun j => ‖t i‖ * s i j) (fun j => ‖s i‖ * t i j))
  let g (z : J → ℝ) : A → ℝ := z ∘ Sum.inl
  let x (z : J → ℝ) : V a := WithLp.toLp 2 (fun j => z (.inr (.inl j)))
  let y (z : J → ℝ) : V b := WithLp.toLp 2 (fun j => z (.inr (.inr j)))
  have hg : MeasurePreserving g (stdEntries J) (stdEntries A) := stdEntries_projLeft
  have hx : MeasurePreserving x (stdEntries J) (stdGaussian (V a)) :=
    (toLp_preserving a).comp (stdEntries_projLeft.comp stdEntries_projRight)
  have hy : MeasurePreserving y (stdEntries J) (stdGaussian (V b)) :=
    (toLp_preserving b).comp (stdEntries_projRight.comp stdEntries_projRight)
  have hu (i : ℕ) : ‖u i‖ ≤ 1 := mem_closedBall_zero_iff.mp (q i).1.2
  have hv (i : ℕ) : ‖v i‖ ≤ 1 := mem_closedBall_zero_iff.mp (q i).2.2
  have hX (i : ℕ) (z : J → ℝ) : (∑ j, X i j * z j) =
      ⟪u i, S (bilinearGaussian (g z) (T (v i)))⟫ := by
    rw [← S.adjoint_inner_left, bilinearGaussian_inner]
    change (∑ j : (Fin a × Fin b) ⊕ (Fin a ⊕ Fin b), X i j * z j) = _
    rw [Fintype.sum_sum_type]
    simp [X, g, s, t]
  have hY (i : ℕ) (z : J → ℝ) : (∑ j, Y i j * z j) =
      ‖t i‖ * ⟪u i, S (x z)⟫ + ‖s i‖ * ⟪(T†) (y z), v i⟫ := by
    rw [← S.adjoint_inner_left, T.adjoint_inner_left, real_inner_comm (x := T (v i)) (y := y z)]
    change (∑ j : A ⊕ (Fin a ⊕ Fin b), Y i j * z j) = _
    simp only [Y, Fintype.sum_sum_type, Sum.elim_inl, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, Sum.elim_inr, zero_add, mul_assoc, ← Finset.mul_sum]
    congr 1 <;> congr 1
    · exact score_entries_eq_inner (s i) (x z)
    · exact score_entries_eq_inner (t i) (y z)
  have horth (i j : ℕ) : (∑ k, X i k * Y j k) = 0 := by
    change (∑ k : A ⊕ B, X i k * Y j k) = 0
    simp [Fintype.sum_sum_type, X, Y]
  have hspread (i j : ℕ) : (∑ k, (X i k - X j k) ^ 2) ≤ ∑ k, (Y i k - Y j k) ^ 2 := by
    change (∑ k : A ⊕ (Fin a ⊕ Fin b), (X i k - X j k) ^ 2) ≤
      ∑ k : A ⊕ (Fin a ⊕ Fin b), (Y i k - Y j k) ^ 2
    simp only [X, Y, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      sub_self, zero_pow (by decide : 2 ≠ (0 : ℕ)), Finset.sum_const_zero, add_zero, zero_add]
    change (∑ k : Fin a × Fin b, _) ≤ _
    rw [sum_sq_gaussian_tensor]
    simpa only [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul] using gaussian_tensor_increment (s i) (s j) (t i) (t j)
  let D (z : J → ℝ) := (∑ _ : A, ‖S‖ * ‖T‖) * ‖g z‖
  have hD : Integrable D (stdEntries J) :=
    (hg.integrable_comp_of_integrable integral_norm_gaussian_entries).const_mul _
  let M (z : J → ℝ) := ‖T‖ * ‖S (x z)‖ + ‖S‖ * ‖(T†) (y z)‖
  have hMs : Integrable (fun z => ‖S (x z)‖) (stdEntries J) := hx.integrable_comp_of_integrable
    (S.integrable_comp IsGaussian.integrable_id).norm
  have hMt : Integrable (fun z => ‖(T†) (y z)‖) (stdEntries J) := hy.integrable_comp_of_integrable
    ((T†).integrable_comp IsGaussian.integrable_id).norm
  have hM : Integrable M (stdEntries J) := (hMs.const_mul _).add (hMt.const_mul _)
  have heY (i : ℕ) (z : J → ℝ) : (∑ j, Y i j * z j) ≤ M z := by
    rw [hY]
    have hT : ‖t i‖ ≤ ‖T‖ := (T.le_opNorm _).trans (by
      simpa [mul_one] using mul_le_mul_of_nonneg_left (hv i) (norm_nonneg T))
    have hS : ‖s i‖ ≤ ‖S‖ := by
      have hAdj : ‖S†‖ = ‖S‖ := LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint S
      exact ((S†).le_opNorm _).trans (by
        rw [hAdj]; simpa using mul_le_mul_of_nonneg_left (hu i) (norm_nonneg S))
    apply add_le_add
    · have h1 : ⟪u i, S (x z)⟫ ≤ ‖S (x z)‖ := (real_inner_le_norm _ _).trans (by
        simpa [one_mul] using mul_le_mul_of_nonneg_right (hu i) (norm_nonneg (S (x z))))
      exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    · have h1 : ⟪(T†) (y z), v i⟫ ≤ ‖(T†) (y z)‖ := (real_inner_le_norm _ _).trans (by
        simpa using mul_le_mul_of_nonneg_left (hv i) (norm_nonneg ((T†) (y z))))
      exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  have h := integral_countable_linear_le horth hspread D hD
    (fun i z => (congrArg abs (hX i z)).symm ▸ abs_scaled_gaussian_inner_le S T (g z)
      (u i) (v i) (hu i) (hv i)) M hM heY
  simp_rw [hX] at h
  have hid (z : J → ℝ) : (⨆ i, ⟪u i, S (bilinearGaussian (g z) (T (v i)))⟫) =
      ‖S ∘L bilinearGaussian (g z) ∘L T‖ :=
    (opNorm_eq_sup_pair_dense (S ∘L bilinearGaussian (g z) ∘L T) q hq).symm
  simp_rw [hid] at h
  have hmg : Measurable (fun z : A → ℝ => ‖S ∘L bilinearGaussian z ∘L T‖) := by
    have hcon : Continuous (fun G : V b →L[ℝ] V a => ‖S ∘L G ∘L T‖) := by fun_prop
    exact hcon.measurable.comp measurable_bilinearGaussian
  rw [← integral_map hg.measurable.aemeasurable hmg.aestronglyMeasurable, hg.map_eq] at h
  dsimp only [M] at h
  rw [integral_add (hMs.const_mul _) (hMt.const_mul _), integral_const_mul, integral_const_mul] at h
  rw [← integral_map hx.measurable.aemeasurable (by fun_prop :
    AEStronglyMeasurable (fun x : V a => ‖S x‖) (Measure.map x (stdEntries J))), hx.map_eq,
    ← integral_map hy.measurable.aemeasurable (by fun_prop :
    AEStronglyMeasurable (fun y : V b => ‖(T†) y‖) (Measure.map y (stdEntries J))), hy.map_eq] at h
  calc
    _ ≤ (‖T‖ * (∫ x : V a, ‖S x‖ ∂stdGaussian (V a))) +
        ‖S‖ * (∫ y : V b, ‖(T†) y‖ ∂stdGaussian (V b)) := h
    _ ≤ ‖T‖ * frob S + ‖S‖ * frob (T†) := add_le_add
      (mul_le_mul_of_nonneg_left (integral_norm_apply_stdGaussian_le S) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (integral_norm_apply_stdGaussian_le (T†)) (norm_nonneg _))
    _ = _ := by rw [frob_adjoint, add_comm, mul_comm (‖T‖)]

/-- **Expected operator norm of a standard Gaussian matrix.** For an `n × d` real matrix `G`
with independent standard normal entries, the expected Euclidean operator norm of `G` is at most
`√n + √d`. This is the identity-map case of Gaussian comparison for a scaled Gaussian matrix
(Halko, Martinsson and Tropp, *Finding structure with randomness*, Proposition 10.1). -/
public theorem _root_.ProbabilityTheory.integral_norm_standardGaussianMatrix_le (n d : ℕ) :
    (∫ g, ‖(Matrix.toEuclideanLin (Matrix.of fun i j => g (i, j))).toContinuousLinearMap‖
      ∂(Measure.pi fun _ : Fin n × Fin d => gaussianReal 0 1)) ≤ Real.sqrt n + Real.sqrt d := by
  have hf (k : ℕ) : frob (ContinuousLinearMap.id ℝ (V k)) = Real.sqrt k := by simp [frob]
  have h := integral_norm_scaled_gaussian_le (ContinuousLinearMap.id ℝ (V n))
    (ContinuousLinearMap.id ℝ (V d))
  rw [hf, hf] at h
  refine h.trans ?_
  calc
    _ ≤ 1 * Real.sqrt d + Real.sqrt n * 1 := add_le_add
      (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.sqrt_nonneg _))
    _ = _ := by ring

private lemma integrable_norm_bilinearGaussian {a b : ℕ} :
    Integrable (fun z : Fin a × Fin b → ℝ => ‖bilinearGaussian z‖)
      (stdEntries (Fin a × Fin b)) := by
  let E := Fin a × Fin b
  let N : ℝ := Fintype.card E
  refine (integral_norm_gaussian_entries (J := E) |>.const_mul N).mono'
    measurable_bilinearGaussian.norm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  apply bilinear_norm_le_of_unit_bounds _ (by positivity)
  intro u v hu hv
  have h := abs_scaled_gaussian_inner_le (ContinuousLinearMap.id ℝ (V a))
    (ContinuousLinearMap.id ℝ (V b)) z u v hu hv
  have hS : ‖ContinuousLinearMap.id ℝ (V a)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hT : ‖ContinuousLinearMap.id ℝ (V b)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hh : (∑ _ : E, ‖ContinuousLinearMap.id ℝ (V a)‖ *
      ‖ContinuousLinearMap.id ℝ (V b)‖) ≤ N := by
    unfold N
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset E)) fun _ _ =>
      (mul_le_mul hS hT (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))

/-! ### Putting the estimates together in singular coordinates -/

private def splitRows {k t l : ℕ} : (Fin (k + t) → V l) ≃ᵐ (Fin k → V l) × (Fin t → V l) :=
  (MeasurableEquiv.piCongrLeft (fun _ => V l) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ => V l)

private lemma splitRows_preserving {k t l : ℕ} :
    MeasurePreserving (splitRows (k := k) (t := t) (l := l))
      (rowsLaw (k + t) l) ((rowsLaw k l).prod (rowsLaw t l)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin t => stdGaussian (V l))).comp
    (measurePreserving_piCongrLeft (fun _ : Fin k ⊕ Fin t => stdGaussian (V l)) finSumFinEquiv.symm)

private lemma splitRows_symm_inl {k t l : ℕ} (r : (Fin k → V l) × (Fin t → V l)) (i : Fin k) :
    splitRows.symm r (Fin.castAdd t i) = r.1 i := by
  change (finSumFinEquiv.symm (Fin.castAdd t i)).elim r.1 r.2 = _
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
  rfl

private lemma splitRows_symm_inr {k t l : ℕ} (r : (Fin k → V l) × (Fin t → V l)) (j : Fin t) :
    splitRows.symm r (Fin.natAdd k j) = r.2 j := by
  change (finSumFinEquiv.symm (Fin.natAdd k j)).elim r.1 r.2 = _
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
  rfl

private def synthesizeColumns {n l : ℕ} (b : OrthonormalBasis (Fin n) ℝ (V n)) :
    (Fin n → V l) ≃ᵐ (Fin n × Fin l → ℝ) :=
  (transposedRows n l).trans ((MeasurableEquiv.piCongrRight fun _ =>
    b.repr.symm.toMeasurableEquiv).trans ((flattenRows l n).trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.prodComm _ _))))

private lemma synthesizeColumns_preserving {n l : ℕ} (b : OrthonormalBasis (Fin n) ℝ (V n)) :
    MeasurePreserving (synthesizeColumns (l := l) b) (rowsLaw n l) (gaussianMatrixLaw n l) := by
  have hb : MeasurePreserving b.repr.symm.toMeasurableEquiv (stdGaussian (V n))
      (stdGaussian (V n)) := ⟨by fun_prop, stdGaussian_map _⟩
  exact (measurePreserving_piCongrLeft (fun _ : Fin n × Fin l => gaussianReal 0 1)
    (Equiv.prodComm _ _)).comp ((flattenRows_preserving l n).comp
      ((measurePreserving_pi _ _ fun _ => hb).comp (transposedRows_preserving n l)))

private lemma synthesizeColumns_apply {n l : ℕ} (b : OrthonormalBasis (Fin n) ℝ (V n))
    (r : Fin n → V l) (i : Fin n) (j : Fin l) :
    synthesizeColumns b r (i, j) = (∑ t, r t j • b t) i := by
  change (b.repr.symm (WithLp.toLp 2 (fun t => r t j))) i = _
  rw [← b.sum_repr_symm]

private lemma synthesized_sample_apply {n l : ℕ} (b : OrthonormalBasis (Fin n) ℝ (V n))
    (r : Fin n → V l) (z : V l) :
    Matrix.toEuclideanLin (Matrix.of fun i j => synthesizeColumns b r (i, j)) z =
      ∑ t, ⟪r t, z⟫ • b t := by
  ext i
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.of_apply,
    synthesizeColumns_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma basis_energy {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    let b := Matrix.EckartYoungFrobenius.rightSingularBasis A
    let T := Matrix.toEuclideanLin A
    ⟪T (b i), T (b j)⟫ = T.singularValues i ^ 2 * (if i = j then 1 else 0) := by
  intro b T
  rw [← T.adjoint_inner_left]
  change ⟪(T.adjoint ∘ₗ T) (b i), b j⟫ = _
  simp only [b, Matrix.EckartYoungFrobenius.rightSingularBasis,
    LinearMap.IsSymmetric.apply_eigenvectorBasis, real_inner_smul_left,
    OrthonormalBasis.inner_eq_ite, T.sq_singularValues_fin finrank_euclideanSpace_fin,
    RCLike.ofReal_real_eq_id, id_eq]

private def coordinates {m n : ℕ} (M : V m →L[ℝ] V n) {k : ℕ} (s : Fin k → Fin n) :
    V m →L[ℝ] V k :=
  ({ toFun := fun x => WithLp.toLp 2 (fun i => M x (s i))
     map_add' := by intro x y; ext i; simp
     map_smul' := by intro c x; ext i; simp } : V m →ₗ[ℝ] V k).toContinuousLinearMap

private lemma coordinates_apply {m n k : ℕ} (M : V m →L[ℝ] V n) (s : Fin k → Fin n)
    (v : V m) (i : Fin k) : coordinates M s v i = M v (s i) := rfl

private lemma norm_coordinates_le {m n k : ℕ} {M : V m →L[ℝ] V n} {s : Fin k → Fin n}
    (hs : Function.Injective s) (v : V m) : ‖coordinates M s v‖ ≤ ‖M v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, coordinates_apply]
  let e : Fin k ↪ Fin n := ⟨s, hs⟩
  calc
    (∑ i : Fin k, (M v (s i)) ^ 2) = ∑ i ∈ Finset.univ.map e, (M v i) ^ 2 := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

private def synthesis {k m : ℕ} (u : Fin k → V m) : V k →L[ℝ] V m :=
  ({ toFun := fun x => ∑ i, x i • u i
     map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
     map_smul' := by intro c x; simp [smul_smul, Finset.smul_sum] } :
    V k →ₗ[ℝ] V m).toContinuousLinearMap

private lemma synthesis_apply {k m : ℕ} (u : Fin k → V m) (x : V k) :
    synthesis u x = ∑ i, x i • u i := rfl

private lemma synthesis_single {k m : ℕ} (u : Fin k → V m) (i : Fin k) :
    synthesis u (EuclideanSpace.single i 1) = u i := by
  simp [synthesis_apply, EuclideanSpace.single, ite_smul]

private lemma norm_sq_synthesis {k m : ℕ} (u : Fin k → V m)
    (hu : Pairwise fun i j => ⟪u i, u j⟫ = 0) (x : V k) :
    ‖synthesis u x‖ ^ 2 = ∑ j, x j ^ 2 * ‖u j‖ ^ 2 := by
  rw [synthesis_apply, ← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  · intro j _ hji
    simp [real_inner_smul_left, real_inner_smul_right, hu hji.symm]
  · simp [hi]

private lemma norm_synthesis_le {k m : ℕ} (u : Fin k → V m)
    (hu : Pairwise fun i j => ⟪u i, u j⟫ = 0) {σ : ℝ} (hσ : 0 ≤ σ)
    (hbound : ∀ i, ‖u i‖ ≤ σ) : ‖synthesis u‖ ≤ σ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hσ
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sq_synthesis u hu, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_comm (σ ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbound i) _) (sq_nonneg _)

private lemma rowMatrix_apply_inner {k l : ℕ} (r : Fin k → V l) (z : V l) (i : Fin k) :
    Matrix.toEuclideanLin (rowMatrix r) z i = ⟪r i, z⟫ := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rowMatrix, PiLp.inner_apply,
    RCLike.inner_apply, mul_comm]

private lemma residual_block_parts {m k t l : ℕ} (A : Matrix (Fin m) (Fin (k + t)) ℝ)
    (b : OrthonormalBasis (Fin (k + t)) ℝ (V (k + t)))
    (r : (Fin k → V l) × (Fin t → V l)) (hr : LinearIndependent ℝ r.1) :
    let T := (Matrix.toEuclideanLin A).toContinuousLinearMap
    let S := synthesis (fun j : Fin t => T (b (Fin.natAdd k j)))
    let C := (Matrix.toEuclideanLin (rowInverse r.1)).toContinuousLinearMap
    ‖residual A (Matrix.of fun i j => synthesizeColumns b (splitRows.symm r) (i, j))‖ ≤
      ‖S‖ + ‖S ∘L (Matrix.toEuclideanLin (rowMatrix r.2)).toContinuousLinearMap ∘L C‖ := by
  intro T S C
  let L := b.repr.toLinearIsometry.toContinuousLinearMap
  let H := coordinates L (Fin.castAdd t : Fin k → Fin (k + t))
  let K := coordinates L (Fin.natAdd k : Fin t → Fin (k + t))
  let Ω := Matrix.of fun i j => synthesizeColumns b (splitRows.symm r) (i, j)
  let G := (Matrix.toEuclideanLin (rowMatrix r.2)).toContinuousLinearMap
  let Z := (Matrix.toEuclideanLin Ω).toContinuousLinearMap
  have hs (x : V (k + t)) :
      T x = (∑ i : Fin k, H x i • T (b (Fin.castAdd t i))) + S (K x) := by
    have h := congrArg T (b.sum_repr_symm (b.repr x))
    rw [LinearIsometryEquiv.symm_apply_apply, map_sum] at h
    simp only [map_smul] at h
    rw [Fin.sum_univ_add] at h
    exact h.symm
  have hC (x : V k) : Matrix.toEuclideanLin (rowMatrix r.1) (C x) = x := by
    change Matrix.toEuclideanLin (rowMatrix r.1) (Matrix.toEuclideanLin (rowInverse r.1) x) = x
    rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, mul_rowInverse_eq_one hr, Matrix.toLpLin_one, LinearMap.id_apply]
  have hZH (z : V l) : H (Z z) = Matrix.toEuclideanLin (rowMatrix r.1) z := by
    ext i
    change L (Matrix.toEuclideanLin Ω z) (Fin.castAdd t i) = _
    rw [synthesized_sample_apply]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, L, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, b.repr_apply_apply, b.inner_eq_ite, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [splitRows_symm_inl, rowMatrix_apply_inner]
  have hZK (z : V l) : K (Z z) = G z := by
    ext i
    change L (Matrix.toEuclideanLin Ω z) (Fin.natAdd k i) =
      Matrix.toEuclideanLin (rowMatrix r.2) z i
    rw [synthesized_sample_apply]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, L, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, b.repr_apply_apply, b.inner_eq_ite, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [splitRows_symm_inr, rowMatrix_apply_inner]
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  refine (residual_norm_le_difference A Ω x (C (H x))).trans ?_
  have hΩ : Matrix.toEuclideanLin (A * Ω) (C (H x)) = T (Z (C (H x))) :=
    congrArg (fun f : V l →ₗ[ℝ] V m => f (C (H x))) (Matrix.toLpLin_mul_same 2 A Ω)
  rw [hΩ]
  have hdiff : T x - T (Z (C (H x))) = S (K x) - S (G (C (H x))) := by
    rw [hs x, hs (Z (C (H x))), hZH, hZK, hC]
    abel
  change ‖T x - T (Z (C (H x)))‖ ≤ _
  rw [hdiff, add_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · refine (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_coordinates_le (M := L) (Fin.natAdd_injective t k) x).trans_eq (b.repr.norm_map x)
  · change ‖(S ∘L G ∘L C) (H x)‖ ≤ _
    refine ((S ∘L G ∘L C).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_coordinates_le (M := L) (Fin.castAdd_injective k t) x).trans_eq (b.repr.norm_map x)

private lemma integrable_frob_rowInverse {k l : ℕ} (hk : k + 2 < l) :
    Integrable (fun r : Fin (k + 1) → V l =>
      frob (Matrix.toEuclideanLin (rowInverse r)).toContinuousLinearMap) (rowsLaw (k + 1) l) := by
  let F (r : Fin (k + 1) → V l) :=
    frob (Matrix.toEuclideanLin (rowInverse r)).toContinuousLinearMap
  have hF : Measurable F := by
    have hm : Measurable fun r : Fin (k + 1) → V l =>
        (Matrix.toEuclideanLin (rowInverse r)).toContinuousLinearMap :=
      measurable_toEuclideanOp_rowInverse
    have hcont : Continuous (frob (a := k + 1) (b := l)) := by unfold frob; fun_prop
    exact hcont.measurable.comp hm
  have hi (i : Fin (k + 1)) : Integrable (fun r : Fin (k + 1) → V l =>
      ‖Matrix.toEuclideanLin (rowInverse r) (EuclideanSpace.single i 1)‖ ^ 2)
      (rowsLaw (k + 1) l) := by
    have hl : (k : ℝ) + 2 < l := by exact_mod_cast hk
    exact Integrable.of_integral_ne_zero
      ((integral_norm_sq_column_rowInverse hk i).trans_ne (inv_ne_zero (by linarith)))
  have hsq (r : Fin (k + 1) → V l) : F r ^ 2 =
      ∑ i, ‖Matrix.toEuclideanLin (rowInverse r) (EuclideanSpace.single i 1)‖ ^ 2 :=
    sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hInt : Integrable (fun r => F r ^ 2) (rowsLaw (k + 1) l) := by
    simp_rw [hsq]
    exact integrable_finsetSum Finset.univ (fun i _ => hi i)
  exact ((memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 hInt).integrable (by norm_num)

private lemma mean_frob_rowInverse_le {k l : ℕ} (hk : k + 2 < l) :
    (∫ r : Fin (k + 1) → V l, frob (Matrix.toEuclideanLin (rowInverse r)).toContinuousLinearMap
      ∂rowsLaw (k + 1) l) ≤ √((k + 1 : ℝ) / ((l : ℝ) - k - 2)) := by
  let μ := rowsLaw (k + 1) l
  let F (r : Fin (k + 1) → V l) :=
    frob (Matrix.toEuclideanLin (rowInverse r)).toContinuousLinearMap
  have hF : Measurable F := by
    have hm : Measurable fun r : Fin (k + 1) → V l =>
        (Matrix.toEuclideanLin (rowInverse r)).toContinuousLinearMap :=
      measurable_toEuclideanOp_rowInverse
    have hcont : Continuous (frob (a := k + 1) (b := l)) := by unfold frob; fun_prop
    exact hcont.measurable.comp hm
  have hi (i : Fin (k + 1)) : Integrable (fun r : Fin (k + 1) → V l =>
      ‖Matrix.toEuclideanLin (rowInverse r) (EuclideanSpace.single i 1)‖ ^ 2) μ := by
    have hl : (k : ℝ) + 2 < l := by exact_mod_cast hk
    exact Integrable.of_integral_ne_zero
      ((integral_norm_sq_column_rowInverse hk i).trans_ne (inv_ne_zero (by linarith)))
  have hsq (r : Fin (k + 1) → V l) : F r ^ 2 =
      ∑ i, ‖Matrix.toEuclideanLin (rowInverse r) (EuclideanSpace.single i 1)‖ ^ 2 :=
    sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hint : Integrable (fun r => F r ^ 2) μ := by
    simpa only [hsq] using integrable_finsetSum Finset.univ (fun i _ => hi i)
  have h := mean_le_rpow_of_nat_moment μ hF (fun _ => sqrt_nonneg _) (by decide : 1 ≤ 2) hint
  simp_rw [hsq] at h
  rw [integral_rowInverse_frobenius_sq hk] at h
  simpa only [Nat.cast_ofNat, sqrt_eq_rpow] using h

private lemma integrable_norm_rowInverse {k l : ℕ} (hk : k + 2 < l) :
    Integrable (fun r : Fin (k + 1) → V l =>
      ‖(Matrix.toEuclideanLin (rowInverse r)).toContinuousLinearMap‖) (rowsLaw (k + 1) l) := by
  apply (integrable_frob_rowInverse hk).mono'
    measurable_toEuclideanOp_rowInverse.norm.aestronglyMeasurable
  filter_upwards with r
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  let C := (Matrix.toEuclideanLin (rowInverse r)).toContinuousLinearMap
  have h (x : V (k + 1)) : C x = ∑ i, x i • C (EuclideanSpace.single i 1) := by
    let b := EuclideanSpace.basisFun (Fin (k + 1)) ℝ
    have hh := congrArg C (b.sum_repr_symm (b.repr x))
    rw [LinearIsometryEquiv.symm_apply_apply, map_sum] at hh
    simpa [b, EuclideanSpace.basisFun_apply] using hh.symm
  apply C.opNorm_le_bound (sqrt_nonneg _)
  intro x
  conv_lhs => rw [h x]
  refine (norm_sum_le _ _).trans ?_
  let y := fun i : Fin (k + 1) => ‖C (EuclideanSpace.single i 1)‖
  simp only [norm_smul, Real.norm_eq_abs]
  change (∑ i, |x i| * y i) ≤ √(∑ i, y i ^ 2) * ‖x‖
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (by positivity)).mp
  rw [mul_pow, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), EuclideanSpace.real_norm_sq_eq,
    mul_comm]
  simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |x i|) y

private def gaussianRowsOp {a b : ℕ} (r : Fin a → V b) : V b →L[ℝ] V a :=
  bilinearGaussian (flattenRows a b r)

private lemma measurable_gaussianRowsOp {a b : ℕ} :
    Measurable (gaussianRowsOp (a := a) (b := b)) :=
  (measurable_bilinearGaussian (a := a) (b := b)).comp (flattenRows a b).measurable

private lemma integrable_norm_gaussianRowsOp {a b : ℕ} :
    Integrable (fun s : Fin a → V b => ‖gaussianRowsOp s‖) (rowsLaw a b) := by
  change Integrable ((fun z : Fin a × Fin b → ℝ => ‖bilinearGaussian z‖) ∘ flattenRows a b)
    (rowsLaw a b)
  exact (flattenRows_preserving a b).integrable_comp_of_integrable
    (integrable_norm_bilinearGaussian (a := a) (b := b))

private lemma gaussianRowsOp_eq {a b : ℕ} (r : Fin a → V b) :
    gaussianRowsOp r = (Matrix.toEuclideanLin (rowMatrix r)).toContinuousLinearMap := by
  rfl

private lemma integral_scaled_rows_le {a b h m : ℕ} (S : V a →L[ℝ] V m)
    (C : V h →L[ℝ] V b) :
    (∫ s : Fin a → V b, ‖S ∘L (Matrix.toEuclideanLin (rowMatrix s)).toContinuousLinearMap ∘L C‖
      ∂rowsLaw a b) ≤ ‖S‖ * frob C + frob S * ‖C‖ := by
  have hf := (flattenRows_preserving a b).integral_comp'
    (fun x => ‖S ∘L bilinearGaussian x ∘L C‖)
  exact hf.trans_le (integral_norm_scaled_gaussian_le S C)

private lemma integrable_sandwich_prod {X Y E F H K : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (S : H →L[ℝ] K) {C : X → E →L[ℝ] F} {G : Y → F →L[ℝ] H}
    (hm : Measurable (fun z : X × Y => ‖S ∘L G z.2 ∘L C z.1‖))
    (hiC : Integrable (fun x => ‖C x‖) μ) (hiG : Integrable (fun y => ‖G y‖) ν) :
    Integrable (fun z : X × Y => ‖S ∘L G z.2 ∘L C z.1‖) (μ.prod ν) := by
  refine ((hiC.mul_prod hiG).const_mul ‖S‖).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  simp only [Real.norm_of_nonneg (norm_nonneg _)]
  calc
    _ ≤ ‖S‖ * ‖G z.2 ∘L C z.1‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖S‖ * (‖G z.2‖ * ‖C z.1‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = _ := by ring

private lemma mean_residual_split {m k t p : ℕ} (hp : 2 ≤ p)
    (A : Matrix (Fin m) (Fin (k + 1 + t)) ℝ)
    (b : OrthonormalBasis (Fin (k + 1 + t)) ℝ (V (k + 1 + t))) :
    let T := (Matrix.toEuclideanLin A).toContinuousLinearMap
    let S := synthesis (fun j : Fin t => T (b (Fin.natAdd (k + 1) j)))
    (∫ ω, ‖residual A (Matrix.of fun i j => ω (i, j))‖
        ∂gaussianMatrixLaw (k + 1 + t) (k + 1 + p)) ≤
      ‖S‖ + ‖S‖ * √((k + 1 : ℝ) / (p - 1 : ℝ)) + frob S * (exp 1 * √((k + 1 : ℝ) + p) / p) := by
  intro T S
  let l := k + 1 + p
  let μ := rowsLaw (k + 1) l
  let ν := rowsLaw t l
  let e := synthesizeColumns (l := l) b
  let d := splitRows (k := k + 1) (t := t) (l := l)
  let f (z : (Fin (k + 1) → V l) × (Fin t → V l)) :=
    ‖residual A (Matrix.of fun i j => e (d.symm z) (i, j))‖
  let C (r : Fin (k + 1) → V l) := (Matrix.toEuclideanLin (rowInverse r)).toContinuousLinearMap
  let G : (Fin t → V l) → V l →L[ℝ] V t := @gaussianRowsOp t l
  let g (z : (Fin (k + 1) → V l) × (Fin t → V l)) := ‖S ∘L G z.2 ∘L C z.1‖
  have hd : MeasurePreserving d (rowsLaw (k + 1 + t) l) (μ.prod ν) := splitRows_preserving
  have he : MeasurePreserving e (rowsLaw (k + 1 + t) l) (gaussianMatrixLaw (k + 1 + t) l) :=
    synthesizeColumns_preserving b
  let ed := d.symm.trans e
  have hed : MeasurePreserving ed (μ.prod ν) (gaussianMatrixLaw (k + 1 + t) l) :=
    he.comp hd.symm
  have hf : Integrable f (μ.prod ν) :=
    hed.integrable_comp_of_integrable (integrable_norm_residual (l := l) A)
  have hCm : Measurable C := measurable_toEuclideanOp_rowInverse
  have hGm : Measurable G := measurable_gaussianRowsOp (a := t) (b := l)
  have hC : Integrable (fun r => ‖C r‖) μ := integrable_norm_rowInverse (by dsimp [l]; omega)
  have hCF : Integrable (fun r => frob (C r)) μ :=
    integrable_frob_rowInverse (by dsimp [l]; omega)
  have hG : Integrable (fun s => ‖G s‖) ν := integrable_norm_gaussianRowsOp (a := t) (b := l)
  have hgm : Measurable g := by
    have hh : Continuous (fun z : (V l →L[ℝ] V t) × (V (k + 1) →L[ℝ] V l) =>
        ‖S ∘L z.1 ∘L z.2‖) := by fun_prop
    have hm : Measurable (fun z : (Fin (k + 1) → V l) × (Fin t → V l) => (G z.2, C z.1)) :=
      (hGm.comp measurable_snd).prodMk (hCm.comp measurable_fst)
    change Measurable ((fun z : (V l →L[ℝ] V t) × (V (k + 1) →L[ℝ] V l) =>
      ‖S ∘L z.1 ∘L z.2‖) ∘ fun z : (Fin (k + 1) → V l) × (Fin t → V l) => (G z.2, C z.1))
    exact hh.measurable.comp hm
  have hg : Integrable g (μ.prod ν) := integrable_sandwich_prod S hgm hC hG
  have hrank : ∀ᵐ z ∂μ.prod ν, LinearIndependent ℝ z.1 :=
    (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae
      (ae_independent_rows (by dsimp [l]; omega))
  have hr : ∀ᵐ z ∂μ.prod ν, f z ≤ ‖S‖ + g z := by
    filter_upwards [hrank] with z hz
    change f z ≤ ‖S‖ + ‖S ∘L gaussianRowsOp z.2 ∘L C z.1‖
    rw [gaussianRowsOp_eq]
    exact residual_block_parts A b z hz
  have hU := integral_mono_ae hf ((integrable_const (μ := μ.prod ν) ‖S‖).add hg) hr
  simp only [Pi.add_apply] at hU
  have hF : (∫ z, f z ∂μ.prod ν) =
      ∫ ω, ‖residual A (Matrix.of fun i j => ω (i, j))‖
        ∂gaussianMatrixLaw (k + 1 + t) l :=
    hed.integral_comp' (fun ω => ‖residual A (Matrix.of fun i j => ω (i, j))‖)
  have hg' : (∫ z, g z ∂μ.prod ν) ≤ ‖S‖ * (∫ r, frob (C r) ∂μ) +
      frob S * (∫ r, ‖C r‖ ∂μ) := by
    rw [integral_prod _ hg]
    have hpt (r : Fin (k + 1) → V l) : (∫ s, g (r, s) ∂ν) ≤
        ‖S‖ * frob (C r) + frob S * ‖C r‖ := integral_scaled_rows_le S (C r)
    exact hg.integral_prod_left |> fun hInt => by
      have hh := integral_mono hInt ((hCF.const_mul ‖S‖).add (hC.const_mul (frob S))) hpt
      have hval : (∫ r, (‖S‖ * frob (C r) + frob S * ‖C r‖) ∂μ) =
          ‖S‖ * (∫ r, frob (C r) ∂μ) + frob S * (∫ r, ‖C r‖ ∂μ) := by
        rw [integral_add (hCF.const_mul _) (hC.const_mul _), integral_const_mul, integral_const_mul]
      exact hh.trans_eq hval
  rw [hF, integral_add (integrable_const _) hg, integral_const, probReal_univ, one_smul] at hU
  have hFrob : (∫ r, frob (C r) ∂μ) ≤ √((k + 1 : ℝ) / (p - 1 : ℝ)) := by
    have hh := mean_frob_rowInverse_le (k := k) (l := l) (by dsimp [l]; omega)
    have hdif : (l : ℝ) - k - 2 = p - 1 := by push_cast [l]; ring
    rw [hdif] at hh
    exact hh
  have hOp := integral_rowInverse_operator_le (k := k) hp
  calc
    _ ≤ ‖S‖ + (∫ z, g z ∂μ.prod ν) := hU
    _ ≤ ‖S‖ + (‖S‖ * (∫ r, frob (C r) ∂μ) + frob S * (∫ r, ‖C r‖ ∂μ)) :=
      add_le_add le_rfl hg'
    _ ≤ _ := by
      rw [add_assoc]
      exact add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_left hFrob (norm_nonneg S))
        (mul_le_mul_of_nonneg_left hOp (show 0 ≤ frob S from sqrt_nonneg _)))

private lemma tail_synthesis_norms {m k t : ℕ} (A : Matrix (Fin m) (Fin (k + t)) ℝ) :
    let T := Matrix.toEuclideanLin A
    let b := Matrix.EckartYoungFrobenius.rightSingularBasis A
    let S := synthesis (fun j : Fin t => T (b (Fin.natAdd k j)))
    ‖S‖ ≤ T.singularValues k ∧ frob S = √(∑ j ∈ Finset.Ico k (k + t), T.singularValues j ^ 2) := by
  intro T b S
  let u (j : Fin t) := T (b (Fin.natAdd k j))
  have hu : Pairwise fun i j => ⟪u i, u j⟫ = 0 := fun i j hij => by
    have hne : Fin.natAdd k i ≠ Fin.natAdd k j := fun h => hij (Fin.natAdd_injective t k h)
    simpa only [u, T, b, ite_eq_right hne, mul_zero] using
      basis_energy A (Fin.natAdd k i) (Fin.natAdd k j)
  have hn (j : Fin t) : ‖u j‖ ^ 2 = T.singularValues (Fin.natAdd k j) ^ 2 := by
    simpa [real_inner_self_eq_norm_sq, u, T, b] using
      basis_energy A (Fin.natAdd k j) (Fin.natAdd k j)
  constructor
  · apply norm_synthesis_le u hu (T.singularValues_nonneg k)
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (T.singularValues_nonneg k)).mp
    rw [hn]
    exact pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone (by simp)) 2
  · unfold frob
    congr 1
    change (∑ i : Fin t, ‖synthesis u (EuclideanSpace.single i 1)‖ ^ 2) = _
    simp_rw [synthesis_single, hn]
    apply Finset.sum_bij (fun i _ => (Fin.natAdd k i).val)
    · intro i _
      exact Finset.mem_Ico.mpr ⟨by simp, (Fin.natAdd k i).isLt⟩
    · intro i _ j _ hij
      have h : Fin.natAdd k i = Fin.natAdd k j := Fin.ext hij
      exact Fin.natAdd_injective t k h
    · intro j hj
      have hmin := (Finset.mem_Ico.mp hj).1
      have hmax := (Finset.mem_Ico.mp hj).2
      refine ⟨⟨j - k, by omega⟩, Finset.mem_univ _, ?_⟩
      change k + (j - k) = j
      omega
    · intro i _
      rfl

set_option maxHeartbeats 600000 in
-- Elaborating both the singular-coordinate expression and the original statement takes extra work.
private lemma integral_norm_residual_le_core {m n k p : ℕ} (hk : 0 < k) (hp : 2 ≤ p)
    (hkn : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, ‖residual A (Matrix.of fun i j => ω (i, j))‖ ∂(gaussianMatrixLaw n (k + p)) ≤
      (1 + Real.sqrt (k / (p - 1 : ℝ))) * (Matrix.toEuclideanLin A).singularValues k +
        Real.exp 1 * Real.sqrt (k + p : ℝ) / p *
          Real.sqrt (∑ j ∈ Finset.Ico k n, (Matrix.toEuclideanLin A).singularValues j ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = k + 1 + t := ⟨n - (k + 1), by omega⟩
  let T := Matrix.toEuclideanLin A
  let b := Matrix.EckartYoungFrobenius.rightSingularBasis A
  let S := synthesis (fun j : Fin t => T (b (Fin.natAdd (k + 1) j)))
  have h := mean_residual_split hp A b
  change _ ≤ ‖S‖ + ‖S‖ * √((k + 1 : ℝ) / (p - 1 : ℝ)) +
    frob S * (exp 1 * √((k + 1 : ℝ) + p) / p) at h
  obtain ⟨hn, hf⟩ := tail_synthesis_norms (k := k + 1) (t := t) A
  change ‖S‖ ≤ T.singularValues (k + 1) at hn
  change frob S = √(∑ j ∈ Finset.Ico (k + 1) (k + 1 + t), T.singularValues j ^ 2) at hf
  refine h.trans ?_
  rw [hf]
  push_cast
  calc
    _ ≤ T.singularValues (k + 1) + T.singularValues (k + 1) * √((k + 1 : ℝ) / (p - 1 : ℝ)) +
        √(∑ j ∈ Finset.Ico (k + 1) (k + 1 + t), T.singularValues j ^ 2) *
          (exp 1 * √((k + 1 : ℝ) + p) / p) :=
      add_le_add (add_le_add hn (mul_le_mul_of_nonneg_right hn (sqrt_nonneg _))) le_rfl
    _ = _ := by
      change _ = (1 + √((k + 1 : ℝ) / (p - 1))) * T.singularValues (k + 1) + _
      ring

end

variable {m n : ℕ}

/-- **Average spectral error of the randomized range finder** (N. Halko, P.-G. Martinsson and
J. A. Tropp, *Finding structure with randomness*, SIAM Rev. 53 (2011), arXiv:0909.4061,
Theorem 10.6). Under the hypotheses of Theorem 10.5,
`E ‖(I - P_{AΩ}) A‖ ≤ (1 + (k / (p - 1))^{1/2}) σ_{k+1} + (e √(k + p) / p) (∑_{j>k} σⱼ²)^{1/2}`,
where `‖·‖` is the spectral (operator) norm; with 0-indexed singular values, `σ_{k+1}` is
`singularValues k`. -/
public theorem integral_norm_residual_le {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p)
    (hkp : k + p ≤ min m n) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, ‖residual A (Matrix.of fun i j => ω (i, j))‖ ∂(gaussianMatrixLaw n (k + p)) ≤
      (1 + Real.sqrt (k / (p - 1 : ℝ))) * (Matrix.toEuclideanLin A).singularValues k +
        Real.exp 1 * Real.sqrt (k + p : ℝ) / p *
          Real.sqrt (∑ j ∈ Finset.Ico k n, (Matrix.toEuclideanLin A).singularValues j ^ 2) :=
  integral_norm_residual_le_core (by omega) hp (le_trans (Nat.le_add_right k p)
    (le_trans hkp (min_le_right m n))) A

end MathlibExt.LinearAlgebra.Matrix.RandomizedRangeFinderWanted
