/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianConditioning
public import MathlibExt.Probability.Distributions.CochranTheorem
import MathlibExt.Probability.Distributions.GammaSum

/-! # Whitening centered Gaussian vectors and summing their squared lengths -/

public section

open MeasureTheory Matrix MetaMathlibExt
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- **Whitening a nonsingular Gaussian.** The inverse positive square root of a positive
covariance matrix sends its centered Gaussian law to the standard Gaussian law.

Sources: B. D. O. Anderson and J. B. Moore, *Optimal Filtering* (1979), §§5.3–5.4. -/
theorem measurePreserving_whitenMultivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    MeasurePreserving (toEuclideanLin (CFC.sqrt S)⁻¹) (multivariateGaussian 0 S)
      (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) := by
  let A := CFC.sqrt S
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1
    ((CFC.isUnit_sqrt_iff S hS.posSemidef.nonneg).2 hS.isUnit)
  have ht : Aᵀ = A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg S).posSemidef.isHermitian.eq
  have hs : A * A = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have he : A⁻¹ * S * A⁻¹ᵀ = 1 := by
    rw [Matrix.transpose_nonsing_inv, ht, ← hs, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mul, Matrix.mul_nonsing_inv _ hu]
  exact ⟨(continuous_toEuclideanLin _).measurable, by
    rw [map_toEuclideanLin_multivariateGaussian _ _ hS.posSemidef, map_zero, he]⟩

private theorem hasLaw_norm_sq_standard {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 0 < m) {X : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : HasLaw X (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) μ) :
    HasLaw (fun ω => ‖X ω‖ ^ 2) (chiSquareMeasure m) μ := by
  have : NeZero m := ⟨hm.ne'⟩
  refine HasLaw.fun_comp (Y := fun x : EuclideanSpace ℝ (Fin m) => ‖x‖ ^ 2) ?_ hX
  refine ⟨by fun_prop, ?_⟩
  rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop)
    (by fun_prop)]
  simpa only [Function.comp_def, EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_toLp,
    Finset.card_univ, Fintype.card_fin] using
    (pi_gaussianReal_map_sum_sq (ι := Fin m) Finset.univ_nonempty)

/-- **Squared lengths of independent standard Gaussian vectors.** For a nonempty finite
family of independent standard Gaussian vectors of positive dimension `m`, the sum of their
squared Euclidean norms has the chi-square law with `m` degrees of freedom per vector.

Sources: W. G. Cochran, “The distribution of quadratic forms in a normal system”,
Proc. Cambridge Philos. Soc. 30 (1934), 178–191. -/
theorem hasLaw_sum_norm_sq_standardGaussian {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 0 < m) {X : ι → Ω → EuclideanSpace ℝ (Fin m)}
    (hX : ∀ i, HasLaw (X i) (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) μ)
    (hind : iIndepFun X μ) :
    HasLaw (fun ω => ∑ i, ‖X i ω‖ ^ 2) (chiSquareMeasure (m * Fintype.card ι)) μ := by
  classical
  let Y (i : ι) (ω : Ω) := ‖X i ω‖ ^ 2
  have hY (i) : HasLaw (Y i) (chiSquareMeasure m) μ := hasLaw_norm_sq_standard hm (hX i)
  have hi : iIndepFun Y μ := hind.comp (fun _ x => ‖x‖ ^ 2) (fun _ => by fun_prop)
  have hsum (s : Finset ι) (hs : s.Nonempty) :
      HasLaw (∑ i ∈ s, Y i) (chiSquareMeasure (m * s.card)) μ := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert i s his ih =>
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simpa using hY i
      have hpos : 0 < m * s.card := Nat.mul_pos hm hne.card_pos
      have h := (hi.indepFun_finsetSum_of_notMem₀ (fun j => (hY j).aemeasurable) his).symm
      have hadd := h.hasLaw_add_gammaMeasure (a := (m : ℝ) / 2) (b := (m * s.card : ℕ) / 2)
        (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2) (hY i) (ih hne)
      rw [Finset.sum_insert his, Finset.card_insert_of_notMem his, chiSquareMeasure]
      convert hadd using 2
      push_cast
      ring
  have heq : (fun ω => ∑ i, ‖X i ω‖ ^ 2) = ∑ i, Y i := by
    funext ω
    simp [Y]
  rw [heq]
  simpa only [Finset.card_univ] using hsum Finset.univ Finset.univ_nonempty

end ProbabilityTheory
