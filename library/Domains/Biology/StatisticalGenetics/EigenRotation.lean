/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MixedModel

/-!
# Eigen-rotation of genomic kernel models

The columns of `Q = U D` generate the genetic effect, while `Rᵀ` recovers its reduced
coordinates. Recovery only uses the positive eigenvalues, so it also applies to singular
training kernels. In these coordinates the normal equations are diagonal.

## References

* [A. Xavier, D. Runcie and D. Habier, *Megavariate methods capture complex
  genotype-by-environment interactions* (Efficient parameterizations,
  equations (20)–(30))][xavier2025megavariate].
-/

open Matrix MeasureTheory ProbabilityTheory WithLp
open MathlibExt.Biology.StatisticalGenetics.MixedModel
open MetaMathlibExt

namespace WantedExt.Biology.EigenRotationWanted

section

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → EuclideanSpace ℝ r} {S : Matrix r r ℝ}

-- Push a centered law through a design matrix, allowing singular covariance.
private theorem linearImageLaw (hX : Measurable X) (hS : S.PosSemidef)
    (hlaw : P.map X = multivariateGaussian 0 S) (M : Matrix n r ℝ) :
    P.map (fun ω => toEuclideanLin M (X ω)) = multivariateGaussian 0 (M * S * Mᵀ) := by
  change P.map (toEuclideanLin M ∘ X) = _
  rw [← Measure.map_map (continuous_toEuclideanLin M).measurable hX, hlaw,
    map_toEuclideanLin_multivariateGaussian _ _ hS, map_zero]

-- Read the covariance on the original probability space, not just under the image law.
private theorem coordCov (hX : Measurable X) (hS : S.PosSemidef)
    (hlaw : P.map X = multivariateGaussian 0 S) (i j : r) :
    cov[fun ω => (X ω).ofLp i, fun ω => (X ω).ofLp j; P] = S i j := by
  have projMeas (k : r) : Measurable (fun x : EuclideanSpace ℝ r => x.ofLp k) :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ r →L[ℝ] ℝ).measurable
  rw [← covariance_map_fun (projMeas i).aestronglyMeasurable
    (projMeas j).aestronglyMeasurable hX.aemeasurable, hlaw]
  exact covariance_eval_multivariateGaussian hS i j

-- For a jointly Gaussian vector, vanishing off-diagonal covariances suffice.
private theorem indepCoords (hX : Measurable X) (hS : S.PosSemidef)
    (hlaw : P.map X = multivariateGaussian 0 S) (off : ∀ i j, i ≠ j → S i j = 0) :
    iIndepFun (fun i ω => (X ω).ofLp i) P := by
  have hG : HasGaussianLaw X P := ⟨hX.aemeasurable, by rw [hlaw]; infer_instance⟩
  apply HasGaussianLaw.iIndepFun_of_covariance_eq_zero
    (hG.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : r => ℝ)))
  exact fun i j hij => (coordCov hX hS hlaw i j).trans (off i j hij)

-- Rectangular factors: QᵀR is the identity only on the retained coordinates.
omit [DecidableEq n] in
private theorem factorProducts (U : Matrix n r ℝ) (d : r → ℝ)
    (hU : Uᵀ * U = 1) (hd : ∀ i, 0 < d i) :
    let D := diagonal d
    let Q := U * D
    let R := U * diagonal (fun i => (d i)⁻¹)
    Q * Qᵀ = U * diagonal (fun i => d i ^ 2) * Uᵀ ∧
      Qᵀ * R = 1 ∧ Qᵀ * Q = diagonal (fun i => d i ^ 2) := by
  dsimp only
  have gram (v : r → ℝ) : (U * diagonal d)ᵀ * (U * diagonal v) =
      diagonal d * (Uᵀ * U) * diagonal v := by simp [transpose_mul, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal d), diagonal_mul_diagonal]
    simp only [sq]
  · rw [gram, hU, Matrix.mul_one, diagonal_mul_diagonal]
    simp [fun i => (hd i).ne']
  · rw [gram, hU, Matrix.mul_one, diagonal_mul_diagonal]
    simp only [sq]

-- Multiplying the BLUP gain by the penalized Gram matrix gives the normal-equation RHS.
private theorem normalMatrix_mul_gain (Q : Matrix n r ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    let G : Matrix r r ℝ := s • 1
    let E : Matrix n n ℝ := u • 1
    (Qᵀ * Q + (u / s) • 1) * (G * Qᵀ * (phenCov Q G E)⁻¹) = Qᵀ := by
  intro G E
  let V := phenCov Q G E
  have hV := posDef_phenCov (Z := Q) (PosDef.one.smul hs) (PosDef.one.smul hu)
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det _).mp hV.isUnit
  have hpush : (Qᵀ * Q + (u / s) • 1) * (G * Qᵀ) = Qᵀ * V := by
    simp [V, phenCov, G, E, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc, smul_smul, mul_comm s (u / s), hs.ne']
  rw [← Matrix.mul_assoc, hpush, Matrix.mul_assoc, Matrix.mul_nonsing_inv V hdet, Matrix.mul_one]

-- Each row sees only its own coordinate; uniqueness identifies this solution with the gain.
private theorem diagonalSolver (Q : Matrix n r ℝ) (d : r → ℝ)
    (hgram : Qᵀ * Q = diagonal (fun i => d i ^ 2)) {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (w : EuclideanSpace ℝ n) :
    let A := Qᵀ * Q + (u / s) • (1 : Matrix r r ℝ)
    let b := (toEuclideanLin Qᵀ w).ofLp
    let z := fun i => b i / (d i ^ 2 + u / s)
    A = diagonal (fun i => d i ^ 2 + u / s) ∧
      (∀ (a : r → ℝ) i, (A *ᵥ Function.update a i (z i)) i = b i) ∧ A *ᵥ z = b ∧
      (∀ a : r → ℝ, A *ᵥ a = b ↔ a = z) ∧
      z = (toEuclideanLin ((s • (1 : Matrix r r ℝ)) * Qᵀ *
        (phenCov Q (s • 1) (u • 1))⁻¹) w).ofLp := by
  intro A b z
  have hA : A = diagonal (fun i => d i ^ 2 + u / s) := by
    dsimp only [A]
    rw [hgram, ← diagonal_one, ← diagonal_smul, diagonal_add]
    simp
  have hpos (i : r) : 0 < d i ^ 2 + u / s := add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos hu hs)
  have hrow (i : r) : (d i ^ 2 + u / s) * z i = b i := by
    rw [mul_comm, div_mul_cancel₀ _ (hpos i).ne']
  have hsol : A *ᵥ z = b := funext fun i => by rw [hA, mulVec_diagonal, hrow]
  have hiff (a : r → ℝ) : A *ᵥ a = b ↔ a = z := by
    refine ⟨fun ha => funext fun i => (eq_div_iff (hpos i).ne').2 ?_, fun h => h ▸ hsol⟩
    simpa only [hA, mulVec_diagonal, mul_comm (a i)] using congrFun ha i
  refine ⟨hA, fun a i => ?_, hsol, hiff, ((hiff _).1 ?_).symm⟩
  · rw [hA, mulVec_diagonal, Function.update_self, hrow]
  · change A *ᵥ (_ *ᵥ w.ofLp) = Qᵀ *ᵥ w.ofLp
    rw [mulVec_mulVec, normalMatrix_mul_gain Q hs hu]

-- A linear prediction can be made before or after taking the conditional mean.
omit [DecidableEq n] in
private theorem conditionalImage {m : MeasurableSpace Ω} {f : Ω → EuclideanSpace ℝ r}
    (hX : Integrable X P) (h : P[X | m] =ᵐ[P] f) (M : Matrix n r ℝ) :
    P[(fun ω => toEuclideanLin M (X ω)) | m] =ᵐ[P] fun ω => toEuclideanLin M (f ω) := by
  let L := (toEuclideanLin M).toContinuousLinearMap
  exact (L.comp_condExp_comm (m := m) hX).symm.trans (h.fun_comp L)

end

-- The published statement retains `[DecidableEq t]` for the prediction index.
set_option linter.unusedDecidableInType false in
/-- **Eigen-rotation of genomic kernel models.** For a positive semidefinite training kernel
`K = U D² Uᵀ`, with orthonormal columns of `U` and positive diagonal entries of `D`, put
`Q = U D` and `R = U D⁻¹`. Independent isotropic Gaussian effects `α` give genetic effects
`Q α` with law `N(0, σg² K)`, and every genetic effect with that law is recovered almost surely
from `Rᵀ g`. The response law is preserved, the number of effects is at most the training-set
size, and for `K = Z Zᵀ` the representative marker effects are `Zᵀ R α`.

The random-effect normal equations support coordinate-wise Gauss–Seidel updates with the fixed
intercept held constant. Positive genetic and residual variances are required only for the
solver and conditional-expectation refinements; the latter is the reduced-model specialization
of `condExp_mixedModel`. Prediction uses `C R α̂` for cross-kernel `C`, agrees with training
prediction, and equals `C K⁻¹ Q α̂` when `K` is nonsingular.

Writing `θ = D α` gives independent Gaussian eigenvector effects with variances `σg² dᵢ²`.
The square-orthogonal specialization additionally assumes `U Uᵀ = I`; it preserves isotropic
residual covariance after premultiplication by `Uᵀ`. The finite index sets, measurable random
vectors, probability measure, and independence of effects and residuals make the source's
Gaussian mixed model explicit. Zero eigenvalues are omitted, without requiring `K` invertible.

Source: A. Xavier, D. E. Runcie and D. Habier, *Megavariate methods capture complex
genotype-by-environment interactions*, Genetics (2024), Efficient parameterizations,
equations (20)–(30), https://doi.org/10.1093/genetics/iyae179. -/
public theorem eigenRotation
    {n r t : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype t] [DecidableEq t]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Matrix n n ℝ) (hK : K.PosSemidef)
    (U : Matrix n r ℝ) (d : r → ℝ) (hU : Uᵀ * U = 1) (hd : ∀ i, 0 < d i)
    (hdecomp : K = U * diagonal (fun i => d i ^ 2) * Uᵀ)
    (σg2 σe2 μ : ℝ) (hσg : 0 ≤ σg2) (hσe : 0 ≤ σe2)
    (α : Ω → EuclideanSpace ℝ r) (e : Ω → EuclideanSpace ℝ n)
    (hα : Measurable α) (he : Measurable e) (hind : IndepFun α e P)
    (hαlaw : P.map α = multivariateGaussian 0 (σg2 • (1 : Matrix r r ℝ)))
    (helaw : P.map e = multivariateGaussian 0 (σe2 • (1 : Matrix n n ℝ)))
    (C : Matrix t n ℝ) :
    let D := diagonal d
    let Q := U * D
    let R := U * diagonal (fun i => (d i)⁻¹)
    let mean : EuclideanSpace ℝ n := toLp 2 (fun _ => μ)
    let g := fun ω => toEuclideanLin Q (α ω)
    let y := fun ω => mean + g ω + e ω
    let θ := fun ω => toEuclideanLin D (α ω)
    let Qps := C * R
    let gPS := fun a : EuclideanSpace ℝ r => toEuclideanLin Qps a
    K = Q * Qᵀ ∧
    K * R = Q ∧
    Fintype.card r ≤ Fintype.card n ∧
    P.map g = multivariateGaussian 0 (σg2 • K) ∧
    IndepFun g e P ∧
    (∀ i j, cov[fun ω => (g ω).ofLp i, fun ω => (g ω).ofLp j; P] = σg2 * K i j) ∧
    iIndepFun (fun i ω => (α ω).ofLp i) P ∧
    P.map y = multivariateGaussian mean (σg2 • K + σe2 • (1 : Matrix n n ℝ)) ∧
    (∀ (g₀ : Ω → EuclideanSpace ℝ n), Measurable g₀ →
      IndepFun g₀ e P → P.map g₀ = multivariateGaussian 0 (σg2 • K) →
      let α₀ := fun ω => toEuclideanLin Rᵀ (g₀ ω)
      P.map α₀ = multivariateGaussian 0 (σg2 • (1 : Matrix r r ℝ)) ∧
      iIndepFun (fun i ω => (α₀ ω).ofLp i) P ∧
      IndepFun α₀ e P ∧
      (∀ᵐ ω ∂P, toEuclideanLin Q (α₀ ω) = g₀ ω) ∧
      P.map (fun ω => mean + g₀ ω + e ω) = P.map y) ∧
    (∀ (p : ℕ) (Z : Matrix n (Fin p) ℝ), K = Z * Zᵀ →
      (Fintype.card n < p → Fintype.card r < p) ∧
      ∀ a : EuclideanSpace ℝ r,
        toEuclideanLin Z (toEuclideanLin (Zᵀ * R) a) = toEuclideanLin Q a) ∧
    (∀ a : EuclideanSpace ℝ r,
      toEuclideanLin K (toEuclideanLin R a) = toEuclideanLin Q a) ∧
    (IsUnit K.det → ∀ a : EuclideanSpace ℝ r,
      gPS a = toEuclideanLin (C * K⁻¹) (toEuclideanLin Q a)) ∧
    (0 < σg2 → 0 < σe2 →
      let G : Matrix r r ℝ := σg2 • 1
      let E : Matrix n n ℝ := σe2 • 1
      let H := G * Qᵀ * (phenCov Q G E)⁻¹
      P[α | MeasurableSpace.comap y inferInstance] =ᵐ[P]
        (fun ω => toEuclideanLin H (y ω - mean)) ∧
      P[g | MeasurableSpace.comap y inferInstance] =ᵐ[P]
        (fun ω => toEuclideanLin Q (toEuclideanLin H (y ω - mean))) ∧
      P[(fun ω => gPS (α ω)) | MeasurableSpace.comap y inferInstance] =ᵐ[P]
        (fun ω => gPS (toEuclideanLin H (y ω - mean)))) ∧
    (0 < σg2 → 0 < σe2 → ∀ v : EuclideanSpace ℝ n,
      let A := Qᵀ * Q + (σe2 / σg2) • (1 : Matrix r r ℝ)
      let b := (toEuclideanLin Qᵀ (v - mean)).ofLp
      let aStar := fun i => b i / (d i ^ 2 + σe2 / σg2)
      A = diagonal (fun i => d i ^ 2 + σe2 / σg2) ∧
      (∀ (a : r → ℝ) (i : r), (A *ᵥ Function.update a i (aStar i)) i = b i) ∧
      A *ᵥ aStar = b ∧
      (∀ a : r → ℝ, A *ᵥ a = b ↔ a = aStar) ∧
      aStar = (toEuclideanLin
        ((σg2 • (1 : Matrix r r ℝ)) * Qᵀ *
          (phenCov Q (σg2 • 1) (σe2 • (1 : Matrix n n ℝ)))⁻¹) (v - mean)).ofLp) ∧
    P.map θ = multivariateGaussian 0 (σg2 • diagonal (fun i => d i ^ 2)) ∧
    iIndepFun (fun i ω => (θ ω).ofLp i) P ∧
    (∀ i, Var[fun ω => (θ ω).ofLp i; P] = σg2 * d i ^ 2) ∧
    (∀ ω, y ω = mean + toEuclideanLin U (θ ω) + e ω) ∧
    (U * Uᵀ = 1 →
      (∀ ω, toEuclideanLin Uᵀ (y ω) =
        toEuclideanLin Uᵀ mean + θ ω + toEuclideanLin Uᵀ (e ω)) ∧
      P.map (fun ω => toEuclideanLin Uᵀ (e ω)) =
        multivariateGaussian 0 (σe2 • (1 : Matrix r r ℝ)) ∧
      (∀ i j, cov[fun ω => (toEuclideanLin Uᵀ (e ω)).ofLp i,
        fun ω => (toEuclideanLin Uᵀ (e ω)).ofLp j; P] =
          (σe2 • (1 : Matrix r r ℝ)) i j) ∧
      IndepFun θ (fun ω => toEuclideanLin Uᵀ (e ω)) P) := by
  intro D Q R mean g y θ Qps gPS
  obtain ⟨hfactor, hdual, hgram⟩ := factorProducts U d hU hd
  have hQQ : K = Q * Qᵀ := hdecomp.trans hfactor.symm
  have hQR : Qᵀ * R = 1 := hdual
  have hRQ : Rᵀ * Q = 1 := by simpa using congrArg Matrix.transpose hQR
  have hKR : K * R = Q := by rw [hQQ, Matrix.mul_assoc, hQR, Matrix.mul_one]
  have hcard : Fintype.card r ≤ Fintype.card n := by
    simpa only [hU, rank_one] using (rank_mul_le_left Uᵀ U).trans Uᵀ.rank_le_card_width
  have hG : (σg2 • (1 : Matrix r r ℝ)).PosSemidef := PosSemidef.one.smul hσg
  have hE : (σe2 • (1 : Matrix n n ℝ)).PosSemidef := PosSemidef.one.smul hσe
  have hK' := hK.smul hσg
  have hiso {X : Ω → EuclideanSpace ℝ r} (hm : Measurable X)
      (hl : P.map X = multivariateGaussian 0 (σg2 • (1 : Matrix r r ℝ))) :
      iIndepFun (fun i ω => (X ω).ofLp i) P :=
    indepCoords hm hG hl (fun i j hij => by simp [hij])
  have hgm : Measurable g := (continuous_toEuclideanLin Q).measurable.comp hα
  have hgl : P.map g = multivariateGaussian 0 (σg2 • K) := by
    simpa only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← hQQ] using
      linearImageLaw hα hG hαlaw Q
  have hgi : IndepFun g e P := hind.comp (continuous_toEuclideanLin Q).measurable measurable_id
  have response {z : Ω → EuclideanSpace ℝ n} (hm : Measurable z) (hi : IndepFun z e P)
      (hl : P.map z = multivariateGaussian 0 (σg2 • K)) :
      P.map (fun ω => mean + z ω + e ω) = multivariateGaussian mean (σg2 • K + σe2 • 1) := by
    simpa [toEuclideanLin_one_apply, phenCov] using map_mixedModel_response z e hm he hi
      1 mean 1 _ _ hK' hE hl helaw
  have hyl := response hgm hgi hgl
  have hθm : Measurable θ := (continuous_toEuclideanLin D).measurable.comp hα
  have hθl : P.map θ = multivariateGaussian 0 (σg2 • diagonal (fun i => d i ^ 2)) := by
    simpa [D, Matrix.mul_smul, Matrix.smul_mul, diagonal_mul_diagonal, sq] using
      linearImageLaw hα hG hαlaw D
  have hθS : (σg2 • diagonal (fun i => d i ^ 2)).PosSemidef :=
    (PosSemidef.diagonal (fun i => sq_nonneg (d i))).smul hσg
  have hrot (ω) : y ω = mean + toEuclideanLin U (θ ω) + e ω := by
    simp only [y, g, Q, θ, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  refine ⟨hQQ, hKR, hcard, hgl, hgi, coordCov hgm hK' hgl, hiso hα hαlaw, hyl,
    ?_, ?_, ?_, ?_, ?_, fun hs hu v => diagonalSolver Q d hgram hs hu (v - mean), hθl,
    indepCoords hθm hθS hθl (fun i j hij => by simp [diagonal_apply_ne _ hij]), ?_, hrot, ?_⟩
  · intro g₀ hm hi hl α₀
    have hRm := (continuous_toEuclideanLin Rᵀ).measurable
    have h₀ : P.map α₀ = multivariateGaussian 0 (σg2 • (1 : Matrix r r ℝ)) := by
      simpa only [transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        hKR, hRQ] using linearImageLaw hm hK' hl Rᵀ
    refine ⟨h₀, hiso (hRm.comp hm) h₀, hi.comp hRm measurable_id, ?_,
      (response hm hi hl).trans hyl.symm⟩
    -- The projection fixes Qα pointwise. The same measurable event has full measure for g₀.
    have same : IdentDistrib g g₀ P P := ⟨hgm.aemeasurable, hm.aemeasurable, hgl.trans hl.symm⟩
    apply same.ae_snd (p := fun x => toEuclideanLin Q (toEuclideanLin Rᵀ x) = x)
      (measurableSet_eq_fun ((continuous_toEuclideanLin Q).measurable.comp hRm) measurable_id)
    exact Filter.Eventually.of_forall fun ω => by
      simp only [g, toEuclideanLin, toLpLin_apply, mulVec_mulVec, hRQ, one_mulVec]
  · intro p Z hZ
    refine ⟨fun h => hcard.trans_lt h, fun a => ?_⟩
    have hZR : Z * (Zᵀ * R) = Q := by rw [← Matrix.mul_assoc, ← hZ, hKR]
    simp only [toEuclideanLin, toLpLin_apply, mulVec_mulVec, hZR]
  · intro a
    simp only [toEuclideanLin, toLpLin_apply, mulVec_mulVec, hKR]
  · intro hu a
    have hR : R = K⁻¹ * Q := by rw [← hKR, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    -- Pull each prediction contrast back to the reduced coordinates.
    change toEuclideanLin (C * R) a = _
    apply ext_inner_right ℝ
    intro b
    simp only [inner_toEuclideanLin]
    simp only [hR, transpose_mul, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  · intro hs hu G E H
    have hc : P[α | MeasurableSpace.comap y inferInstance] =ᵐ[P]
        fun ω => toEuclideanLin H (y ω - mean) := by
      simpa [y, g, H, G, E, toEuclideanLin_one_apply, add_assoc] using
        condExp_mixedModel hα he hind (PosDef.one.smul hs) (PosDef.one.smul hu)
          hαlaw helaw 1 Q mean
    have hGauss : HasGaussianLaw α P := ⟨hα.aemeasurable, by rw [hαlaw]; infer_instance⟩
    exact ⟨hc, conditionalImage hGauss.integrable hc Q, conditionalImage hGauss.integrable hc Qps⟩
  · intro i
    have hm : Measurable (fun ω => (θ ω).ofLp i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ r →L[ℝ] ℝ).measurable.comp hθm
    rw [← covariance_self hm.aemeasurable, coordCov hθm hθS hθl]
    simp
  · intro _
    have hUm := (continuous_toEuclideanLin Uᵀ).measurable
    have hl : P.map (fun ω => toEuclideanLin Uᵀ (e ω)) =
        multivariateGaussian 0 (σe2 • (1 : Matrix r r ℝ)) := by
      simpa only [transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU] using
        linearImageLaw he hE helaw Uᵀ
    refine ⟨fun ω => ?_, hl, coordCov (hUm.comp he) (PosSemidef.one.smul hσe) hl,
      hind.comp (continuous_toEuclideanLin D).measurable hUm⟩
    rw [hrot, map_add, map_add]
    simp only [toEuclideanLin, toLpLin_apply, mulVec_mulVec, hU, one_mulVec, toLp_ofLp]

end WantedExt.Biology.EigenRotationWanted
