/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.LocallyConvex.ProjectiveTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Continuous-functional evaluation of completed projective tensors

A genuine continuous functional on the left factor evaluates an original
binary tensor by scalar multiplication in the original right factor. For
every continuous seminorm p on that factor, the evaluation is bounded by the
projective seminorm using norm composed with the functional and p.

For a continuous left functional and a polynormable right-factor topology,
these bounds give the algebraic CLM. Stock fromCompletion then takes values
in that same right factor when it is Hausdorff and complete for a compatible
additive uniformity. Neither factor has a supplied vector norm or
finite-dimensional model. No tensor/function identification is an input.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped TensorProduct Topology
namespace TensorProduct.Projective
universe uK uE uF
variable {𝕜 : Type uK} [NontriviallyNormedField 𝕜]
variable {E : Type uE} [AddCommGroup E] [Module 𝕜 E]
variable {F : Type uF} [AddCommGroup F] [Module 𝕜 F]

/-- The original algebraic scalar contraction, using the stock tensor map and scalar unitor. -/
def evalLeftLinear (ℓ : E →ₗ[𝕜] 𝕜) : E ⊗[𝕜] F →ₗ[𝕜] F :=
  (TensorProduct.lid 𝕜 F).toLinearMap.comp
    (TensorProduct.map ℓ (LinearMap.id : F →ₗ[𝕜] F))

/-- Its original pure-tensor value is scalar multiplication in the original right factor. -/
theorem evalLeftLinear_tmul (ℓ : E →ₗ[𝕜] 𝕜) (e : E) (v : F) :
    evalLeftLinear ℓ (e ⊗ₜ[𝕜] v) = ℓ e • v := by
  simp only [evalLeftLinear, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply]
  change (TensorProduct.lid 𝕜 F : 𝕜 ⊗[𝕜] F → F) (ℓ e ⊗ₜ[𝕜] v) = ℓ e • v
  exact TensorProduct.lid_tmul (R := 𝕜) (M := F) v (ℓ e)

section Bound
variable [TopologicalSpace E]

/-- Every original seminorm of the algebraic evaluation has its genuine projective bound. -/
theorem evalLeft_projectiveBound (ℓ : E →L[𝕜] 𝕜) (p : Seminorm 𝕜 F)
    (z : E ⊗[𝕜] F) :
    p (evalLeftLinear ℓ.toLinearMap z) ≤
      seminorm 𝕜 E F ((normSeminorm 𝕜 𝕜).comp ℓ.toLinearMap) p z := by
  let originalModule : Module 𝕜 F := inferInstance
  let r : Seminorm 𝕜 F := p
  let q : Seminorm 𝕜 E := (normSeminorm 𝕜 𝕜).comp ℓ.toLinearMap
  let qLift : Seminorm 𝕜 (ULift.{uF} E) :=
    q.comp (ULift.moduleEquiv : ULift.{uF} E ≃ₗ[𝕜] E).toLinearMap
  let rLift : Seminorm 𝕜 (ULift.{uE} F) :=
    r.comp (ULift.moduleEquiv : ULift.{uE} F ≃ₗ[𝕜] F).toLinearMap
  let L : (⨂[𝕜] i, BinaryFactors E F i) →ₗ[𝕜] F :=
    (evalLeftLinear ℓ.toLinearMap).comp (binaryPiEquiv 𝕜 E F).symm.toLinearMap
  let factorSeminorm : ∀ i, Seminorm 𝕜 (BinaryFactors E F i) := fun
    | .inl _ => qLift
    | .inr _ => rLift
  let : ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) := fun i =>
    AddGroupSeminorm.toSeminormedAddCommGroup (factorSeminorm i).toAddGroupSeminorm
  let : ∀ i, NormedSpace 𝕜 (BinaryFactors E F i) := fun i =>
    { toModule := binaryFactorsModule 𝕜 E F i
      norm_smul_le := fun c v => (map_smul_eq_mul (factorSeminorm i) c v).le }
  let : SeminormedAddCommGroup F :=
    AddGroupSeminorm.toSeminormedAddCommGroup r.toAddGroupSeminorm
  let : NormedSpace 𝕜 F :=
    { toModule := originalModule
      norm_smul_le := fun c v => (map_smul_eq_mul r c v).le }
  let : ∀ i, TopologicalSpace (BinaryFactors E F i) := fun i =>
    (inferInstance : SeminormedAddCommGroup
      (BinaryFactors E F i)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : TopologicalSpace F :=
    (inferInstance : SeminormedAddCommGroup F).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let f : MultilinearMap (RingHom.id 𝕜) (BinaryFactors E F) F := PiTensorProduct.lift.symm L
  have hBound : ∀ m, ‖f m‖ ≤ (1 : ℝ) * ∏ i, ‖m i‖ := by
    intro m
    change r (L (PiTensorProduct.tprod 𝕜 m)) ≤ (1 : ℝ) * ∏ i, ‖m i‖
    have hpure : r (L (PiTensorProduct.tprod 𝕜 m)) =
        q ((m (.inl ())).down) * r ((m (.inr ())).down) := by
      change p (evalLeftLinear ℓ.toLinearMap
        ((binaryPiEquiv 𝕜 E F).symm (PiTensorProduct.tprod 𝕜 m))) = _
      rw [binaryPiEquiv_symm_tprod, evalLeftLinear_tmul]
      change p (ℓ ((m (.inl ())).down) • (m (.inr ())).down) =
        ‖ℓ ((m (.inl ())).down)‖ * p ((m (.inr ())).down)
      exact map_smul_eq_mul p _ _
    rw [hpure, one_mul]
    simp only [Fintype.prod_sum_type, Fintype.prod_unique]
    exact le_rfl
  let fc : ContinuousMultilinearMap 𝕜 (BinaryFactors E F) F :=
    MultilinearMap.mkContinuous f 1 hBound
  have hnorm : ‖fc‖ ≤ 1 := MultilinearMap.mkContinuous_norm_le f zero_le_one hBound
  have hlift : PiTensorProduct.lift fc.toMultilinearMap = L := by
    change PiTensorProduct.lift (PiTensorProduct.lift.symm L) = L
    exact PiTensorProduct.lift.apply_symm_apply L
  have h := PiTensorProduct.norm_eval_le_projectiveSeminorm fc (binaryPiEquiv 𝕜 E F z)
  rw [hlift] at h
  have htotal := h.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  change r (evalLeftLinear ℓ.toLinearMap z) ≤ ‖binaryPiEquiv 𝕜 E F z‖
  change r (L (binaryPiEquiv 𝕜 E F z)) ≤ (1 : ℝ) * ‖binaryPiEquiv 𝕜 E F z‖ at htotal
  have hvalue : L (binaryPiEquiv 𝕜 E F z) = evalLeftLinear ℓ.toLinearMap z := by
    exact congrArg (evalLeftLinear ℓ.toLinearMap) ((binaryPiEquiv 𝕜 E F).symm_apply_apply z)
  simpa only [hvalue, one_mul] using htotal

end Bound

section Continuous
variable [TopologicalSpace E] [TopologicalSpace F] [PolynormableSpace 𝕜 F]

/-- A continuous left functional evaluates the full projective topology
continuously in the original polynormable right-factor topology. -/
def evalLeft (ℓ : E →L[𝕜] 𝕜) :
    letI : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
    E ⊗[𝕜] F →L[𝕜] F := by
  classical
  letI : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
  refine ⟨evalLeftLinear ℓ.toLinearMap, ?_⟩
  apply WithSeminorms.continuous_of_isBounded
    (withSeminorms 𝕜 E F) (PolynormableSpace.withSeminorms 𝕜 F)
  intro p
  let q : ContinuousSeminorms 𝕜 E :=
    ⟨(normSeminorm 𝕜 𝕜).comp ℓ.toLinearMap, continuous_norm.comp ℓ.continuous⟩
  refine ⟨{(q, p)}, 1, ?_⟩
  intro z
  change p.1 (evalLeftLinear ℓ.toLinearMap z) ≤
    (1 • ({(q, p)} : Finset (SeminormPairs 𝕜 E F)).sup (family 𝕜 E F)) z
  simp only [Finset.sup_singleton, one_smul]
  change p.1 (evalLeftLinear ℓ.toLinearMap z) ≤
    seminorm 𝕜 E F ((normSeminorm 𝕜 𝕜).comp ℓ.toLinearMap) p.1 z
  exact evalLeft_projectiveBound ℓ p.1 z

/-- For a continuous left functional and a polynormable right factor, the
continuous constructor keeps the algebraic value on every original tensor. -/
theorem evalLeft_apply (ℓ : E →L[𝕜] 𝕜) (z : E ⊗[𝕜] F) :
    letI : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
    evalLeft ℓ z = evalLeftLinear ℓ.toLinearMap z := by
  let : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
  change (evalLeft ℓ).toLinearMap z = evalLeftLinear ℓ.toLinearMap z
  rfl

/-- For a continuous left functional and a polynormable right factor,
original pure tensors retain their scalar-vector values in the continuous map. -/
theorem evalLeft_tmul (ℓ : E →L[𝕜] 𝕜) (e : E) (v : F) :
    letI : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
    evalLeft ℓ (e ⊗ₜ[𝕜] v) = ℓ e • v := by
  let : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
  rw [evalLeft_apply, evalLeftLinear_tmul]
  rfl

end Continuous

section Complete
variable [TopologicalSpace E] [UniformSpace F] [IsUniformAddGroup F]
variable [PolynormableSpace 𝕜 F] [T2Space F] [CompleteSpace F]

/-- A continuous left functional evaluates the completed projective tensor
in the original polynormable right factor, assumed Hausdorff and complete
for its compatible additive uniformity. -/
def evalLeftCompletion (ℓ : E →L[𝕜] 𝕜) :
    letI : AddCommGroup (Completion 𝕜 E F) := completionAddCommGroup 𝕜 E F
    letI : Module 𝕜 (Completion 𝕜 E F) := completionModule 𝕜 E F
    Completion 𝕜 E F →L[𝕜] F := by
  letI : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
  letI : IsUniformAddGroup (E ⊗[𝕜] F) := isUniformAddGroup 𝕜 E F
  letI : ContinuousSMul 𝕜 (E ⊗[𝕜] F) := (family 𝕜 E F).moduleFilterBasis.continuousSMul
  letI : UniformContinuousConstSMul 𝕜 (E ⊗[𝕜] F) :=
    uniformContinuousConstSMul_of_continuousConstSMul 𝕜 (E ⊗[𝕜] F)
  letI : UniformContinuousConstSMul 𝕜 F :=
    uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
  letI : AddCommGroup (Completion 𝕜 E F) := completionAddCommGroup 𝕜 E F
  letI : Module 𝕜 (Completion 𝕜 E F) := completionModule 𝕜 E F
  exact (evalLeft ℓ).fromCompletion

/-- For a continuous left functional and a polynormable right factor that is
Hausdorff and complete for its compatible additive uniformity, the extension
retains the value on every original tensor included in the completion. -/
theorem evalLeftCompletion_coe (ℓ : E →L[𝕜] 𝕜) (z : E ⊗[𝕜] F) :
    letI : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
    letI : AddCommGroup (Completion 𝕜 E F) := completionAddCommGroup 𝕜 E F
    letI : Module 𝕜 (Completion 𝕜 E F) := completionModule 𝕜 E F
    evalLeftCompletion ℓ (z : Completion 𝕜 E F) = evalLeft ℓ z := by
  let : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
  let : IsUniformAddGroup (E ⊗[𝕜] F) := isUniformAddGroup 𝕜 E F
  let : ContinuousSMul 𝕜 (E ⊗[𝕜] F) := (family 𝕜 E F).moduleFilterBasis.continuousSMul
  let : UniformContinuousConstSMul 𝕜 (E ⊗[𝕜] F) :=
    uniformContinuousConstSMul_of_continuousConstSMul 𝕜 (E ⊗[𝕜] F)
  let : UniformContinuousConstSMul 𝕜 F :=
    uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
  let : AddCommGroup (Completion 𝕜 E F) := completionAddCommGroup 𝕜 E F
  let : Module 𝕜 (Completion 𝕜 E F) := completionModule 𝕜 E F
  change (evalLeft ℓ).fromCompletion (z : Completion 𝕜 E F) = _
  exact ContinuousLinearMap.fromCompletion_apply_coe _ z

/-- For a continuous left functional and a polynormable right factor that is
Hausdorff and complete for its compatible additive uniformity, every completed
pure tensor has the original scalar-vector coordinate. -/
theorem evalLeftCompletion_tmul (ℓ : E →L[𝕜] 𝕜) (e : E) (v : F) :
    letI : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
    letI : AddCommGroup (Completion 𝕜 E F) := completionAddCommGroup 𝕜 E F
    letI : Module 𝕜 (Completion 𝕜 E F) := completionModule 𝕜 E F
    evalLeftCompletion ℓ ((e ⊗ₜ[𝕜] v : E ⊗[𝕜] F) : Completion 𝕜 E F) = ℓ e • v := by
  let : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
  let : AddCommGroup (Completion 𝕜 E F) := completionAddCommGroup 𝕜 E F
  let : Module 𝕜 (Completion 𝕜 E F) := completionModule 𝕜 E F
  rw [evalLeftCompletion_coe, evalLeft_tmul]

/-- A continuous left functional taking value one at e recovers every v on
e tensor v when the original right factor is polynormable, Hausdorff and
complete for its compatible additive uniformity. -/
theorem evalLeftCompletion_one_tmul (ℓ : E →L[𝕜] 𝕜) (e : E) (h : ℓ e = 1) (v : F) :
    letI : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
    letI : AddCommGroup (Completion 𝕜 E F) := completionAddCommGroup 𝕜 E F
    letI : Module 𝕜 (Completion 𝕜 E F) := completionModule 𝕜 E F
    evalLeftCompletion ℓ ((e ⊗ₜ[𝕜] v : E ⊗[𝕜] F) : Completion 𝕜 E F) = v := by
  let : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
  let : AddCommGroup (Completion 𝕜 E F) := completionAddCommGroup 𝕜 E F
  let : Module 𝕜 (Completion 𝕜 E F) := completionModule 𝕜 E F
  rw [evalLeftCompletion_tmul, h, one_smul]

end Complete
end TensorProduct.Projective
