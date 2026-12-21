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

public import MathlibExt.Analysis.InnerProductSpace.TensorProduct.CyclicCompletion
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Completing a factor inside a Hilbert tensor

Let E,F be inner product spaces over an RCLike field 𝕜 in independent universes. Write Ê,F̂
for their completions, E⊗̂F for the completion of the inner-product tensor norm, and ι_E:E→Ê,
ι_F:F→F̂ for the canonical inclusions. The maps x⊗y↦ι_E(x)⊗y and x⊗y↦x⊗ι_F(y) extend to linear
isometric equivalences E⊗̂F≃Ê⊗̂F and E⊗̂F≃E⊗̂F̂. Zero or incomplete factors are included.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set UniformSpace
open scoped TensorProduct

namespace TensorProduct

noncomputable section

universe u𝕜 uE uF

variable {𝕜 : Type u𝕜} [RCLike 𝕜]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Isometric tensor embedding induced by left-factor completion.**

Let E,F be inner product spaces over an RCLike field 𝕜 in independent universes. Write Ê,F̂
for their completions, E⊗̂F for the completion of the inner-product tensor norm, and ι_E:E→Ê,
ι_F:F→F̂ for the canonical inclusions. The linear isometry
completionLeftTensorEmbedding:E⊗̂F→Ê⊗̂F extends x⊗y↦ι_E(x)⊗y.
-/
def completionLeftTensorEmbedding :
    Completion (E ⊗[𝕜] F) →ₗᵢ[𝕜] Completion ((Completion E) ⊗[𝕜] F) :=
  (mapIsometry (Completion.toComplₗᵢ (𝕜 := 𝕜) (E := E))
    (LinearIsometry.id : F →ₗᵢ[𝕜] F)).completion

/-- **Pure tensor value of the left-factor completion embedding.**

Let E,F be inner product spaces over an RCLike field 𝕜 in independent universes. Write Ê,F̂
for their completions, E⊗̂F for the completion of the inner-product tensor norm, and ι_E:E→Ê,
ι_F:F→F̂ for the canonical inclusions. For x∈E and y∈F,
completionLeftTensorEmbedding(x⊗y)=ι_E(x)⊗y in Ê⊗̂F.
-/
theorem completionLeftTensorEmbedding_tmul (x : E) (y : F) :
    completionLeftTensorEmbedding (𝕜 := 𝕜)
        ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) =
      (((x : Completion E) ⊗ₜ[𝕜] y : (Completion E) ⊗[𝕜] F) :
        Completion ((Completion E) ⊗[𝕜] F)) := by
  rw [completionLeftTensorEmbedding, LinearIsometry.completion_apply_coe]
  simp only [mapIsometry_apply, TensorProduct.map_tmul]
  rfl

/-- **Dense range from completed pure tensors.**

Let H,K be inner product spaces over an RCLike field 𝕜, let M be a 𝕜-module, and let
I:M→H⊗̂K be 𝕜-linear. If s⊆H and t⊆K are dense and the range of I contains every completed
pure tensor x⊗y with x∈s and y∈t, then I has dense range.
-/
private theorem denseRange_of_tmul_mem_range {H K M : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [AddCommGroup M] [Module 𝕜 M] (I : M →ₗ[𝕜] Completion (H ⊗[𝕜] K))
    (s : Set H) (t : Set K) (hs : Dense s) (ht : Dense t)
    (h : ∀ x ∈ s, ∀ y ∈ t, ((x ⊗ₜ[𝕜] y : H ⊗[𝕜] K) : Completion (H ⊗[𝕜] K)) ∈ range I) :
    DenseRange I := by
  have hP := dense_span_completed_tmul (𝕜 := 𝕜) s t (hs.mono Submodule.subset_span)
    (ht.mono Submodule.subset_span)
  have hSpan : Submodule.span 𝕜 {z | ∃ x ∈ s, ∃ y ∈ t,
      z = ((x ⊗ₜ[𝕜] y : H ⊗[𝕜] K) : Completion (H ⊗[𝕜] K))} ≤ LinearMap.range I := by
    apply Submodule.span_le.mpr
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy
  exact hP.mono hSpan

/-- **Dense range of the left-factor completion embedding.**

Let E,F be inner product spaces over an RCLike field 𝕜 in independent universes. Write Ê,F̂
for their completions, E⊗̂F for the completion of the inner-product tensor norm, and ι_E:E→Ê,
ι_F:F→F̂ for the canonical inclusions. The map completionLeftTensorEmbedding:E⊗̂F→Ê⊗̂F has
dense range in the completed tensor norm.
-/
theorem denseRange_completionLeftTensorEmbedding :
    DenseRange (completionLeftTensorEmbedding (𝕜 := 𝕜) (E := E) (F := F)) := by
  refine denseRange_of_tmul_mem_range (completionLeftTensorEmbedding (𝕜 := 𝕜)).toLinearMap
    (range ((↑) : E → Completion E)) (univ : Set F) Completion.denseRange_coe dense_univ ?_
  rintro _ ⟨a, rfl⟩ y _
  exact ⟨((a ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)), completionLeftTensorEmbedding_tmul a y⟩

/-- **An isometry with dense range out of a complete space is surjective.**

Let α be a complete emetric space, β an emetric space, and f:α→β an isometry with dense
range. Then f is surjective.
-/
private theorem surjective_of_isometry_of_denseRange {α β : Type*} [EMetricSpace α]
    [CompleteSpace α] [EMetricSpace β] {f : α → β} (hf : Isometry f) (hd : DenseRange f) :
    Function.Surjective f :=
  range_eq_univ.mp (hf.isClosedEmbedding.isClosed_range.dense_iff.mp hd)

/-- **Surjectivity of the left-factor completion embedding.**

Let E,F be inner product spaces over an RCLike field 𝕜 in independent universes. Write Ê,F̂
for their completions, E⊗̂F for the completion of the inner-product tensor norm, and ι_E:E→Ê,
ι_F:F→F̂ for the canonical inclusions. Every vector in Ê⊗̂F is the image of a vector in E⊗̂F
under completionLeftTensorEmbedding.
-/
theorem surjective_completionLeftTensorEmbedding :
    Function.Surjective (completionLeftTensorEmbedding (𝕜 := 𝕜) (E := E) (F := F)) :=
  surjective_of_isometry_of_denseRange completionLeftTensorEmbedding.isometry
    denseRange_completionLeftTensorEmbedding

/-- **Isometric equivalence after completing the left factor.**

Let E,F be inner product spaces over an RCLike field 𝕜 in independent universes. Write Ê,F̂
for their completions, E⊗̂F for the completion of the inner-product tensor norm, and ι_E:E→Ê,
ι_F:F→F̂ for the canonical inclusions. The equivalence
completionLeftTensorUnitary:E⊗̂F≃ₗᵢ[𝕜]Ê⊗̂F extends x⊗y↦ι_E(x)⊗y.
-/
def completionLeftTensorUnitary :
    Completion (E ⊗[𝕜] F) ≃ₗᵢ[𝕜] Completion ((Completion E) ⊗[𝕜] F) :=
  LinearIsometryEquiv.ofSurjective (completionLeftTensorEmbedding (𝕜 := 𝕜))
    (surjective_completionLeftTensorEmbedding (𝕜 := 𝕜))

/-- **Pure tensor value of the left-factor completion equivalence.**

Let E,F be normed inner-product spaces over an RCLike field 𝕜, and write Ê for the
completion of E. For x∈E and y∈F, the isometric equivalence from the completion of E⊗F to
the completion of Ê⊗F sends x⊗y to ι_E(x)⊗y, where ι_E is the completion inclusion.
Neither factor is required to be complete, nonzero, or finite-dimensional.
-/
@[simp]
theorem completionLeftTensorUnitary_tmul (x : E) (y : F) :
    completionLeftTensorUnitary (𝕜 := 𝕜)
        ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) =
      (((x : Completion E) ⊗ₜ[𝕜] y : (Completion E) ⊗[𝕜] F) :
        Completion ((Completion E) ⊗[𝕜] F)) := by
  simpa only [completionLeftTensorUnitary, LinearIsometryEquiv.coe_ofSurjective] using
    completionLeftTensorEmbedding_tmul (𝕜 := 𝕜) x y

/-- **Inverse pure tensor value of the left-factor completion equivalence.**

Let E,F be normed inner-product spaces over an RCLike field 𝕜, and let ι_E:E→Ê be the
completion inclusion. For x∈E and y∈F, the inverse isometric equivalence sends the
completed tensor ι_E(x)⊗y in Ê⊗F to the completed tensor x⊗y in E⊗F. This includes zero
and incomplete factors.
-/
@[simp]
theorem completionLeftTensorUnitary_symm_tmul (x : E) (y : F) :
    (completionLeftTensorUnitary (𝕜 := 𝕜)).symm
        ((((x : Completion E) ⊗ₜ[𝕜] y : (Completion E) ⊗[𝕜] F) :
          Completion ((Completion E) ⊗[𝕜] F))) =
      ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) := by
  have h := (completionLeftTensorUnitary (𝕜 := 𝕜) (E := E) (F := F)).symm_apply_apply
    ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F))
  rw [completionLeftTensorUnitary_tmul] at h
  exact h

/-- **Isometric tensor embedding induced by right-factor completion.**

Let E,F be inner product spaces over an RCLike field 𝕜 in independent universes. Write Ê,F̂
for their completions, E⊗̂F for the completion of the inner-product tensor norm, and ι_E:E→Ê,
ι_F:F→F̂ for the canonical inclusions. The linear isometry
completionRightTensorEmbedding:E⊗̂F→E⊗̂F̂ extends x⊗y↦x⊗ι_F(y).
-/
def completionRightTensorEmbedding :
    Completion (E ⊗[𝕜] F) →ₗᵢ[𝕜] Completion (E ⊗[𝕜] (Completion F)) :=
  (mapIsometry (LinearIsometry.id : E →ₗᵢ[𝕜] E)
    (Completion.toComplₗᵢ (𝕜 := 𝕜) (E := F))).completion

/-- **Pure tensor value of the right-factor completion embedding.**

Let E,F be inner product spaces over an RCLike field 𝕜 in independent universes. Write Ê,F̂
for their completions, E⊗̂F for the completion of the inner-product tensor norm, and ι_E:E→Ê,
ι_F:F→F̂ for the canonical inclusions. For x∈E and y∈F,
completionRightTensorEmbedding(x⊗y)=x⊗ι_F(y) in E⊗̂F̂.
-/
theorem completionRightTensorEmbedding_tmul (x : E) (y : F) :
    completionRightTensorEmbedding (𝕜 := 𝕜)
        ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) =
      ((x ⊗ₜ[𝕜] (y : Completion F) : E ⊗[𝕜] (Completion F)) :
        Completion (E ⊗[𝕜] (Completion F))) := by
  rw [completionRightTensorEmbedding, LinearIsometry.completion_apply_coe]
  simp only [mapIsometry_apply, TensorProduct.map_tmul]
  rfl

/-- **Dense range of the right-factor completion embedding.**

Let E,F be inner product spaces over an RCLike field 𝕜 in independent universes. Write Ê,F̂
for their completions, E⊗̂F for the completion of the inner-product tensor norm, and ι_E:E→Ê,
ι_F:F→F̂ for the canonical inclusions. The map completionRightTensorEmbedding:E⊗̂F→E⊗̂F̂ has
dense range in the completed tensor norm.
-/
theorem denseRange_completionRightTensorEmbedding :
    DenseRange (completionRightTensorEmbedding (𝕜 := 𝕜) (E := E) (F := F)) := by
  refine denseRange_of_tmul_mem_range (completionRightTensorEmbedding (𝕜 := 𝕜)).toLinearMap
    (univ : Set E) (range ((↑) : F → Completion F)) dense_univ Completion.denseRange_coe ?_
  rintro x _ _ ⟨b, rfl⟩
  exact ⟨((x ⊗ₜ[𝕜] b : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)), completionRightTensorEmbedding_tmul x b⟩

/-- **Surjectivity of the right-factor completion embedding.**

Let E,F be inner product spaces over an RCLike field 𝕜 in independent universes. Write Ê,F̂
for their completions, E⊗̂F for the completion of the inner-product tensor norm, and ι_E:E→Ê,
ι_F:F→F̂ for the canonical inclusions. Every vector in E⊗̂F̂ is the image of a vector in E⊗̂F
under completionRightTensorEmbedding.
-/
theorem surjective_completionRightTensorEmbedding :
    Function.Surjective (completionRightTensorEmbedding (𝕜 := 𝕜) (E := E) (F := F)) :=
  surjective_of_isometry_of_denseRange completionRightTensorEmbedding.isometry
    denseRange_completionRightTensorEmbedding

/-- **Isometric equivalence after completing the right factor.**

Let E,F be inner product spaces over an RCLike field 𝕜 in independent universes. Write Ê,F̂
for their completions, E⊗̂F for the completion of the inner-product tensor norm, and ι_E:E→Ê,
ι_F:F→F̂ for the canonical inclusions. The equivalence
completionRightTensorUnitary:E⊗̂F≃ₗᵢ[𝕜]E⊗̂F̂ extends x⊗y↦x⊗ι_F(y).
-/
def completionRightTensorUnitary :
    Completion (E ⊗[𝕜] F) ≃ₗᵢ[𝕜] Completion (E ⊗[𝕜] (Completion F)) :=
  LinearIsometryEquiv.ofSurjective (completionRightTensorEmbedding (𝕜 := 𝕜))
    (surjective_completionRightTensorEmbedding (𝕜 := 𝕜))

/-- **Pure tensor value of the right-factor completion equivalence.**

Let E,F be normed inner-product spaces over an RCLike field 𝕜, and write F̂ for the
completion of F. For x∈E and y∈F, the isometric equivalence from the completion of E⊗F to
the completion of E⊗F̂ sends x⊗y to x⊗ι_F(y), where ι_F is the completion inclusion.
Neither factor is required to be complete, nonzero, or finite-dimensional.
-/
@[simp]
theorem completionRightTensorUnitary_tmul (x : E) (y : F) :
    completionRightTensorUnitary (𝕜 := 𝕜)
        ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) =
      ((x ⊗ₜ[𝕜] (y : Completion F) : E ⊗[𝕜] (Completion F)) :
        Completion (E ⊗[𝕜] (Completion F))) := by
  simpa only [completionRightTensorUnitary, LinearIsometryEquiv.coe_ofSurjective] using
    completionRightTensorEmbedding_tmul (𝕜 := 𝕜) x y

/-- **Inverse pure tensor value of the right-factor completion equivalence.**

Let E,F be normed inner-product spaces over an RCLike field 𝕜, and let ι_F:F→F̂ be the
completion inclusion. For x∈E and y∈F, the inverse isometric equivalence sends the
completed tensor x⊗ι_F(y) in E⊗F̂ to the completed tensor x⊗y in E⊗F. This includes zero
and incomplete factors.
-/
@[simp]
theorem completionRightTensorUnitary_symm_tmul (x : E) (y : F) :
    (completionRightTensorUnitary (𝕜 := 𝕜)).symm
        (((x ⊗ₜ[𝕜] (y : Completion F) : E ⊗[𝕜] (Completion F)) :
          Completion (E ⊗[𝕜] (Completion F)))) =
      ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) := by
  have h := (completionRightTensorUnitary (𝕜 := 𝕜) (E := E) (F := F)).symm_apply_apply
    ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F))
  rw [completionRightTensorUnitary_tmul] at h
  exact h

end

end TensorProduct
