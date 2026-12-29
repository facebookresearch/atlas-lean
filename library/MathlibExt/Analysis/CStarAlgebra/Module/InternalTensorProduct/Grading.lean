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

public import MathlibExt.Analysis.CStarAlgebra.Grading.Module.Transport
public import MathlibExt.Analysis.CStarAlgebra.Module.InternalTensorProduct.Semilinear
public import
  MathlibExt.Analysis.CStarAlgebra.Module.InternalTensorProduct.ModelComparison.Completion

/-!
# Gradings on completed internal tensors

The factor grading generators specialize the coefficient-changing equivalence
of the actual balanced tensor, radical quotient and completion. Its original
inner covariance and isometry provide the generator on that same completed
module. Two evaluations on the dense pure span prove involutivity.

Any existing internal-tensor model, with the same metric and coefficient
action, carries the corresponding grading. It is built on the model itself, by
dense extension of the algebraic tensor of the factor generators along the
model map, so no star-compatible order on the first coefficient algebra is
needed. When both orders are star-compatible it agrees with the transport of
the completed grading along the constructed unitary comparison. The
pure-generator characteristic is unsigned in both cases.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped RightActions TensorProduct

namespace CStarModule.InternalTensorProduct.Grading

universe uB₁ uB₂ uE₁ uE₂ uX

variable {B₁ : Type uB₁} [NonUnitalCStarAlgebra B₁]
  [PartialOrder B₁ᵐᵒᵖ]
variable {B₂ : Type uB₂} [NonUnitalCStarAlgebra B₂]
  [PartialOrder B₂ᵐᵒᵖ] [StarOrderedRing B₂ᵐᵒᵖ]
variable {E₁ : Type uE₁} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [SMul B₁ᵐᵒᵖ E₁] [CStarModule B₁ᵐᵒᵖ E₁] [CompleteSpace E₁]
variable {E₂ : Type uE₂} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [SMul B₂ᵐᵒᵖ E₂] [CStarModule B₂ᵐᵒᵖ E₂] [CompleteSpace E₂]
variable {γ₁ : CStarGrading B₁} {γ₂ : CStarGrading B₂}

section Completed

variable [StarOrderedRing B₁ᵐᵒᵖ]

/--
Let B₁ and B₂ be possibly nonunital complex C*-algebras with star-compatible partial orders on
their opposite algebras. Let E₁ and E₂ be complete normed right inner-product modules over B₁
and B₂, respectively, with compatible complex normed-space structures. Let φ be a nonunital
complex star representation of B₁ by adjointable endomorphisms of E₂. Suppose B₁ and B₂ have
involutive C*-algebra gradings γ₁ and γ₂, the modules have compatible gradings δ₁ and δ₂, and φ
is equivariant from γ₁ to the induced operator grading on E₂.

The completed internal tensor carries a compatible module grading whose generator acts on pure
vectors by pure(x,y) ↦ pure(δ₁(x),δ₂(y)).
-/
def completedGrading
    (δ₁ : CStarModuleGrading γ₁ E₁) (δ₂ : CStarModuleGrading γ₂ E₂)
    (φ : CStarGrading.Hom γ₁ δ₂.operatorGrading) :
    letI : NormedAddCommGroup
        (RadicalTensor (E₁ := E₁) φ.toNonUnitalStarAlgHom) :=
      radicalTensorNormedAddCommGroup φ.toNonUnitalStarAlgHom;
    letI : NormedSpace ℂ
        (RadicalTensor (E₁ := E₁) φ.toNonUnitalStarAlgHom) :=
      radicalTensorNormedSpace φ.toNonUnitalStarAlgHom;
    letI : SMul B₂ᵐᵒᵖ
        (RadicalTensor (E₁ := E₁) φ.toNonUnitalStarAlgHom) :=
      radicalRightAction φ.toNonUnitalStarAlgHom;
    letI : CStarModule B₂ᵐᵒᵖ
        (CompletedTensor (E₁ := E₁) φ.toNonUnitalStarAlgHom) :=
      completedCStarModule φ.toNonUnitalStarAlgHom;
    CStarModuleGrading γ₂
      (CompletedTensor (E₁ := E₁) φ.toNonUnitalStarAlgHom) := by
  let ψ := φ.toNonUnitalStarAlgHom
  letI : NormedAddCommGroup (RadicalTensor (E₁ := E₁) ψ) :=
    radicalTensorNormedAddCommGroup ψ
  letI : NormedSpace ℂ (RadicalTensor (E₁ := E₁) ψ) :=
    radicalTensorNormedSpace ψ
  letI : SMul B₂ᵐᵒᵖ (RadicalTensor (E₁ := E₁) ψ) := radicalRightAction ψ
  letI : CStarModule B₂ᵐᵒᵖ (CompletedTensor (E₁ := E₁) ψ) :=
    completedCStarModule ψ
  have hφ : ∀ (b : B₁) (y : E₂),
      δ₂.generator (ψ b y) = ψ (γ₁.generatorAut b) (δ₂.generator y) := by
    intro b y
    have he := CStarGrading.Hom.equivariant φ 1 b
    change ψ (γ₁.generatorAut b) = δ₂.operatorGrading.generatorAut (ψ b) at he
    have hy := congrArg
      (fun T : CStarModule.AdjointableOperator.End B₂ E₂ =>
        T (δ₂.generator y)) he
    rw [CStarModuleGrading.operatorGrading_generatorAut,
      CStarModuleGrading.operatorGenerator_apply, δ₂.generator_involutive] at hy
    exact hy.symm
  let T := CompletedTensor (E₁ := E₁) ψ
  let U : T ≃ₗᵢ[ℂ] T := completedSemilinearEquiv
    ψ ψ γ₁.generatorAut γ₂.generatorAut
    δ₁.generator.toLinearEquiv δ₂.generator.toLinearEquiv
    δ₁.generator_rightInner δ₂.generator_rightInner hφ
  have hUPure (x : E₁) (y : E₂) :
      U (completedPure ψ x y) =
        completedPure ψ (δ₁.generator x) (δ₂.generator y) := by
    exact completedSemilinearEquiv_pure
      ψ ψ γ₁.generatorAut γ₂.generatorAut
      δ₁.generator.toLinearEquiv δ₂.generator.toLinearEquiv
      δ₁.generator_rightInner δ₂.generator_rightInner hφ x y
  have hUSquare :
      U.toLinearIsometry.toContinuousLinearMap.comp
          U.toLinearIsometry.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ T := by
    apply ContinuousLinearMap.ext_on (completedPure_dense_span ψ)
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change U (U (completedPure ψ x y)) = completedPure ψ x y
    rw [hUPure, hUPure, δ₁.generator_involutive, δ₂.generator_involutive]
  have hUInvolutive : Function.Involutive U := by
    intro z
    have hz := congrArg (fun L : T →L[ℂ] T => L z) hUSquare
    change U (U z) = z at hz
    exact hz
  exact
    { generator := U.toContinuousLinearEquiv
      generator_involutive := hUInvolutive
      generator_right_smul := completedSemilinearEquiv_right_smul
        ψ ψ γ₁.generatorAut γ₂.generatorAut
        δ₁.generator.toLinearEquiv δ₂.generator.toLinearEquiv
        δ₁.generator_rightInner δ₂.generator_rightInner hφ
      generator_rightInner := completedSemilinearEquiv_rightInner
        ψ ψ γ₁.generatorAut γ₂.generatorAut
        δ₁.generator.toLinearEquiv δ₂.generator.toLinearEquiv
        δ₁.generator_rightInner δ₂.generator_rightInner hφ }

/--
Let B₁ and B₂ be possibly nonunital complex C*-algebras with star-compatible partial orders on
their opposite algebras. Let E₁ and E₂ be complete normed right inner-product modules over B₁
and B₂, respectively, with compatible complex normed-space structures. Let φ be a nonunital
complex star representation of B₁ by adjointable endomorphisms of E₂. Suppose B₁ and B₂ have
involutive C*-algebra gradings γ₁ and γ₂, the modules have compatible gradings δ₁ and δ₂, and φ
is equivariant from γ₁ to the induced operator grading on E₂.

The generator of the completed grading sends completedPure(x,y) to completedPure(δ₁(x),δ₂(y)).
-/
@[simp]
theorem completedGrading_generator_pure
    (δ₁ : CStarModuleGrading γ₁ E₁) (δ₂ : CStarModuleGrading γ₂ E₂)
    (φ : CStarGrading.Hom γ₁ δ₂.operatorGrading) (x : E₁) (y : E₂) :
    letI : NormedAddCommGroup
        (RadicalTensor (E₁ := E₁) φ.toNonUnitalStarAlgHom) :=
      radicalTensorNormedAddCommGroup φ.toNonUnitalStarAlgHom;
    letI : NormedSpace ℂ
        (RadicalTensor (E₁ := E₁) φ.toNonUnitalStarAlgHom) :=
      radicalTensorNormedSpace φ.toNonUnitalStarAlgHom;
    letI : SMul B₂ᵐᵒᵖ
        (RadicalTensor (E₁ := E₁) φ.toNonUnitalStarAlgHom) :=
      radicalRightAction φ.toNonUnitalStarAlgHom;
    letI : CStarModule B₂ᵐᵒᵖ
        (CompletedTensor (E₁ := E₁) φ.toNonUnitalStarAlgHom) :=
      completedCStarModule φ.toNonUnitalStarAlgHom;
    (completedGrading δ₁ δ₂ φ).generator
        (completedPure φ.toNonUnitalStarAlgHom x y) =
      completedPure φ.toNonUnitalStarAlgHom
        (δ₁.generator x) (δ₂.generator y) := by
  let ψ := φ.toNonUnitalStarAlgHom
  let : NormedAddCommGroup (RadicalTensor (E₁ := E₁) ψ) :=
    radicalTensorNormedAddCommGroup ψ
  let : NormedSpace ℂ (RadicalTensor (E₁ := E₁) ψ) :=
    radicalTensorNormedSpace ψ
  let : SMul B₂ᵐᵒᵖ (RadicalTensor (E₁ := E₁) ψ) := radicalRightAction ψ
  let : CStarModule B₂ᵐᵒᵖ (CompletedTensor (E₁ := E₁) ψ) :=
    completedCStarModule ψ
  have hφ : ∀ (b : B₁) (y : E₂),
      δ₂.generator (ψ b y) = ψ (γ₁.generatorAut b) (δ₂.generator y) := by
    intro b y
    have he := CStarGrading.Hom.equivariant φ 1 b
    change ψ (γ₁.generatorAut b) = δ₂.operatorGrading.generatorAut (ψ b) at he
    have hy := congrArg
      (fun T : CStarModule.AdjointableOperator.End B₂ E₂ =>
        T (δ₂.generator y)) he
    rw [CStarModuleGrading.operatorGrading_generatorAut,
      CStarModuleGrading.operatorGenerator_apply, δ₂.generator_involutive] at hy
    exact hy.symm
  change completedSemilinearEquiv
      ψ ψ γ₁.generatorAut γ₂.generatorAut
      δ₁.generator.toLinearEquiv δ₂.generator.toLinearEquiv
      δ₁.generator_rightInner δ₂.generator_rightInner hφ
        (completedPure ψ x y) = _
  exact completedSemilinearEquiv_pure
    ψ ψ γ₁.generatorAut γ₂.generatorAut
    δ₁.generator.toLinearEquiv δ₂.generator.toLinearEquiv
    δ₁.generator_rightInner δ₂.generator_rightInner hφ x y

end Completed

section Model

variable {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [SMul B₂ᵐᵒᵖ X] [CStarModule B₂ᵐᵒᵖ X] [CompleteSpace X]

omit [PartialOrder B₁ᵐᵒᵖ] in
/-- An equivariant representation intertwines the coefficient and module generators. -/
private theorem generator_hom_apply (δ₂ : CStarModuleGrading γ₂ E₂)
    (φ : CStarGrading.Hom γ₁ δ₂.operatorGrading) (b : B₁) (y : E₂) :
    δ₂.generator (φ.toNonUnitalStarAlgHom b y) =
      φ.toNonUnitalStarAlgHom (γ₁.generatorAut b) (δ₂.generator y) := by
  have he := CStarGrading.Hom.equivariant φ 1 b
  change φ.toNonUnitalStarAlgHom (γ₁.generatorAut b) =
    δ₂.operatorGrading.generatorAut (φ.toNonUnitalStarAlgHom b) at he
  have hy := congrArg
    (fun T : CStarModule.AdjointableOperator.End B₂ E₂ => T (δ₂.generator y)) he
  rw [CStarModuleGrading.operatorGrading_generatorAut,
    CStarModuleGrading.operatorGenerator_apply, δ₂.generator_involutive] at hy
  exact hy.symm

omit [PartialOrder B₂ᵐᵒᵖ] [StarOrderedRing B₂ᵐᵒᵖ] in
private theorem norm_generatorAut_le (γ : CStarGrading B₂) (a : B₂) :
    ‖γ.generatorAut a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le (NonUnitalStarAlgHom.ofClass γ.generatorAut) a

omit [PartialOrder B₂ᵐᵒᵖ] [StarOrderedRing B₂ᵐᵒᵖ] in
private theorem continuous_generatorAut (γ : CStarGrading B₂) : Continuous γ.generatorAut :=
  AddMonoidHomClass.continuous_of_bound γ.generatorAut 1 fun a => by
    simpa only [one_mul] using norm_generatorAut_le γ a

section Construction

variable (δ₁ : CStarModuleGrading γ₁ E₁) (δ₂ : CStarModuleGrading γ₂ E₂)
  (φ : CStarGrading.Hom γ₁ δ₂.operatorGrading) (pure : E₁ → E₂ → X)
  (hX : IsModel φ.toNonUnitalStarAlgHom pure)

/-- The algebraic tensor of the factor generators on E₁ ⊗[ℂ] E₂. -/
private def rawGen : AlgebraicTensor E₁ E₂ →ₗ[ℂ] AlgebraicTensor E₁ E₂ :=
  TensorProduct.map (δ₁.generator : E₁ →L[ℂ] E₁).toLinearMap
    (δ₂.generator : E₂ →L[ℂ] E₂).toLinearMap

omit [StarOrderedRing B₂ᵐᵒᵖ] in
private theorem rawGen_tmul (x : E₁) (y : E₂) :
    rawGen δ₁ δ₂ (x ⊗ₜ[ℂ] y) = δ₁.generator x ⊗ₜ[ℂ] δ₂.generator y := by
  simp only [rawGen, TensorProduct.map_tmul]
  rfl

private theorem rawModel_inner_rawGen (q r : AlgebraicTensor E₁ E₂) :
    rightInner (B := B₂) (rawModelMap φ.toNonUnitalStarAlgHom pure hX (rawGen δ₁ δ₂ q))
        (rawModelMap φ.toNonUnitalStarAlgHom pure hX (rawGen δ₁ δ₂ r)) =
      γ₂.generatorAut (rightInner (B := B₂) (rawModelMap φ.toNonUnitalStarAlgHom pure hX q)
        (rawModelMap φ.toNonUnitalStarAlgHom pure hX r)) := by
  induction q using TensorProduct.inductionOn with
  | tmul x u =>
    induction r using TensorProduct.inductionOn with
    | tmul y v =>
      simp only [rawGen_tmul, rawModelMap_tmul]
      rw [hX.2.2.2.2.2.2.1, hX.2.2.2.2.2.2.1, δ₁.generator_rightInner,
        ← generator_hom_apply δ₂ φ, δ₂.generator_rightInner]
    | add r r' hr hr' =>
      simp only [map_add, rightInner_add_right, hr, hr']
  | add q q' hq hq' =>
    simp only [map_add, rightInner_add_left, hq, hq']

private theorem rawModel_rawGen_norm_le (q : AlgebraicTensor E₁ E₂) :
    ‖rawModelMap φ.toNonUnitalStarAlgHom pure hX (rawGen δ₁ δ₂ q)‖ ≤
      1 * ‖rawModelMap φ.toNonUnitalStarAlgHom pure hX q‖ := by
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← CStarModule.norm_rightInner_self (B := B₂), ← CStarModule.norm_rightInner_self (B := B₂),
    rawModel_inner_rawGen]
  exact norm_generatorAut_le γ₂ _

private theorem denseRange_rawModelMap :
    DenseRange (rawModelMap φ.toNonUnitalStarAlgHom pure hX) := by
  let S : Submodule ℂ X :=
    Submodule.span ℂ (Set.range fun p : E₁ × E₂ => pure p.1 p.2)
  have hS : S ≤ LinearMap.range (rawModelMap φ.toNonUnitalStarAlgHom pure hX) := by
    apply Submodule.span_le.2
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨x ⊗ₜ[ℂ] y, rawModelMap_tmul φ.toNonUnitalStarAlgHom pure hX x y⟩
  have hsub : (S : Set X) ⊆ Set.range (rawModelMap φ.toNonUnitalStarAlgHom pure hX) := by
    intro z hz
    exact hS hz
  exact Dense.mono hsub hX.2.2.2.2.2.2.2

/-- The generator on the model, by dense extension along the algebraic model map. -/
private def genCLM : X →L[ℂ] X :=
  ((rawModelMap φ.toNonUnitalStarAlgHom pure hX).comp (rawGen δ₁ δ₂)).extendOfNorm
    (rawModelMap φ.toNonUnitalStarAlgHom pure hX)

private theorem genCLM_raw (q : AlgebraicTensor E₁ E₂) :
    genCLM δ₁ δ₂ φ pure hX (rawModelMap φ.toNonUnitalStarAlgHom pure hX q) =
      rawModelMap φ.toNonUnitalStarAlgHom pure hX (rawGen δ₁ δ₂ q) :=
  LinearMap.extendOfNorm_eq (denseRange_rawModelMap δ₂ φ pure hX)
    ⟨1, rawModel_rawGen_norm_le δ₁ δ₂ φ pure hX⟩ q

private theorem genCLM_pure (x : E₁) (y : E₂) :
    genCLM δ₁ δ₂ φ pure hX (pure x y) = pure (δ₁.generator x) (δ₂.generator y) := by
  rw [← rawModelMap_tmul φ.toNonUnitalStarAlgHom pure hX x y, genCLM_raw, rawGen_tmul,
    rawModelMap_tmul]

private theorem genCLM_involutive : Function.Involutive (genCLM δ₁ δ₂ φ pure hX) := by
  have h : (genCLM δ₁ δ₂ φ pure hX).comp (genCLM δ₁ δ₂ φ pure hX) =
      ContinuousLinearMap.id ℂ X := by
    apply ContinuousLinearMap.ext_on hX.2.2.2.2.2.2.2
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change genCLM δ₁ δ₂ φ pure hX (genCLM δ₁ δ₂ φ pure hX (pure x y)) = pure x y
    rw [genCLM_pure, genCLM_pure, δ₁.generator_involutive, δ₂.generator_involutive]
  intro z
  exact congrArg (fun L : X →L[ℂ] X => L z) h

private theorem genCLM_rightInner (z w : X) :
    rightInner (B := B₂) (genCLM δ₁ δ₂ φ pure hX z) (genCLM δ₁ δ₂ φ pure hX w) =
      γ₂.generatorAut (rightInner (B := B₂) z w) := by
  set V := genCLM δ₁ δ₂ φ pure hX
  set M := rawModelMap φ.toNonUnitalStarAlgHom pure hX
  have hD := denseRange_rawModelMap δ₂ φ pure hX
  have hrange (q : AlgebraicTensor E₁ E₂) (w : X) :
      rightInner (B := B₂) (V (M q)) (V w) = γ₂.generatorAut (rightInner (B := B₂) (M q) w) := by
    have hEq : (fun w : X => rightInner (B := B₂) (V (M q)) (V w)) =
        fun w : X => γ₂.generatorAut (rightInner (B := B₂) (M q) w) := by
      apply Continuous.ext_on hD
      · exact (CStarModule.continuous_rightInner_right (B := B₂) (V (M q))).comp V.continuous
      · exact (continuous_generatorAut γ₂).comp
          (CStarModule.continuous_rightInner_right (B := B₂) (M q))
      · rintro _ ⟨r, rfl⟩
        change rightInner (B := B₂) (V (M q)) (V (M r)) =
          γ₂.generatorAut (rightInner (B := B₂) (M q) (M r))
        rw [genCLM_raw, genCLM_raw]
        exact rawModel_inner_rawGen δ₁ δ₂ φ pure hX q r
    exact congrFun hEq w
  have hEq : (fun z : X => rightInner (B := B₂) (V z) (V w)) =
      fun z : X => γ₂.generatorAut (rightInner (B := B₂) z w) := by
    apply Continuous.ext_on hD
    · exact (CStarModule.continuous_rightInner_left (B := B₂) (V w)).comp V.continuous
    · exact (continuous_generatorAut γ₂).comp
        (CStarModule.continuous_rightInner_left (B := B₂) w)
    · rintro _ ⟨q, rfl⟩
      exact hrange q w
  exact congrFun hEq z

end Construction

/--
Let B₁ and B₂ be possibly nonunital complex C*-algebras, each with a partial order on its
opposite algebra, the order on B₂ᵐᵒᵖ being star-compatible; the order on B₁ᵐᵒᵖ need not be
(the case where both orders are star-compatible is the special case). Let E₁ and E₂ be complete
normed right inner-product modules over B₁ and B₂, respectively, with compatible complex
normed-space structures. Let φ be a nonunital complex star representation of B₁ by adjointable
endomorphisms of E₂. Suppose B₁ and B₂ have involutive C*-algebra gradings γ₁ and γ₂, the
modules have compatible gradings δ₁ and δ₂, and φ is equivariant from γ₁ to the induced operator
grading on E₂. Let X be a complete normed right inner-product B₂-module with a compatible complex
normed-space structure, and let pure : E₁ × E₂ → X satisfy the internal-tensor laws with dense
pure span in X.

The module X carries a compatible grading whose generator sends pure(x,y) to pure(δ₁(x),δ₂(y)).
-/
@[no_expose]
def modelGrading
    (δ₁ : CStarModuleGrading γ₁ E₁) (δ₂ : CStarModuleGrading γ₂ E₂)
    (φ : CStarGrading.Hom γ₁ δ₂.operatorGrading) (pure : E₁ → E₂ → X)
    (hX : IsModel φ.toNonUnitalStarAlgHom pure) :
    CStarModuleGrading γ₂ X where
  generator := ContinuousLinearEquiv.equivOfInverse (genCLM δ₁ δ₂ φ pure hX)
    (genCLM δ₁ δ₂ φ pure hX) (genCLM_involutive δ₁ δ₂ φ pure hX)
    (genCLM_involutive δ₁ δ₂ φ pure hX)
  generator_involutive := genCLM_involutive δ₁ δ₂ φ pure hX
  generator_right_smul := fun z b =>
    CStarModule.map_right_smul_of_map_rightInner (B := B₂) (C := B₂)
      γ₂.generatorAut (genCLM δ₁ δ₂ φ pure hX) (genCLM_rightInner δ₁ δ₂ φ pure hX) z b
  generator_rightInner := genCLM_rightInner δ₁ δ₂ φ pure hX

/--
Let B₁ and B₂ be possibly nonunital complex C*-algebras, each with a partial order on its
opposite algebra, the order on B₂ᵐᵒᵖ being star-compatible; the order on B₁ᵐᵒᵖ need not be
(the case where both orders are star-compatible is the special case). Let E₁ and E₂ be complete
normed right inner-product modules over B₁ and B₂, respectively, with compatible complex
normed-space structures. Let φ be a nonunital complex star representation of B₁ by adjointable
endomorphisms of E₂. Suppose B₁ and B₂ have involutive C*-algebra gradings γ₁ and γ₂, the
modules have compatible gradings δ₁ and δ₂, and φ is equivariant from γ₁ to the induced operator
grading on E₂. Let X be a complete normed right inner-product B₂-module with a compatible complex
normed-space structure, and let pure : E₁ × E₂ → X satisfy the internal-tensor laws with dense
pure span in X.

The generator of the grading on X sends pure(x,y) to pure(δ₁(x),δ₂(y)).
-/
@[simp]
theorem modelGrading_generator_pure
    (δ₁ : CStarModuleGrading γ₁ E₁) (δ₂ : CStarModuleGrading γ₂ E₂)
    (φ : CStarGrading.Hom γ₁ δ₂.operatorGrading) (pure : E₁ → E₂ → X)
    (hX : IsModel φ.toNonUnitalStarAlgHom pure) (x : E₁) (y : E₂) :
    (modelGrading δ₁ δ₂ φ pure hX).generator (pure x y) =
      pure (δ₁.generator x) (δ₂.generator y) :=
  genCLM_pure δ₁ δ₂ φ pure hX x y

end Model

end CStarModule.InternalTensorProduct.Grading
