/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CStarAlgebra.Module.Regular.PartialBridge
public import MathlibExt.Analysis.CStarAlgebra.Module.ScalarRight
public import MathlibExt.Analysis.CStarAlgebra.Module.Product.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

noncomputable section

open scoped ComplexOrder CStarModule CStarModule.Right RightActions InnerProductSpace
open CStarModule

namespace PartialAdjointRectangularSmoke

private abbrev Pair := CStarModule.Product ℂ ℂ ℂ

private def rectangular : AdjointableOperator ℂ ℂ Pair :=
  Complex.I • Product.inl + (1 + Complex.I) • Product.inr

private def boundedPartial
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul ℂᵐᵒᵖ E] [CStarModule ℂᵐᵒᵖ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul ℂᵐᵒᵖ F] [CStarModule ℂᵐᵒᵖ F]
    (A : AdjointableOperator ℂ E F) : DenselyDefinedRightPartialOperator ℂ E F where
  toPartial := ⟨⊤, A.toContinuousLinearMap.toLinearMap.comp (⊤ : Submodule ℂ E).subtype⟩
  dense_domain := by simp
  domain_right_smul := by intro x hx b; exact Submodule.mem_top
  map_right_smul := by
    intro x b
    change A ((x : E) <• b) = A (x : E) <• b
    exact A.map_right_smul (x : E) b

private theorem pairing
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul ℂᵐᵒᵖ E] [CStarModule ℂᵐᵒᵖ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul ℂᵐᵒᵖ F] [CStarModule ℂᵐᵒᵖ F]
    (A : AdjointableOperator ℂ E F) (y : F) :
    DenselyDefinedRightPartialOperator.IsAdjointWitness
      (boundedPartial A) y (A.adjoint y) := by
  intro x
  exact A.adjoint_inner_toContinuousLinearMap (x : E) y

private def rightVector : DenselyDefinedRightPartialOperator.adjointDomain
    (boundedPartial rectangular) :=
  ⟨((0, Complex.I) : Pair), ⟨rectangular.adjoint ((0, Complex.I) : Pair), pairing _ _⟩⟩

private theorem rectangular_one :
    rectangular 1 = ((Complex.I, 1 + Complex.I) : Pair) := by
  apply (WithCStarModule.equiv ℂᵐᵒᵖ (ℂ × ℂ)).injective
  simp only [rectangular, AdjointableOperator.add_apply]
  change (Complex.I * 1 + (1 + Complex.I) * 0,
    Complex.I * 0 + (1 + Complex.I) * 1) = (Complex.I, 1 + Complex.I)
  simp

private theorem rectangular_adjoint_apply (x : Pair) :
    rectangular.adjoint x = star Complex.I * x.1 + star (1 + Complex.I) * x.2 := by
  simp only [rectangular, AdjointableOperator.add_adjoint,
    AdjointableOperator.smul_adjoint, add_apply, smul_apply]
  change star Complex.I *
      (Product.inl (B := ℂ) (E := ℂ) (F := ℂ)).adjoint x +
    star (1 + Complex.I) *
      (Product.inr (B := ℂ) (E := ℂ) (F := ℂ)).adjoint x = _
  rw [Product.inl_adjoint_apply, Product.inr_adjoint_apply]

example : rectangular 1 = ((Complex.I, 1 + Complex.I) : Pair) :=
  rectangular_one

example : DenselyDefinedRightPartialOperator.adjoint (boundedPartial rectangular)
    rightVector = 1 + Complex.I := by
  change DenselyDefinedRightPartialOperator.adjointValue _ rightVector = _
  have hv := DenselyDefinedRightPartialOperator.adjointWitness_unique
    (boundedPartial rectangular)
    (DenselyDefinedRightPartialOperator.adjointValue_spec _ rightVector)
    (pairing rectangular (rightVector : Pair))
  rw [hv]
  change rectangular.adjoint ((0, Complex.I) : Pair) = _
  calc
    rectangular.adjoint ((0, Complex.I) : Pair) =
        star Complex.I * 0 + star (1 + Complex.I) * Complex.I :=
      rectangular_adjoint_apply _
    _ = 1 + Complex.I := by
      norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im]

example : IsClosed (↑((DenselyDefinedRightPartialOperator.adjoint
    (boundedPartial rectangular)).graph) : Set (Pair × ℂ)) :=
  DenselyDefinedRightPartialOperator.isClosed_adjoint_graph _

example :
    @Norm.norm Pair
        (WithCStarModule.instNormProd (A := ℂᵐᵒᵖ) (E := ℂ) (F := ℂ))
        (rectangular 1) ^ 2 = 3 := by
  have h1 : inner ℂᵐᵒᵖ (Complex.I : ℂ) Complex.I = MulOpposite.op (1 : ℂ) := by
    apply MulOpposite.unop_injective
    change rightInner (B := ℂ) Complex.I Complex.I = 1
    norm_num [CStarModule.Right.rightInner_self]
  have h2 : inner ℂᵐᵒᵖ (1 + Complex.I : ℂ) (1 + Complex.I) =
      MulOpposite.op (2 : ℂ) := by
    apply MulOpposite.unop_injective
    change rightInner (B := ℂ) (1 + Complex.I) (1 + Complex.I) = 2
    norm_num [CStarModule.Right.rightInner_self, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im]
  have hsum :
      inner ℂᵐᵒᵖ (Complex.I : ℂ) Complex.I +
        inner ℂᵐᵒᵖ (1 + Complex.I : ℂ) (1 + Complex.I) =
      MulOpposite.op (3 : ℂ) := by
    rw [h1, h2]
    apply MulOpposite.unop_injective
    norm_num
  calc
    @Norm.norm Pair
        (WithCStarModule.instNormProd (A := ℂᵐᵒᵖ) (E := ℂ) (F := ℂ))
        (rectangular 1) ^ 2 =
        ‖inner ℂᵐᵒᵖ (rectangular 1).1 (rectangular 1).1 +
          inner ℂᵐᵒᵖ (rectangular 1).2 (rectangular 1).2‖ :=
      WithCStarModule.prod_norm_sq (A := ℂᵐᵒᵖ) (E := ℂ) (F := ℂ) (rectangular 1)
    _ = ‖inner ℂᵐᵒᵖ (Complex.I : ℂ) Complex.I +
        inner ℂᵐᵒᵖ (1 + Complex.I : ℂ) (1 + Complex.I)‖ :=
      congrArg (fun x : Pair => ‖inner ℂᵐᵒᵖ x.1 x.1 + inner ℂᵐᵒᵖ x.2 x.2‖)
        rectangular_one
    _ = ‖MulOpposite.op (3 : ℂ)‖ :=
      congrArg (fun z : ℂᵐᵒᵖ => ‖z‖) hsum
    _ = ‖(3 : ℂ)‖ := MulOpposite.norm_op _
    _ = 3 := by norm_num

private def scalar : AdjointableOperator.End ℂ ℂ :=
  (1 + Complex.I) • AdjointableOperator.id

private theorem maximal (A : AdjointableOperator.End ℂ ℂ) :
    IsMaximalAdjoint (B := ℂ) (boundedPartial A).toPartial
      (boundedPartial A.adjointOperator).toPartial := by
  constructor
  · intro y
    constructor
    · intro _
      refine ⟨A.adjoint y, pairing A y, ?_⟩
      intro z hz
      exact DenselyDefinedRightPartialOperator.adjointWitness_unique
        (boundedPartial A) hz (pairing A y)
    · intro _
      exact Submodule.mem_top
  · intro y x
    exact A.adjoint_inner_toContinuousLinearMap (x : ℂ) (y : ℂ)

private def regular : RegularOperator (B := ℂ) (E := ℂ) where
  toPartial := (boundedPartial scalar).toPartial
  adjoint := (boundedPartial scalar.adjointOperator).toPartial
  adjoint_maximal := maximal scalar
  doubleAdjoint_maximal := by simpa using maximal scalar.adjointOperator
  dense_domain := by simp [boundedPartial]
  dense_adjointDomain := by simp [boundedPartial]
  dense_one_add_adjoint_comp_range := by
    have hr : {z : ℂ | ∃ (x : ℂ) (hx : x ∈ (boundedPartial scalar).toPartial.domain)
        (hTx : (boundedPartial scalar).toPartial ⟨x, hx⟩ ∈
          (boundedPartial scalar.adjointOperator).toPartial.domain),
        z = x + (boundedPartial scalar.adjointOperator).toPartial
          ⟨(boundedPartial scalar).toPartial ⟨x, hx⟩, hTx⟩} = Set.univ := by
      ext z
      constructor
      · intro hz; trivial
      · intro hz
        refine ⟨z / 3, Submodule.mem_top, Submodule.mem_top, ?_⟩
        change z = z / 3 + star (1 + Complex.I) * ((1 + Complex.I) * (z / 3))
        have hc : star (1 + Complex.I : ℂ) * (1 + Complex.I) = 2 := by
          norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im]
        rw [← mul_assoc, hc]
        field_simp; ring
    rw [hr]
    exact dense_univ

example : DenselyDefinedRightPartialOperator.adjoint regular.toDenselyDefined =
    (boundedPartial scalar.adjointOperator).toPartial := regular.computedAdjoint_eq

example : regular.adjoint ⟨Complex.I, Submodule.mem_top⟩ = 1 + Complex.I := by
  change star (1 + Complex.I : ℂ) * Complex.I = 1 + Complex.I
  norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im]

example : DenselyDefinedRightPartialOperator.adjoint regular.toDenselyDefinedAdjoint =
    (boundedPartial scalar).toPartial := regular.computedDoubleAdjoint_eq

example : IsClosed (↑(regular.toPartial.graph) : Set (ℂ × ℂ)) := regular.isClosed_graph


section DenseScalarDomain

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

attribute [local instance] ScalarRight.instNormedAddCommGroup
attribute [local instance] ScalarRight.instComplexModule
attribute [local instance] ScalarRight.instNormedSpace
attribute [local instance] ScalarRight.instOppositeSMul
attribute [local instance] ScalarRight.cStarModule

private theorem scalar_right_action (x : ScalarRight H) (c : ℂ) :
    x <• c = c • x := by
  apply (ScalarRight.equivL H).injective
  exact (ScalarRight.right_smul_apply H x c).trans
    ((ScalarRight.equivL H).map_smul c x).symm

private def zeroOnDense (D : Submodule ℂ (ScalarRight H))
    (hD : Dense (D : Set (ScalarRight H))) :
    DenselyDefinedRightPartialOperator ℂ (ScalarRight H) (ScalarRight H) where
  toPartial := ⟨D, 0⟩
  dense_domain := hD
  domain_right_smul := by
    intro x hx c
    rw [scalar_right_action]
    exact D.smul_mem c hx
  map_right_smul := by
    intro x c
    change (0 : ScalarRight H) = (0 : ScalarRight H) <• c
    rw [scalar_right_action, smul_zero]

private theorem zeroOnDense_witness (D : Submodule ℂ (ScalarRight H))
    (hD : Dense (D : Set (ScalarRight H))) (y : ScalarRight H) :
    DenselyDefinedRightPartialOperator.IsAdjointWitness (zeroOnDense D hD) y 0 := by
  intro x
  change rightInner (B := ℂ) (0 : ScalarRight H) y =
    rightInner (B := ℂ) (x : ScalarRight H) 0
  rw [rightInner_zero_left, rightInner_zero_right]

private theorem zeroOnDense_adjointDomain (D : Submodule ℂ (ScalarRight H))
    (hD : Dense (D : Set (ScalarRight H))) :
    DenselyDefinedRightPartialOperator.adjointDomain (zeroOnDense D hD) = ⊤ := by
  apply top_unique
  intro y _
  exact (DenselyDefinedRightPartialOperator.mem_adjointDomain_iff
    (zeroOnDense D hD) y).2 ⟨0, zeroOnDense_witness D hD y⟩

private theorem zeroOnDense_adjointValue (D : Submodule ℂ (ScalarRight H))
    (hD : Dense (D : Set (ScalarRight H)))
    (y : DenselyDefinedRightPartialOperator.adjointDomain (zeroOnDense D hD)) :
    DenselyDefinedRightPartialOperator.adjoint (zeroOnDense D hD) y = 0 := by
  change DenselyDefinedRightPartialOperator.adjointValue (zeroOnDense D hD) y = 0
  exact DenselyDefinedRightPartialOperator.adjointWitness_unique
    (zeroOnDense D hD)
    (DenselyDefinedRightPartialOperator.adjointValue_spec (zeroOnDense D hD) y)
    (zeroOnDense_witness D hD (y : ScalarRight H))

example (D : Submodule ℂ (ScalarRight H)) (hD : Dense (D : Set (ScalarRight H))) :
    (zeroOnDense D hD).toPartial.domain = D ∧
      (DenselyDefinedRightPartialOperator.adjoint (zeroOnDense D hD)).domain = ⊤ ∧
      ∀ y : DenselyDefinedRightPartialOperator.adjointDomain (zeroOnDense D hD),
        DenselyDefinedRightPartialOperator.adjoint (zeroOnDense D hD) y = 0 := by
  refine ⟨rfl, ?_, zeroOnDense_adjointValue D hD⟩
  change DenselyDefinedRightPartialOperator.adjointDomain (zeroOnDense D hD) = ⊤
  exact zeroOnDense_adjointDomain D hD

end DenseScalarDomain

private abbrev ScalarEnd := AdjointableOperator.End ℂ ℂ

private def zeroRegular : RegularOperator (B := ℂ) (E := ℂ) where
  toPartial := (boundedPartial (0 : ScalarEnd)).toPartial
  adjoint := (boundedPartial (0 : ScalarEnd)).toPartial
  adjoint_maximal := by
    simpa only [AdjointableOperator.zero_adjointOperator] using maximal (0 : ScalarEnd)
  doubleAdjoint_maximal := by
    simpa only [AdjointableOperator.zero_adjointOperator] using maximal (0 : ScalarEnd)
  dense_domain := by simp [boundedPartial]
  dense_adjointDomain := by simp [boundedPartial]
  dense_one_add_adjoint_comp_range := by
    apply (dense_univ : Dense (Set.univ : Set ℂ)).mono
    intro z _
    refine ⟨z, Submodule.mem_top, Submodule.mem_top, ?_⟩
    change z = z + (0 : ℂ)
    simp

private theorem identity_spectrally_nonnegative :
    RegularOperator.IsSpectrallyNonnegative
      (AdjointableOperator.id (B := ℂ) (E := ℂ)) := by
  letI : PartialOrder ScalarEnd := CStarAlgebra.spectralOrder ScalarEnd
  letI : StarOrderedRing ScalarEnd := CStarAlgebra.spectralOrderedRing ScalarEnd
  change (0 : ScalarEnd) ≤ (1 : ScalarEnd)
  simpa only [star_one, one_mul] using star_mul_self_nonneg (1 : ScalarEnd)

private def zeroBoundedTransform : RegularOperator.BoundedTransformData zeroRegular where
  h := AdjointableOperator.id
  l := AdjointableOperator.id
  F := 0
  h_nonnegative := identity_spectrally_nonnegative
  l_nonnegative := identity_spectrally_nonnegative
  h_mem_domain := by intro x; exact Submodule.mem_top
  l_mem_adjointDomain := by intro x; exact Submodule.mem_top
  h_parametrizes_domain := by
    intro y _
    refine ⟨y, rfl, ?_⟩
    intro x hx
    exact hx
  l_parametrizes_adjointDomain := by
    intro y _
    refine ⟨y, rfl, ?_⟩
    intro x hx
    exact hx
  F_extends_Th := by intro x; rfl
  Fstar_extends_Tstar_l := by
    intro x
    change (0 : ℂ) = (0 : ScalarEnd).adjointOperator x
    simp
  h_squared_inverse := by
    intro x
    refine ⟨Submodule.mem_top, Submodule.mem_top, ?_⟩
    change x + (0 : ℂ) = x
    exact add_zero x
  l_squared_inverse := by
    intro x
    refine ⟨Submodule.mem_top, Submodule.mem_top, ?_⟩
    change x + (0 : ℂ) = x
    exact add_zero x

example (x : ℂ) :
    zeroBoundedTransform.h = AdjointableOperator.id ∧
      zeroBoundedTransform.l = AdjointableOperator.id ∧ zeroBoundedTransform.F = 0 ∧
      zeroBoundedTransform.h x ∈ zeroRegular.toPartial.domain ∧
      zeroBoundedTransform.l x ∈ zeroRegular.adjoint.domain ∧
      (∃ hy : zeroBoundedTransform.h (zeroBoundedTransform.h x) ∈
          zeroRegular.toPartial.domain,
        ∃ hTy : zeroRegular.toPartial
            ⟨zeroBoundedTransform.h (zeroBoundedTransform.h x), hy⟩ ∈
              zeroRegular.adjoint.domain,
          zeroBoundedTransform.h (zeroBoundedTransform.h x) +
            zeroRegular.adjoint
              ⟨zeroRegular.toPartial
                ⟨zeroBoundedTransform.h (zeroBoundedTransform.h x), hy⟩, hTy⟩ = x) ∧
      (∃ hy : zeroBoundedTransform.l (zeroBoundedTransform.l x) ∈
          zeroRegular.adjoint.domain,
        ∃ hTy : zeroRegular.adjoint
            ⟨zeroBoundedTransform.l (zeroBoundedTransform.l x), hy⟩ ∈
              zeroRegular.toPartial.domain,
          zeroBoundedTransform.l (zeroBoundedTransform.l x) +
            zeroRegular.toPartial
              ⟨zeroRegular.adjoint
                ⟨zeroBoundedTransform.l (zeroBoundedTransform.l x), hy⟩, hTy⟩ = x) := by
  exact ⟨rfl, rfl, rfl, zeroBoundedTransform.h_mem_domain x,
    zeroBoundedTransform.l_mem_adjointDomain x, zeroBoundedTransform.h_squared_inverse x,
    zeroBoundedTransform.l_squared_inverse x⟩

end PartialAdjointRectangularSmoke
