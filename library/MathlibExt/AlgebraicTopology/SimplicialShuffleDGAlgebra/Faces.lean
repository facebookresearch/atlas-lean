/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Positions
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.Normalized

/-!
# Positive faces of the algebra shuffle

If both inputs have vanishing positive faces, so does their shuffle product. Indeed, the tensor
shuffle of their underlying module elements is normalized, and levelwise algebra multiplication
commutes with all simplex maps.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite AlgebraicTopology EilenbergZilber ModuleMooreComplex
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open scoped TensorProduct Simplicial

namespace MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

universe u
variable {k : Type u} [CommRing k] (A : SAlg k)

private abbrev V : SimplicialObject (ModuleCat.{u} k) := A ⋙ toModules k

/-- Multiplication in each simplicial degree, as a morphism out of the pointwise tensor product. -/
def pointwiseMul : (A ⋙ toModules k) ⊗ (A ⋙ toModules k) ⟶ A ⋙ toModules k where
  app i := ModuleCat.ofHom (TensorProduct.lift (LinearMap.mul k (A.obj i)))
  naturality i j f := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    let x' : A.obj i := x
    let y' : A.obj i := y
    exact ((A.map f).hom.map_mul x' y').symm

/-- Levelwise multiplication of the tensor shuffle is the prescribed algebra shuffle. -/
lemma pointwiseMul_shuffle {p q : ℕ} (x : A.obj (.op (.mk p))) (y : A.obj (.op (.mk q))) :
    (pointwiseMul A).app _ (shuffleBidegree (A ⋙ toModules k) (A ⋙ toModules k) p q
      (x ⊗ₜ[k] y)) = rawShuffle A p q x y := by
  rw [rawShuffle_eq_sum]
  unfold shuffleBidegree shuffleSummand
  erw [signedSum_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_zsmul]
  rfl

/-- The algebra shuffle preserves the intersection of all positive-face kernels. -/
lemma rawShuffle_mem {p q : ℕ} (x : normalizedSubmodule (A ⋙ toModules k) p)
    (y : normalizedSubmodule (A ⋙ toModules k) q) :
    rawShuffle A p q x.val y.val ∈ normalizedSubmodule (A ⋙ toModules k) (p + q) := by
  let z := (termEquiv (V A ⊗ V A) _).symm ⟨_, shuffleBidegree_mem (V A) (V A) p q x y⟩
  have H := (termEquiv (V A) _ (((normalizedMooreComplex _).map (pointwiseMul A)).f (p + q) z)).2
  rw [termEquiv_map_value] at H
  rw [← pointwiseMul_shuffle A x.val y.val]
  simp only [z, LinearEquiv.apply_symm_apply] at H
  exact H

end MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
