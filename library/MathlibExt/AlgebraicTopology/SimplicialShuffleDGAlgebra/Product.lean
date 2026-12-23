/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Faces
public import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Complement
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.NormalizedPairing

/-!
# The shuffle on the fixed cochain complex

The multiplication is a cochain map, obtained by regrading the shuffle chain map. Its value
on a homogeneous tensor is characterized by the injective coefficient map.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite HomologicalComplex
open HomologicalComplex.NonpositiveTensor AlgebraicTopology AlgebraicTopology.EilenbergZilber
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open scoped TensorProduct

namespace MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

universe u
variable {k : Type u} [CommRing k] (A : SAlg k)

/-- The multiplication morphism on the nonpositive cochain complex. -/
def shuffleMul : normalizedComplex A ⊗ normalizedComplex A ⟶ normalizedComplex A :=
  normalizedPairing (pointwiseMul A)

/-- The coefficient map with an arbitrary name for the cochain degree. -/
def coeffAt {i : ℤ} {p : ℕ} (hp : -(p : ℤ) = i) :
    (normalizedComplex A).X i →ₗ[k] A.obj (.op (.mk p)) :=
  ((nonposIso (normalizedChain A) hp).hom ≫ (inclusionOfMooreComplexMap (A ⋙ toModules k)).f p).hom

/-- A normalized cochain in degree `-p` is determined by its simplicial coefficient. -/
lemma coeffAt_injective {i : ℤ} {p : ℕ} (hp : -(p : ℤ) = i) :
    Function.Injective (coeffAt A hp) := by
  intro x y he
  apply (ModuleCat.mono_iff_injective (nonposIso (normalizedChain A) hp).hom).mp inferInstance
  apply (ModuleMooreComplex.termEquiv (A ⋙ toModules k) p).injective
  exact Subtype.ext he

/-- The product of two homogeneous cochains in a specified total degree. -/
def prodAt {i j n : ℤ} (h : i + j = n) (x : (normalizedComplex A).X i)
    (y : (normalizedComplex A).X j) : (normalizedComplex A).X n :=
  (ιTensorObj (normalizedComplex A) (normalizedComplex A) i j n h ≫ (shuffleMul A).f n).hom
    (x ⊗ₜ[k] y)

/-- In nonpositive degrees the cochain multiplication computes the signed shuffle. -/
lemma coeffAt_prodAt {i j n : ℤ} (h : i + j = n) {p q t : ℕ} (hp : -(p : ℤ) = i)
    (hq : -(q : ℤ) = j) (ht : p + q = t) (x : (normalizedComplex A).X i)
    (y : (normalizedComplex A).X j) :
    coeffAt A (p := t) (i := n) (by omega) (prodAt A h x y) =
      shuffleAt A ht (coeffAt A hp x) (coeffAt A hq y) := by
  subst t
  rw [shuffleAt_rfl]
  exact (normalizedPairing_value (pointwiseMul A) h hp hq x y).trans
    (pointwiseMul_shuffle A _ _)

end MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
