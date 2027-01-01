/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.NonpositiveTensor
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.Normalized

/-!
# Normalizing a simplicial pairing

A morphism from the pointwise tensor product of two simplicial modules to a third induces
a pairing of their Moore complexes in nonpositive cochain degrees. On homogeneous inputs,
the pairing first takes the signed tensor shuffle and then applies the given morphism.
-/

public noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex HomologicalComplex.NonpositiveTensor
open AlgebraicTopology.ModuleMooreComplex
open scoped TensorProduct Simplicial

namespace AlgebraicTopology.EilenbergZilber

universe u
variable {k : Type u} [CommRing k] {X Y Z : SimplicialObject (ModuleCat.{u} k)} (f : X ⊗ Y ⟶ Z)

/-- The cochain pairing induced by a morphism of simplicial modules out of a pointwise tensor. -/
def normalizedPairing : nonpos (moore X) ⊗ nonpos (moore Y) ⟶ nonpos (moore Z) :=
  tensorExtension (moore X) (moore Y) ≫
    extendMap (normalizedShuffle X Y ≫ (normalizedMooreComplex _).map f)
      (ComplexShape.embeddingUpIntLE 0)

/-- On supported degrees the pairing is the normalized shuffle followed by the normalized map. -/
lemma normalizedPairing_component {i j n : ℤ} (h : i + j = n) {p q : ℕ}
    (hp : -(p : ℤ) = i) (hq : -(q : ℤ) = j) :
    ιTensorObj (nonpos (moore X)) (nonpos (moore Y)) i j n h ≫ (normalizedPairing f).f n ≫
        (nonposIso (moore Z) (p := p + q) (by omega)).hom =
      ((nonposIso (moore X) hp).hom ⊗ₘ (nonposIso (moore Y) hq).hom) ≫
        ιTensorObj (moore X) (moore Y) p q (p + q) rfl ≫ (normalizedShuffle X Y).f _ ≫
          ((normalizedMooreComplex _).map f).f _ := by
  let e := ComplexShape.embeddingUpIntLE 0
  have he := extendMap_f (normalizedShuffle X Y ≫ (normalizedMooreComplex _).map f) e
    (i := p + q) (i' := n) (by simp [e]; omega)
  rw [normalizedPairing, comp_f, Category.assoc, ι_tensorExtension_assoc _ _ h hp hq rfl]
  rw [he]
  simp only [nonposIso, e, Category.assoc]
  erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- In simplicial coordinates the cochain pairing takes the unprojected shuffle sum. -/
lemma normalizedPairing_value {i j n : ℤ} (h : i + j = n) {p q : ℕ}
    (hp : -(p : ℤ) = i) (hq : -(q : ℤ) = j) (x : (nonpos (moore X)).X i)
    (y : (nonpos (moore Y)).X j) :
    (inclusionOfMooreComplexMap Z).f (p + q)
        ((ιTensorObj (nonpos (moore X)) (nonpos (moore Y)) i j n h ≫ (normalizedPairing f).f n ≫
          (nonposIso (moore Z) (p := p + q) (by omega)).hom).hom (x ⊗ₜ[k] y)) =
      f.app (Opposite.op ⦋p + q⦌) (shuffleBidegree X Y p q
        ((termEquiv X p ((nonposIso (moore X) hp).hom x)).val ⊗ₜ[k]
          (termEquiv Y q ((nonposIso (moore Y) hq).hom y)).val)) := by
  rw [normalizedPairing_component f h hp hq]
  let a := (nonposIso (moore X) hp).hom x
  let b := (nonposIso (moore Y) hq).hom y
  let t := (normalizedShuffle X Y).f _ (ιTensorObj (moore X) (moore Y) p q _ rfl (a ⊗ₜ[k] b))
  change (termEquiv Z (p + q) (((normalizedMooreComplex _).map f).f _ t)).val = _
  rw [termEquiv_map_value]
  exact congrArg (f.app _).hom (normalizedShuffle_apply X Y p q a b)

end AlgebraicTopology.EilenbergZilber
