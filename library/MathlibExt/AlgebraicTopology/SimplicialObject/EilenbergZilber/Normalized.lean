/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.NormalizedFaces
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ChainMap
public import Mathlib.AlgebraicTopology.DoldKan.Normalized
import MathlibExt.CategoryTheory.DGSource.CochainTensorSummands

/-!
# The shuffle map on normalized Moore complexes

For simplicial modules over a commutative ring, the ordinary shuffle sends normalized
inputs to normalized outputs. The retraction onto the Moore complex therefore preserves
the signed tensor sum, not just its homology class.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite HomologicalComplex
open AlgebraicTopology.ModuleMooreComplex
open scoped Simplicial TensorProduct

namespace AlgebraicTopology.EilenbergZilber

universe u
variable {k : Type u} [CommRing k]

/-- The normalized Moore chain complex of a simplicial module. -/
abbrev moore (X : SimplicialObject (ModuleCat.{u} k)) :=
  (normalizedMooreComplex (ModuleCat.{u} k)).obj X

/-- The shuffle chain map restricted to the normalized Moore complexes of two modules. -/
def normalizedShuffle (X Y : SimplicialObject (ModuleCat.{u} k)) :
    moore X ⊗ moore Y ⟶ moore (X ⊗ Y) :=
  HomologicalComplex.tensorHom (inclusionOfMooreComplexMap X) (inclusionOfMooreComplexMap Y) ≫
    alternatingMap X Y ≫ DoldKan.PInftyToNormalizedMooreComplex (X ⊗ Y)

private theorem projected_value (X : SimplicialObject (ModuleCat.{u} k)) (n : ℕ)
    (z : normalizedSubmodule X n) : ((inclusionOfMooreComplexMap X).f n)
      ((DoldKan.PInftyToNormalizedMooreComplex X).f n z.val) = z.val := by
  obtain ⟨x, hx⟩ := (LinearMap.mem_range.mp (by rw [inclusion_range]; exact z.property) :
    ∃ x, ((inclusionOfMooreComplexMap X).f n).hom x = z.val)
  rw [← hx]
  have h := (DoldKan.splitMonoInclusionOfMooreComplexMap X).id
  have hh := congrArg (fun f ↦ (f.f n).hom x) h
  exact congrArg ((inclusionOfMooreComplexMap X).f n).hom hh

/-- Inclusion in the simplicial tensor product recovers the unprojected signed shuffle. -/
lemma normalizedShuffle_apply (X Y : SimplicialObject (ModuleCat.{u} k)) (p q : ℕ)
    (x : (moore X).X p) (y : (moore Y).X q) :
    ((inclusionOfMooreComplexMap (X ⊗ Y)).f (p + q))
      ((normalizedShuffle X Y).f (p + q)
        (ιTensorObj (moore X) (moore Y) p q (p + q) rfl (x ⊗ₜ[k] y))) =
      shuffleBidegree X Y p q (((termEquiv X p x).val) ⊗ₜ[k] ((termEquiv Y q y).val)) := by
  simp only [normalizedShuffle, comp_f, ModuleCat.comp_apply]
  erw [comp_f, ModuleCat.comp_apply, alternatingMap_f]
  have h := ιTensorObj_comp_shuffleComponent X Y p q (p + q) rfl
  have hh := congrArg (fun f ↦ f.hom ((termEquiv X p x).val ⊗ₜ[k] (termEquiv Y q y).val)) h
  simp only [eqToHom_refl, Category.comp_id, ModuleCat.comp_apply] at hh
  have hi := ι_tensorHom_apply (inclusionOfMooreComplexMap X) (inclusionOfMooreComplexMap Y)
    p q (p + q) rfl x y
  erw [hi]
  exact (congrArg (fun z ↦ (inclusionOfMooreComplexMap (X ⊗ Y)).f (p + q)
    ((DoldKan.PInftyToNormalizedMooreComplex (X ⊗ Y)).f (p + q) z)) hh).trans
      (projected_value _ _ ⟨_, shuffleBidegree_mem X Y p q (termEquiv X p x) (termEquiv Y q y)⟩)

end AlgebraicTopology.EilenbergZilber
