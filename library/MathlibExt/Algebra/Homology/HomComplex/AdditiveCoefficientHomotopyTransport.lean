/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CocycleHomotopyClassTransport

/-!
# Additive coefficients and ordinary homotopy classes

An arbitrary additive coefficient functor maps the original homotopy
cochain, its integer sign and its differential. Hence it preserves the
explicit source and target primitives. An original homotopy also gives
class equality for any cocycle between the mapped complexes, including
cocycles outside the image of the cochain map.

Faithfulness reflects equality of cochains. The class-transport statements
do not assert reflection of homotopy or cohomology classes, and impose no
exactness, fullness or projectivity condition on the coefficient functor.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  (Φ : C ⥤ D) [Φ.Additive]
  {P P' J J' : CochainComplex C ℤ} {n : ℤ}

/-- The native homotopy cochain is preserved by every additive coefficient functor. -/
lemma additive_map_ofHomotopy (h h' : J ⟶ J') (H : Homotopy h h') :
    (Cochain.ofHomotopy H).map Φ = Cochain.ofHomotopy (Φ.mapHomotopy H) := by
  apply Cochain.ext
  intro p q hpq
  rfl

/-- Integer units in an actual primitive remain unchanged under additive coefficients. -/
lemma additive_map_units_smul (b : Cochain P J n) (a : ℤˣ) :
    (a • b).map Φ = a • b.map Φ := by
  apply Cochain.ext
  intro p q hpq
  simp only [Cochain.map_v, Cochain.units_smul_v, Functor.map_units_smul]

/-- A faithful coefficient functor reflects equality of the original cochains. -/
lemma faithful_cochain_map_injective [Φ.Faithful] :
    Function.Injective (fun b : Cochain P J n ↦ b.map Φ) := by
  intro b b' h
  apply Cochain.ext
  intro p q hpq
  apply Φ.map_injective
  simpa only [Cochain.map_v] using
    congrArg (fun a : Cochain ((Φ.mapHomologicalComplex (.up ℤ)).obj P)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj J) n ↦ a.v p q hpq) h

/-- The actual target-homotopy primitive is transported by arbitrary additive coefficients. -/
lemma additive_map_postcomp_homotopy_primitive (z : Cocycle P J n)
    (h h' : J ⟶ J') (H : Homotopy h h') :
    δ (n - 1) n
      (((z : Cochain P J n).comp (Cochain.ofHomotopy H) (by omega)).map Φ) =
        ((z.postcomp h - z.postcomp h' : Cochain P J' n)).map Φ := by
  rw [δ_map]
  exact congrArg (fun b : Cochain P J' n ↦ b.map Φ)
    (cocycle_postcomp_homotopy_primitive z h h' H)

/-- The original source-degree sign is retained when its primitive is mapped. -/
lemma additive_map_precomp_homotopy_signed_primitive (z : Cocycle P J n)
    (g g' : P' ⟶ P) (H : Homotopy g g') :
    δ (n - 1) n
      ((n.negOnePow • (Cochain.ofHomotopy H).comp (z : Cochain P J n) (by omega)).map Φ) =
        ((z.precomp g - z.precomp g' : Cochain P' J n)).map Φ := by
  rw [δ_map]
  exact congrArg (fun b : Cochain P' J n ↦ b.map Φ)
    (cocycle_precomp_homotopy_signed_primitive z g g' H)

/-- Every cocycle between mapped complexes respects an original target homotopy. -/
lemma mapped_complex_target_homotopy_class
    (z : Cocycle ((Φ.mapHomologicalComplex (.up ℤ)).obj P)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj J) n)
    (h h' : J ⟶ J') (H : Homotopy h h') :
    CohomologyClass.mk (z.postcomp ((Φ.mapHomologicalComplex (.up ℤ)).map h)) =
      CohomologyClass.mk (z.postcomp ((Φ.mapHomologicalComplex (.up ℤ)).map h')) := by
  exact CohomologyClass.cocycle_postcomp_homotopy_class z _ _ (Φ.mapHomotopy H)

/-- Every cocycle between mapped complexes respects an original source homotopy. -/
lemma mapped_complex_source_homotopy_class
    (z : Cocycle ((Φ.mapHomologicalComplex (.up ℤ)).obj P)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj J) n)
    (g g' : P' ⟶ P) (H : Homotopy g g') :
    CohomologyClass.mk (z.precomp ((Φ.mapHomologicalComplex (.up ℤ)).map g)) =
      CohomologyClass.mk (z.precomp ((Φ.mapHomologicalComplex (.up ℤ)).map g')) := by
  exact CohomologyClass.cocycle_precomp_homotopy_class z _ _ (Φ.mapHomotopy H)

end CochainComplex.HomComplex
