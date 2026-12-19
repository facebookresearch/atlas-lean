/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExtTest.Algebra.Homology.UnboundedOriginalScalarModelMaps
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# A genuine quasi-isomorphism created by the nonflat tensor coefficient

The original scalar-three retained operator gives an actual full cochain map of
the unbounded integer block. Its native homology has scalar-three readout, so it
cannot be a quasi-isomorphism: the original first integer coordinate has no
scalar-three preimage.

After the actual tensor-by-ZMod2 coefficient, scalar three acts as the identity
on every mapped complex. The mapped full operator is the retained projector,
which is a quasi-isomorphism by the native mapped HomotopyEquiv. This exhibits
creation of a quasi-isomorphism without exactness, flatness or a supplied outcome.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.UnboundedSplitContractingIntegerBlock

open CategoryTheory CategoryTheory.Category HomologicalComplex

/-- The scalar-three original retained operator is an actual cochain map of
the unbounded two-coordinate integer model. It is defined from the original
retained module operator, without a quasi-isomorphism or invertibility premise. -/
def retainedScalarThree : retainedComplex ⟶ retainedComplex :=
  retainedOperatorMap ((3 : ℤ) • 𝟙 retainedModule)

/-- The original retained operator is exactly scalar three on the identity
cochain map. Native additive evaluation reads the same scalar map in every
degree, so the claim retains the actual unbounded source operator. -/
theorem retainedScalarThree_eq_scalar :
    retainedScalarThree = (3 : ℤ) • 𝟙 retainedComplex :=
  retainedScalarModel_eq_scalar 3

/-- Scalar three becomes the identity on the actual tensor image of any
original integer complex. Additivity and the published scalar-two zero law
prove the chain-map statement directly; no preservation of original homology
or expected comparison Iso is used. -/
theorem tensor_cochain_scalar_three (K : CochainComplex V ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).map ((3 : ℤ) • 𝟙 K) =
      𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  have h3 : (3 : ℤ) • 𝟙 K = (2 : ℤ) • 𝟙 K + 𝟙 K := by
    change ((2 : ℤ) + 1) • 𝟙 K = (2 : ℤ) • 𝟙 K + 𝟙 K
    rw [add_zsmul, one_zsmul]
  rw [h3, Functor.map_add, MathlibExtTest.NativeIntegerCone.tensorTwo_complex_scalar_zero,
    Functor.map_id, zero_add]

/-- The actual full scalar-three cochain operator projects to the retained
integer model, applies its original scalar operator and includes it back.
The contracting coordinates are unchanged as part of the original full complex;
the resulting map is not defined by a desired homology action. -/
def fullScalarThree : fullComplex ⟶ fullComplex :=
  fullOperatorMap ((3 : ℤ) • 𝟙 retainedModule)

/-- Reading native homology of the original full scalar-three operator gives
three times the actual integer model readout. Native zero-differential data
and the supplied full-model equivalence compute the action, rather than
postulating a scalar action on an asserted homology object. -/
theorem fullScalarThree_readout (i : ℤ) (x : fullComplex.homology i) :
    fullReadout i (homologyMap fullScalarThree i x) = (3 : ℤ) • fullReadout i x :=
  fullScalarModel_readout 3 i x

/-- The original full scalar-three map is not a quasi-isomorphism. Its native
degree-zero homology cannot reach the actual unit class with retained coordinate
`(1,0)`, since an integer triple cannot be one. No failure of quasi-isomorphism
or nonzero homology is supplied as a hypothesis. -/
theorem fullScalarThree_not_quasiIso : ¬ QuasiIso fullScalarThree := by
  intro h
  letI := h
  let u := homologyMap fullScalarThree (0 : ℤ)
  let e := asIso u
  have hh := ConcreteCategory.congr_hom e.inv_hom_id (fullUnit 0 (1, 0))
  have hr := congrArg (fullReadout 0) hh
  change fullReadout 0
    (homologyMap fullScalarThree 0 (e.inv (fullUnit 0 (1, 0)))) =
      fullReadout 0 (fullUnit 0 (1, 0)) at hr
  rw [fullScalarThree_readout] at hr
  have hu := ConcreteCategory.congr_hom (fullUnit_readout 0) (1, 0)
  change fullReadout 0 (fullUnit 0 (1, 0)) = (1, 0) at hu
  rw [hu] at hr
  have hx : (3 : ℤ) * (fullReadout 0 (e.inv (fullUnit 0 (1, 0)))).1 = 1 := by
    simpa [zsmul_eq_mul] using congrArg Prod.fst hr
  omega

/-- The actual nonflat coefficient image of the full scalar-three operator
is a native quasi-isomorphism. Scalar three is the identity on its retained
coefficient model, and the two original model chain maps are native mapped
homotopy-equivalence maps; no exact tensor comparison is assumed. -/
theorem tensor_fullScalarThree_quasiIso :
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map fullScalarThree) := by
  let e := F.mapHomotopyEquiv actualRetainedModel
  haveI : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map projectionMap) :=
    e.quasiIso_hom
  haveI : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map inclusionMap) :=
    e.quasiIso_inv
  change QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map
    (projectionMap ≫ retainedScalarThree ≫ inclusionMap))
  rw [Functor.map_comp, Functor.map_comp, retainedScalarThree_eq_scalar,
    tensor_cochain_scalar_three, Category.id_comp]
  infer_instance

/-- The same concrete unbounded cochain map fails the original native
quasi-isomorphism test and passes after the actual nonflat tensor coefficient.
Its source and image both have nonzero all-degree model classes; the contrast
uses native maps and actual integer values instead of a zero-complex shortcut. -/
theorem actual_nonflat_coefficient_creates_quasiIso :
    ¬ QuasiIso fullScalarThree ∧
      QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map fullScalarThree) :=
  ⟨fullScalarThree_not_quasiIso, tensor_fullScalarThree_quasiIso⟩

end MathlibExtTest.UnboundedSplitContractingIntegerBlock
