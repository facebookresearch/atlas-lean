/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.IntegralTwoTorsionSharpness
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-!
# A genuinely lower-unbounded injective amplitude client

A nonzero injective object is placed in every negative degree with zero
differentials. Its binary biproduct with an actual integer injective
resolution is termwise injective, has nonzero cohomology in every negative
degree, and retains the resolution as an actual split cochain summand.
For integral two-torsion coefficients this complex attains the dimension-one
upper bound. Only binary biproducts are used, with no infinite-product or
exactness hypothesis on the ambient category.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex
open ZeroObject

universe u v

namespace CochainComplex.OrdinaryRightDerivedAmplitude

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Cohomology of a split cochain summand vanishes when cohomology of
the actual containing complex vanishes. The maps and splitting are retained. -/
lemma isZero_homology_of_retract {K L : CochainComplex C ℤ}
    (f : L ⟶ K) (g : K ⟶ L) (hfg : f ≫ g = 𝟙 L) (i : ℤ)
    (hK : IsZero (K.homology i)) : IsZero (L.homology i) := by
  apply IsZero.iff_id_eq_zero.2
  have h := congrArg (fun α => homologyMap α i) hfg
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h
  rw [← h, hK.eq_of_tgt (homologyMap f i) 0, zero_comp]

/-- The complex with the specified object in every negative degree,
zero elsewhere, and all differentials zero. -/
def negativeZeroDifferentialComplex (E : C) : CochainComplex C ℤ where
  X i := if i < 0 then E else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- Zero incoming and outgoing differentials identify cohomology of the
negative complex with its actual term, using native cycles and homology maps. -/
def negativeZeroDifferentialHomologyIso (E : C) (i : ℤ) :
    (negativeZeroDifferentialComplex E).homology i ≅
      (negativeZeroDifferentialComplex E).X i :=
  ((negativeZeroDifferentialComplex E).isoHomologyπ (i - 1) i (by simp) rfl).symm ≪≫
    (negativeZeroDifferentialComplex E).iCyclesIso i (i + 1) (by simp) rfl

/-- In a negative degree the actual term and its cohomology are the
specified object, not an assumed nonzero homology model. -/
def negativeZeroDifferentialHomologyIsoOfNeg (E : C) (i : ℤ) (hi : i < 0) :
    (negativeZeroDifferentialComplex E).homology i ≅ E :=
  negativeZeroDifferentialHomologyIso E i ≪≫ eqToIso (by simp [negativeZeroDifferentialComplex, hi])

/-- The negative complex has no positive cohomology, without any lower bound. -/
lemma negativeZeroDifferential_upper_isZero (E : C) (i : ℤ) (hi : 0 < i) :
    IsZero ((negativeZeroDifferentialComplex E).homology i) := by
  have hX : IsZero ((negativeZeroDifferentialComplex E).X i) := by
    simpa only [negativeZeroDifferentialComplex, if_neg (by omega : ¬ i < 0)] using
      (Limits.isZero_zero C)
  exact hX.of_iso (negativeZeroDifferentialHomologyIso E i)

/-- Every negative cohomology object of the negative complex is nonzero
when the specified object is nonzero. -/
lemma negativeZeroDifferential_negative_not_isZero (E : C) (hE : ¬ IsZero E)
    (i : ℤ) (hi : i < 0) :
    ¬ IsZero ((negativeZeroDifferentialComplex E).homology i) := by
  intro h
  exact hE (h.of_iso (negativeZeroDifferentialHomologyIsoOfNeg E i hi).symm)

variable (E : C) [Injective E]

/-- The negative complex is termwise injective because its actual terms
are the specified injective object or the zero object. -/
instance negativeZeroDifferential_injective (i : ℤ) :
    Injective ((negativeZeroDifferentialComplex E).X i) := by
  by_cases hi : i < 0
  · simpa only [negativeZeroDifferentialComplex, if_pos hi] using (inferInstance : Injective E)
  · simpa only [negativeZeroDifferentialComplex, if_neg hi] using
      (inferInstance : Injective (0 : C))

/-- Append the negative cochain summand to an actual integer injective resolution. -/
def lowerUnboundedInjectiveModel {X : C} (R : InjectiveResolution X) :
    CochainComplex C ℤ := negativeZeroDifferentialComplex E ⊞ R.cochainComplex

/-- The actual binary-biproduct term chart proves termwise injectivity
of the lower-unbounded model. No unbounded product is formed. -/
instance lowerUnboundedInjectiveModel_injective {X : C} (R : InjectiveResolution X) (i : ℤ) :
    Injective ((lowerUnboundedInjectiveModel E R).X i) := by
  exact Injective.of_iso
    (HomologicalComplex.biprodXIso (negativeZeroDifferentialComplex E) R.cochainComplex i).symm
    inferInstance

/-- Both actual cochain summands are acyclic above zero, so their
binary biproduct is cohomologically bounded above by zero. -/
lemma lowerUnboundedInjectiveModel_upper_isZero {X : C} (R : InjectiveResolution X)
    (i : ℤ) (hi : 0 < i) : IsZero ((lowerUnboundedInjectiveModel E R).homology i) := by
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i
  have h₁ := negativeZeroDifferential_upper_isZero E i hi
  have h₂ := CochainComplex.isZero_of_isLE (K := R.cochainComplex) 0 i hi
  have hsum : IsZero ((negativeZeroDifferentialComplex E).homology i ⊞
      R.cochainComplex.homology i) := (Limits.biprod_isZero_iff _ _).2 ⟨h₁, h₂⟩
  exact hsum.of_iso (H.mapBiprod (negativeZeroDifferentialComplex E) R.cochainComplex)

/-- Every negative degree of the actual injective model has nonzero
cohomology, detected by the actual negative cochain summand. -/
lemma lowerUnboundedInjectiveModel_negative_not_isZero {X : C} (R : InjectiveResolution X)
    (hE : ¬ IsZero E) (i : ℤ) (hi : i < 0) :
    ¬ IsZero ((lowerUnboundedInjectiveModel E R).homology i) := by
  intro h
  have hneg := isZero_homology_of_retract
    (biprod.inl : negativeZeroDifferentialComplex E ⟶ lowerUnboundedInjectiveModel E R)
    biprod.fst (by simp [lowerUnboundedInjectiveModel]) i h
  exact negativeZeroDifferential_negative_not_isZero E hE i hi hneg

end CochainComplex.OrdinaryRightDerivedAmplitude

namespace ModuleCat.OrdinaryRightDerivedAmplitude

open CochainComplex.OrdinaryRightDerivedAmplitude

/-- The canonical injective presentation of ℤ has a genuinely nonzero
injective target: monicity of its actual augmentation detects the element one. -/
lemma integerInjectivePresentation_not_isZero :
    ¬ IsZero (Injective.under (ModuleCat.of ℤ ℤ)) := by
  intro h
  have hι : Injective.ι (ModuleCat.of ℤ ℤ) = 0 := h.eq_of_tgt _ _
  have hid : 𝟙 (ModuleCat.of ℤ ℤ) = (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) := by
    apply (cancel_mono (Injective.ι (ModuleCat.of ℤ ℤ))).1
    simp only [Category.id_comp, zero_comp, hι]
  have hbad := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f 1) hid
  simpa using hbad

/-- The concrete integral model is bounded above by zero and unbounded
below in cohomology, using the canonical injective presentation of ℤ. -/
lemma twoTorsion_lowerUnboundedModel_input
    (R : InjectiveResolution (ModuleCat.of ℤ ℤ)) :
    (∀ i : ℤ, 0 < i → IsZero ((lowerUnboundedInjectiveModel
      (Injective.under (ModuleCat.of ℤ ℤ)) R).homology i)) ∧
    (∀ i : ℤ, i < 0 → ¬ IsZero ((lowerUnboundedInjectiveModel
      (Injective.under (ModuleCat.of ℤ ℤ)) R).homology i)) :=
  ⟨lowerUnboundedInjectiveModel_upper_isZero _ R,
    lowerUnboundedInjectiveModel_negative_not_isZero _ R integerInjectivePresentation_not_isZero⟩

/-- Ordinary dimension one bounds the mapped cohomology of this actual
lower-unbounded injective model above degree one. -/
lemma twoTorsion_lowerUnboundedModel_upper
    (R : InjectiveResolution (ModuleCat.of ℤ ℤ)) (i : ℤ) (hi : 1 < i) :
    IsZero (((twoTorsion.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (lowerUnboundedInjectiveModel (Injective.under (ModuleCat.of ℤ ℤ)) R)).homology i) := by
  apply twoTorsion.mappedInjectiveComplex_upper_isZero twoTorsion_dimensionLE_one _ 0
    (lowerUnboundedInjectiveModel_upper_isZero _ R) i
  simpa using hi

/-- The same genuinely lower-unbounded complex attains the mapped upper
bound, since its actual resolution summand retains nonzero first cohomology. -/
lemma twoTorsion_lowerUnboundedModel_one_not_isZero
    (R : InjectiveResolution (ModuleCat.of ℤ ℤ)) :
    ¬ IsZero (((twoTorsion.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (lowerUnboundedInjectiveModel (Injective.under (ModuleCat.of ℤ ℤ)) R)).homology 1) := by
  intro h
  let F := twoTorsion.mapHomologicalComplex (ComplexShape.up ℤ)
  have hR := isZero_homology_of_retract
    (F.map (biprod.inr : R.cochainComplex ⟶
      lowerUnboundedInjectiveModel (Injective.under (ModuleCat.of ℤ ℤ)) R))
    (F.map biprod.snd) (by rw [← Functor.map_comp]; simp [F]) 1 h
  exact twoTorsion_integerInjectiveModel_one_not_isZero R hR

end ModuleCat.OrdinaryRightDerivedAmplitude
