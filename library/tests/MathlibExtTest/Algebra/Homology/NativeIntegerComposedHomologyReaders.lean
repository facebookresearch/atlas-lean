/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeExactConeHorizontalCoefficients
public import MathlibExtTest.Algebra.Homology.NativeIntegerConeSquareControls
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public meta import Mathlib.Tactic.NormNum

/-!
# Nonzero integer controls for composed exact homology readers

The original native integral cone of multiplication by four has actual homology
classes read by the published cyclic observation. The scalar six and negative
two actions are nonzero in that original homology. Applying the native exact
forgetful functor from integer modules to abelian groups, followed by the
identity coefficient, retains these nonzero maps through the two-stage native
homology comparison. The scalar two action also remains non-Epi.

These are concrete native complexes, maps, and coefficient functors. No homology
quotient model, expected comparison, projectivity, or flatness is assumed. All
original cone and observation providers are reused without copying their proofs.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.NativeIntegerComposedHomologyReaders

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.NativeConeSequence
open MathlibExtTest.NativeIntegerCone

/-- The first coefficient is the native functor taking an integer module to its
underlying abelian group. Native ModuleCat limit and colimit instances make it
exact; its actual maps are the underlying additive maps, and it is faithful. -/
abbrev underlyingGroups : V ⥤ AddCommGrpCat.{0} := forget₂ V AddCommGrpCat.{0}

/-- The actual two-stage coefficient first takes underlying abelian groups and
then applies their identity functor. This retains a distinct target category
for the original integral cone without selecting a homology model. -/
abbrev composedGroups : V ⥤ AddCommGrpCat.{0} := underlyingGroups ⋙ 𝟭 AddCommGrpCat.{0}

private theorem original_scalar_nonzero_of_residue (s : ℤ) (hs : (s : ZMod 4) ≠ 0) :
    H.map (scalarConeMap 4 s) ≠ 0 := by
  intro h
  have hz : ((unitClass 4 ≫ H.map (scalarConeMap 4 s)) ≫ observeClass 4) (1 : ℤ) = 0 := by
    simp only [h, comp_zero, zero_comp]
  have he := scalar_unit_one 4 s
  rw [hz] at he
  exact hs he.symm

/-- The actual scalar six action on the original native `H⁰(Cone(4))` is nonzero:
the published observation of its unit class is `6 : ZMod 4`, which is two. This
control uses the original cone and its actual observed class, without an Iso
identifying the whole homology object with a supplied quotient. -/
theorem original_scalar_six_nonzero : H.map (scalarConeMap 4 6) ≠ 0 :=
  original_scalar_nonzero_of_residue 6 (by norm_num)

/-- The actual scalar negative two action is nonzero on original cone homology.
Its observed unit class is `-2 : ZMod 4`, so the sign is retained on an actual
integer map while the nonzero result is proved by the literal cyclic readout. -/
theorem original_scalar_negative_two_nonzero : H.map (scalarConeMap 4 (-2)) ≠ 0 :=
  original_scalar_nonzero_of_residue (-2) (by norm_num)

private theorem composed_scalar_nonzero_of_residue (s : ℤ) (hs : (s : ZMod 4) ≠ 0) :
    homologyMap ((composedGroups.mapHomologicalComplex (.up ℤ)).map (scalarConeMap 4 s)) 0 ≠ 0 := by
  let r := ((Cone 4).sc 0).mapHomologyIso composedGroups
  have h := ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor V (.up ℤ) 0).map (scalarConeMap 4 s)) composedGroups
  change homologyMap
      ((composedGroups.mapHomologicalComplex (.up ℤ)).map (scalarConeMap 4 s)) 0 ≫ r.hom =
    r.hom ≫ underlyingGroups.map (H.map (scalarConeMap 4 s)) at h
  intro hz
  have hm : underlyingGroups.map (H.map (scalarConeMap 4 s)) = 0 := by
    apply (cancel_epi r.hom).1
    simpa only [hz, zero_comp, comp_zero] using h.symm
  apply original_scalar_nonzero_of_residue s hs
  apply underlyingGroups.map_injective
  simpa only [underlyingGroups.map_zero] using hm

/-- The actual degree-zero map of scalar six remains nonzero after the two
native exact coefficients. Native homology naturality and the earned comparison
Iso transfer it to the faithful image of the original nonzero homology map. -/
theorem composed_scalar_six_nonzero :
    homologyMap ((composedGroups.mapHomologicalComplex (.up ℤ)).map (scalarConeMap 4 6)) 0 ≠ 0 :=
  composed_scalar_nonzero_of_residue 6 (by norm_num)

/-- The actual degree-zero map of scalar negative two remains nonzero after
taking underlying groups and applying their identity coefficient. This control
exercises the original signed integer action through the native composed reader. -/
theorem composed_scalar_negative_two_nonzero :
    homologyMap ((composedGroups.mapHomologicalComplex (.up ℤ)).map
      (scalarConeMap 4 (-2))) 0 ≠ 0 :=
  composed_scalar_nonzero_of_residue (-2) (by norm_num)

private theorem underlying_scalar_two_not_epi :
    ¬ Epi (underlyingGroups.map (H.map (scalarConeMap 4 2))) := by
  intro h
  letI := h
  apply scalar_four_homology_not_epi
  refine ⟨?_⟩
  intro X a b hab
  apply underlyingGroups.map_injective
  apply (cancel_epi (underlyingGroups.map (H.map (scalarConeMap 4 2)))).1
  simpa only [← underlyingGroups.map_comp] using
    congrArg (fun t => underlyingGroups.map t) hab

/-- The scalar two map on the actual composed cone homology is non-Epi. If it
were Epi, the native comparison would make the image of the original scalar
two homology map Epi; faithfulness of the native underlying-group functor would
reflect that property, contradicting the published original non-Epi control. -/
theorem composed_scalar_two_not_epi :
    ¬ Epi (homologyMap ((composedGroups.mapHomologicalComplex (.up ℤ)).map
      (scalarConeMap 4 2)) 0) := by
  intro hm
  letI := hm
  let r := ((Cone 4).sc 0).mapHomologyIso composedGroups
  have h := ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor V (.up ℤ) 0).map (scalarConeMap 4 2)) composedGroups
  change homologyMap
      ((composedGroups.mapHomologicalComplex (.up ℤ)).map (scalarConeMap 4 2)) 0 ≫ r.hom =
    r.hom ≫ underlyingGroups.map (H.map (scalarConeMap 4 2)) at h
  have he : Epi (r.hom ≫ underlyingGroups.map (H.map (scalarConeMap 4 2))) := by
    rw [← h]
    infer_instance
  letI := he
  exact underlying_scalar_two_not_epi
    (epi_of_epi r.hom (underlyingGroups.map (H.map (scalarConeMap 4 2))))

/-- The two-stage homology comparison for the actual integral cone is the
underlying-group comparison followed by the native identity-stage comparison.
The equality is read at arbitrary integer degree `n`, preserving the original
cone and both actual coefficients rather than choosing a quotient model. -/
theorem composed_comparison (n : ℤ) :
    (((Cone 4).sc n).mapHomologyIso composedGroups).hom =
      (((((underlyingGroups.mapHomologicalComplex (.up ℤ)).obj (Cone 4)).sc n).
          mapHomologyIso (𝟭 AddCommGrpCat.{0})).hom) ≫
        (((Cone 4).sc n).mapHomologyIso underlyingGroups).hom := by
  simpa only [] using
    (ShortComplex.mapHomologyIso_comp_hom
      ((Cone 4).sc n) underlyingGroups (𝟭 AddCommGrpCat.{0}))

/-- Actual scalar source-map composition is retained on the mapped native
homology: apply scalar `s`, then scalar `t`, and read the corresponding product
of the two actual homology maps. Both integer actions and the original cone
remain explicit; the two-stage coefficient is the native exact functor above. -/
theorem composed_scalar_source_composition (s t : ℤ) :
    homologyMap ((composedGroups.mapHomologicalComplex (.up ℤ)).map
        (scalarConeMap 4 s ≫ scalarConeMap 4 t)) 0 =
      homologyMap ((composedGroups.mapHomologicalComplex (.up ℤ)).map (scalarConeMap 4 s)) 0 ≫
        homologyMap ((composedGroups.mapHomologicalComplex (.up ℤ)).map (scalarConeMap 4 t)) 0 := by
  rw [(composedGroups.mapHomologicalComplex (.up ℤ)).map_comp, homologyMap_comp]

/-- The actual zero scalar map becomes zero on the mapped native homology.
Together with the nonzero six and negative-two controls, this distinguishes
zero input maps from the retained nonzero original integer classes. -/
theorem composed_scalar_zero :
    homologyMap ((composedGroups.mapHomologicalComplex (.up ℤ)).map (scalarConeMap 4 0)) 0 = 0 := by
  simp only [scalarConeMap_eq, zero_smul, Functor.map_zero, homologyMap_zero]

end MathlibExtTest.NativeIntegerComposedHomologyReaders
