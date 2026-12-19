/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSixTermCoefficientMaps
public import MathlibExtTest.Algebra.Homology.NativeIntegerConeSquareControls
public import Mathlib.CategoryTheory.EpiMono
public meta import Lean.Elab.Tactic.Omega

/-!
# A genuine noninvertible integer coefficient on an exact native cone sequence

Use the published original comparison multiplication by four on the native
integer single complex. The coefficient is the actual natural transformation
twice identity of the identity functor. Its six-term sequence map has a
nonzero, non-epic cone-homology component, detected through the earned
original-target reader and the original cyclic observation.

The identity coefficient functor is exact. No equality of its earned reader
with identity is assumed; the proof retains the actual reader and its Iso.

Source: actual exact coefficient-sequence transport and original integer cone controls.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open CochainComplex.NativeConeSequence
open MathlibExtTest.NativeIntegerCone

namespace MathlibExtTest.NativeIntegerExactConeSequence

/-- **The concrete mapped-identity four-cone sequence is a literal native five-arrow sequence.**

In `V = ModuleCat.{0} ℤ`, let `φ = comparison 4` be the actual native single
map of multiplication by four. Use the cochain image of `φ` under the identity
coefficient and its native cone. The five arrows are original homology,
inclusion, negative connecting shift-map and next-degree homology/inclusion,
starting at integer degree zero. No cone-homology model is supplied.

Source: native cochain cone and literal `ComposableArrows.mk₅`. -/
abbrev mappedFourSequence : ComposableArrows V 5 :=
  ComposableArrows.mk₅
    (homologyMap (((𝟭 V).mapHomologicalComplex (.up ℤ)).map (comparison 4)) 0)
    (homologyMap (mappingCone.inr (((𝟭 V).mapHomologicalComplex (.up ℤ)).map (comparison 4))) 0)
    ((HomologicalComplex.homologyFunctor V (.up ℤ) 0).shiftMap
      ((mappingCone.triangle (((𝟭 V).mapHomologicalComplex (.up ℤ)).map (comparison 4))).mor₃)
      0 1 (by omega))
    (homologyMap (((𝟭 V).mapHomologicalComplex (.up ℤ)).map (comparison 4)) 1)
    (homologyMap (mappingCone.inr (((𝟭 V).mapHomologicalComplex (.up ℤ)).map (comparison 4))) 1)

/-- **The original integer coefficient is twice the identity natural transformation.**

On the actual identity functor of integer modules, define `τ = 2 • 𝟙` using
the native preadditive natural-transformation group. Its component at each
module is the original twice-identity morphism; it is not assumed invertible.

Source: native integer action on the actual functor-category hom group. -/
def coefficientTwo : (𝟭 V) ⟶ (𝟭 V) := (2 : ℤ) • 𝟙 (𝟭 V)

/-- **The actual integer coefficient acts on the native mapped four-cone sequence.**

For original multiplication by four and `τ = 2 • 𝟙`, the proved exact
coefficient API gives a morphism of the actual six-term mapped-identity
sequence. The source, target and all six components are the actual native
homology objects and coefficient maps, without an expected sequence map.

Source: actual `exactConeSixTermCoefficientMap` at the identity exact functor. -/
def mappedFourCoefficient : mappedFourSequence ⟶ mappedFourSequence :=
  exactConeSixTermCoefficientMap (𝟭 V) (𝟭 V) coefficientTwo (comparison 4) 0

/-- **The actual four-cone sequence reader has the original integer cone-homology target.**

Its source is the cone-homology slot of `mappedFourSequence`; its target is
the original native degree-zero homology of `Cone 4`. Use the earned reader
for the exact identity coefficient, keeping its actual map rather than
assuming it is identity.

Source: original-target exact cone-homology transport. -/
def originalFourConeReader : mappedFourSequence.obj (2 : Fin 6) ⟶ H.obj (Cone 4) :=
  exactConeHomologyTransport (𝟭 V) (comparison 4) 0

/-- **The actual original-target four-cone reader is invertible.**

The identity coefficient preserves finite limits and colimits, so the
native cone and short-complex comparisons earn `IsIso originalFourConeReader`.
No identity formula or invertibility of the integer coefficient is assumed.

Source: the proved exact-cone reader Iso theorem. -/
theorem originalFourConeReader_isIso : IsIso originalFourConeReader :=
  exactConeHomologyTransport_isIso (𝟭 V) (comparison 4) 0

/-- **The actual mapped-identity four-cone sequence is exact.**

For original `comparison 4`, its cochain identity image has a distinguished
native cone triangle. The literal sequence starting at integer degree zero
is therefore exact. No expected exact row or bounded-complex hypothesis is supplied.

Source: native distinguished-cone six-term exactness. -/
theorem mappedFourSequence_exact : mappedFourSequence.Exact :=
  nativeConeSixTerm_exact (((𝟭 V).mapHomologicalComplex (.up ℤ)).map (comparison 4)) 0

/-- **The actual integer sequence coefficient retains the original nonzero scalar homology map.**

The cone component of `mappedFourCoefficient`, followed by its actual reader,
equals the reader followed by original `H.map (scalarConeMap 4 2)`. The
original map is twice identity on the actual four-cone homology; the equality
uses the earned sequence Iso and keeps its actual inverse components.

Source: original-target coefficient-sequence definition and original scalar reader. -/
theorem mappedFourCoefficient_cone_reader :
    mappedFourCoefficient.app (2 : Fin 6) ≫ originalFourConeReader =
      originalFourConeReader ≫ H.map (scalarConeMap 4 2) := by
  let e := exactConeSixTermTransportIso (𝟭 V) (comparison 4) 0
  have hi : e.inv.app (2 : Fin 6) ≫ originalFourConeReader = 𝟙 _ :=
    (e.app (2 : Fin 6)).inv_hom_id
  change (originalFourConeReader ≫ ((2 : ℤ) • 𝟙 (H.obj (Cone 4))) ≫
      e.inv.app (2 : Fin 6)) ≫ originalFourConeReader = _
  rw [scalarConeMap_homology]
  simp only [Category.assoc, hi, Category.comp_id]

/-- **The actual cone component of the integer sequence coefficient is nonzero.**

The original cyclic four-cone observation detects a nonzero scalar-two
homology map. The actual sequence-reader square and earned reader Iso
therefore force `mappedFourCoefficient.app 2 ≠ 0`; no nonzero class is assumed.

Source: original integer cone nonvanishing and actual reader cancellation. -/
theorem mappedFourCoefficient_cone_ne_zero : mappedFourCoefficient.app (2 : Fin 6) ≠ 0 := by
  letI := originalFourConeReader_isIso
  intro hz
  have h := mappedFourCoefficient_cone_reader
  rw [hz, zero_comp] at h
  apply scalar_four_homology_ne_zero
  apply (cancel_epi originalFourConeReader).1
  simpa only [comp_zero] using h.symm

/-- **The actual cone component of the integer sequence coefficient is not epic.**

The original scalar-two map on four-cone homology is not Epi, detected by
the actual cyclic residue observation. An epic sequence cone component
would make the reader followed by that map epic, hence the original scalar
map epic. The earned reader is used, with no identity-reader premise.

Source: original cyclic non-surjectivity and actual Epi composition criterion. -/
theorem mappedFourCoefficient_cone_not_epi : ¬ Epi (mappedFourCoefficient.app (2 : Fin 6)) := by
  letI := originalFourConeReader_isIso
  intro h
  letI : Epi (mappedFourCoefficient.app (2 : Fin 6)) := h
  have hc : Epi (originalFourConeReader ≫ H.map (scalarConeMap 4 2)) := by
    rw [← mappedFourCoefficient_cone_reader]
    infer_instance
  exact scalar_four_homology_not_epi
    ((epi_comp_iff_of_epi originalFourConeReader (H.map (scalarConeMap 4 2))).mp hc)

/-- **The actual nonzero integer sequence coefficient is not an isomorphism.**

An Iso of native six-term sequence morphisms has an Iso, hence Epi, at its
cone component. The proved original four-cone obstruction excludes this for
`mappedFourCoefficient`, despite exactness of its source and target sequences.

Source: actual cone-component non-epimorphism and native Iso component instances. -/
theorem mappedFourCoefficient_not_isIso : ¬ IsIso mappedFourCoefficient := by
  intro h
  letI : IsIso mappedFourCoefficient := h
  exact mappedFourCoefficient_cone_not_epi inferInstance

/-- **The original four comparison gives a genuine nontrivial exact-sequence coefficient control.**

The actual mapped-identity native sequence is exact, while its scalar-two
sequence morphism has a nonzero non-Epi cone component and is not Iso. All
objects come from the original integer single comparison and native cone,
with the earned original-target reader retained rather than assumed identity.

Source: the actual exact sequence and integer coefficient controls above. -/
theorem genuine_integer_exact_sequence_coefficient :
    mappedFourSequence.Exact ∧ mappedFourCoefficient.app (2 : Fin 6) ≠ 0 ∧
      ¬ Epi (mappedFourCoefficient.app (2 : Fin 6)) ∧ ¬ IsIso mappedFourCoefficient :=
  ⟨mappedFourSequence_exact, mappedFourCoefficient_cone_ne_zero,
    mappedFourCoefficient_cone_not_epi, mappedFourCoefficient_not_isIso⟩

end MathlibExtTest.NativeIntegerExactConeSequence
