/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CategoricalFourTermBoundaryLiftFibers
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The full Hom sequence of a transported four-term boundary

The native linear coyoneda functor sends the two mapped homology errors and the
transported boundary to a four-term sequence of Hom modules. The first arrow is monic
for every test object. A projective test object supplies both interior exactness and an
epic last arrow. Morphisms of test objects induce the original contravariant sequence maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ComposableArrows C 3} (hS : S.Exact) (H : C ⥤ D) [H.Additive]
  (P : D)

local notation "B" => hS.fourTermBoundaryTransport H
local notation "U" => cokernel (H.map (S.map' 0 1))
local notation "V" => kernel (H.map (S.map' 2 3))
local notation "H₁" => ((hS.sc' 0 1 2).map H).homology
local notation "H₂" => ((hS.sc' 1 2 3).map H).homology
local notation "a" => (hS.firstMappedHomologyKernelIso H).hom ≫ kernel.ι B
local notation "c" => cokernel.π B ≫ (hS.secondMappedHomologyCokernelIso H).inv
local notation "L" => (linearCoyoneda ℤ D).obj (Opposite.op P)

/-- Native linear coyoneda assembles the complete Hom boundary and its two homology errors. -/
def boundaryHomSequence : ComposableArrows (ModuleCat ℤ) 3 :=
  .mk₃ (L.map a) (L.map B) (L.map c)

/-- The original Hom sequence has zero adjacent composites for every test object. -/
theorem boundaryHomSequence_isComplex : (hS.boundaryHomSequence H P).IsComplex where
  zero i hi := by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · change L.map a ≫ L.map B = 0
      rw [← L.map_comp, Category.assoc, kernel.condition, comp_zero, L.map_zero]
    · change L.map B ≫ L.map c = 0
      rw [← L.map_comp, ← Category.assoc, cokernel.condition, zero_comp, L.map_zero]

/-- The first Hom error map is monic by the native first-homology kernel inclusion. -/
instance boundaryHomSequence_first_mono :
    Mono ((hS.boundaryHomSequence H P).map' 0 1) := by
  apply (ModuleCat.mono_iff_injective _).2
  intro f g h
  change f ≫ a = g ≫ a at h
  exact (cancel_mono a).1 h

/-- Exactness at the source Hom module follows from the universal kernel chart. -/
theorem boundaryHomSequence_first_exact :
    ((hS.boundaryHomSequence H P).sc (hS.boundaryHomSequence_isComplex H P) 0
      (by decide)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  ext z
  change (∃ x : P ⟶ H₁, x ≫ a = z) ↔ z ≫ B = 0
  constructor
  · rintro ⟨x, rfl⟩
    rw [Category.assoc, Category.assoc, kernel.condition, comp_zero, comp_zero]
  · intro hz
    refine ⟨kernel.lift B z hz ≫ (hS.firstMappedHomologyKernelIso H).inv, ?_⟩
    simp only [Category.assoc, Iso.inv_hom_id_assoc, kernel.lift_ι]

/-- Native contravariance of coyoneda gives the complete sequence map of a test-object morphism. -/
def boundaryHomSequence_precomp {Q : D} (f : Q ⟶ P) :
    hS.boundaryHomSequence H P ⟶ hS.boundaryHomSequence H Q := by
  let θ := (linearCoyoneda ℤ D).map f.op
  exact ComposableArrows.homMk₃ (θ.app H₁) (θ.app U) (θ.app V) (θ.app H₂)
    (θ.naturality a) (θ.naturality B) (θ.naturality c)

/-- Every term of the contravariant Hom sequence map is precomposition by the original map. -/
theorem boundaryHomSequence_precomp_app {Q : D} (f : Q ⟶ P) (i : Fin 4)
    (x : (hS.boundaryHomSequence H P).obj i) :
    ((hS.boundaryHomSequence_precomp H P f).app i) x = f ≫ x := by
  fin_cases i <;> rfl

section Projective

variable [Projective P]

/-- Exactness at the target Hom module is precisely the actual projective lift criterion. -/
theorem boundaryHomSequence_second_exact :
    ((hS.boundaryHomSequence H P).sc (hS.boundaryHomSequence_isComplex H P) 1
      (by decide)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  ext y
  change (∃ z : P ⟶ U, z ≫ B = y) ↔ y ≫ c = 0
  exact hS.projectiveBoundaryHomology_obstruction_iff H P y

/-- Projectivity makes the last Hom quotient epic by a native factor through the quotient map. -/
instance boundaryHomSequence_last_epi :
    Epi ((hS.boundaryHomSequence H P).map' 2 3) := by
  apply (ModuleCat.epi_iff_surjective _).2
  intro y
  refine ⟨Projective.factorThru y c, ?_⟩
  exact Projective.factorThru_comp y c

/-- A projective test object yields the full exact Hom boundary sequence. -/
theorem boundaryHomSequence_exact : (hS.boundaryHomSequence H P).Exact where
  toIsComplex := hS.boundaryHomSequence_isComplex H P
  exact i hi := by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · exact hS.boundaryHomSequence_first_exact H P
    · exact hS.boundaryHomSequence_second_exact H P

end Projective

end CategoryTheory.ComposableArrows.Exact
