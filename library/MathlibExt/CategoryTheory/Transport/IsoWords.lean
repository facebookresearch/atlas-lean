/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Transport.EqualityIsos

@[expose] public section

/-! # Chronological words of complete Isos with actual equality corridors -/

noncomputable section

namespace CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C]

/-- A region retains both actual boundaries and its entire chosen Iso. -/
abbrev IsoWordRegion (C : Type u) [Category.{v} C] := Σ a : C, Σ b : C, a ≅ b

/-- The complete chosen Iso supplies its actual two boundaries. -/
def isoWordRegionOf {a b : C} (E : a ≅ b) : IsoWordRegion C := ⟨a, b, E⟩

/-- The chronological word retains every chosen Iso, separated only by actual equalities. -/
def IsTransportedIsoWord {a b : C} (E : a ≅ b) : List (IsoWordRegion C) → Prop
  | [] => IsEqualityTransport E
  | R :: Rs => ∃ h : a = R.1, ∃ tail : R.2.1 ≅ b,
      E = eqToIso h ≪≫ R.2.2 ≪≫ tail ∧ IsTransportedIsoWord tail Rs

/-- A complete equality Iso is the actual empty word. -/
theorem isTransportedIsoWord_empty {a b : C} (E : a ≅ b) (hE : IsEqualityTransport E) :
    IsTransportedIsoWord E [] := hE

/-- A single arbitrary complete Iso has only its actual reflexive outside corridors. -/
theorem isTransportedIsoWord_single {a b : C} (E : a ≅ b) :
    IsTransportedIsoWord E [isoWordRegionOf E] := by
  change ∃ p : a = a, ∃ tail : b ≅ b,
    E = eqToIso p ≪≫ E ≪≫ tail ∧ IsEqualityTransport tail
  refine ⟨rfl, Iso.refl b, ?_, isEqualityTransport_refl b⟩
  apply Iso.ext
  change E.hom = 𝟙 a ≫ E.hom ≫ 𝟙 b
  rw [Category.comp_id, Category.id_comp]

/-- Chronological composition preserves every region of both words and their actual corridors. -/
theorem isTransportedIsoWord_trans {a b c : C} (E : a ≅ b) (U : b ≅ c)
    {Rs Ss : List (IsoWordRegion C)} (hE : IsTransportedIsoWord E Rs)
    (hU : IsTransportedIsoWord U Ss) : IsTransportedIsoWord (E ≪≫ U) (Rs ++ Ss) := by
  induction Rs generalizing a b with
  | nil =>
      rcases hE with ⟨p, rfl⟩
      cases p
      simpa only [List.nil_append, eqToIso_refl, Iso.refl_trans] using hU
  | cons R Rs ih =>
      rcases hE with ⟨p, tail, hE, hTail⟩
      refine ⟨p, tail ≪≫ U, ?_, ih tail U hTail hU⟩
      rw [hE]
      simp only [Iso.trans_assoc]

/-- The actual complete middle transport preserves both surrounding Iso words. -/
theorem isTransportedIsoWord_padded {a b c d : C}
    (E : a ≅ b) (K : b ≅ c) (U : c ≅ d)
    {Rs Ss : List (IsoWordRegion C)} (hE : IsTransportedIsoWord E Rs)
    (hK : IsEqualityTransport K) (hU : IsTransportedIsoWord U Ss) :
    IsTransportedIsoWord (E ≪≫ K ≪≫ U) (Rs ++ Ss) := by
  exact isTransportedIsoWord_trans E (K ≪≫ U) hE
    (isTransportedIsoWord_trans K U (isTransportedIsoWord_empty K hK) hU)

/-- Whole outer equality Isos retain every region of the complete middle word. -/
theorem isTransportedIsoWord_sandwich {a b c d : C}
    (E : a ≅ b) (K : b ≅ c) (U : c ≅ d)
    {Rs : List (IsoWordRegion C)} (hE : IsEqualityTransport E)
    (hK : IsTransportedIsoWord K Rs) (hU : IsEqualityTransport U) :
    IsTransportedIsoWord (E ≪≫ K ≪≫ U) Rs := by
  simpa only [List.nil_append, List.append_nil] using
    isTransportedIsoWord_trans E (K ≪≫ U) (isTransportedIsoWord_empty E hE)
      (isTransportedIsoWord_trans K U hK (isTransportedIsoWord_empty U hU))

/-- A complete chronological Iso word determines its whole Iso at the actual two boundaries. -/
theorem isTransportedIsoWord_unique {a b : C} {E U : a ≅ b}
    {Rs : List (IsoWordRegion C)} (hE : IsTransportedIsoWord E Rs)
    (hU : IsTransportedIsoWord U Rs) : E = U := by
  induction Rs generalizing a b with
  | nil =>
      rcases hE with ⟨p, hE⟩
      rcases hU with ⟨q, hU⟩
      exact hE.trans hU.symm
  | cons R Rs ih =>
      rcases hE with ⟨p, tailE, hE, hTailE⟩
      rcases hU with ⟨q, tailU, hU, hTailU⟩
      calc
        E = eqToIso p ≪≫ R.2.2 ≪≫ tailE := hE
        _ = eqToIso q ≪≫ R.2.2 ≪≫ tailU := by rw [ih hTailE hTailU]
        _ = U := hU.symm

/-- Changing the complete endpoint receivers retains the same whole chronological Iso word. -/
theorem isTransportedIsoWord_heq {a b a' b' : C} {E : a ≅ b} {U : a' ≅ b'}
    {Rs : List (IsoWordRegion C)} (ha : a = a') (hb : b = b')
    (hE : IsTransportedIsoWord E Rs) (hU : IsTransportedIsoWord U Rs) : HEq E U := by
  cases ha
  cases hb
  exact heq_of_eq (isTransportedIsoWord_unique hE hU)

end CategoryTheory
