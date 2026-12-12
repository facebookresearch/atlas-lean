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

public import MathlibExt.CategoryTheory.Transport.IsoWords

@[expose] public section

/-! # Two arbitrary Isos between three actual equality transports -/

namespace CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C]

/-- The complete chronological paste retains both arbitrary Isos and only equality corridors. -/
def IsTransportedIsoPasting {a b p q r s : C} (E : a ≅ b) (U : p ≅ q) (V : r ≅ s) : Prop :=
  ∃ h₀ : a = p, ∃ h₁ : q = r, ∃ h₂ : s = b,
    E = eqToIso h₀ ≪≫ U ≪≫ eqToIso h₁ ≪≫ V ≪≫ eqToIso h₂

/-- Three actual equality corridors give the exact entire two-Iso pasting. -/
theorem isTransportedIsoPasting_of_corridors {a b p q r s : C}
    (E : a ≅ b) (U : p ≅ q) (V : r ≅ s)
    (C₀ : a ≅ p) (C₁ : q ≅ r) (C₂ : s ≅ b)
    (h₀ : IsEqualityTransport C₀) (h₁ : IsEqualityTransport C₁)
    (h₂ : IsEqualityTransport C₂)
    (hE : E = C₀ ≪≫ U ≪≫ C₁ ≪≫ V ≪≫ C₂) : IsTransportedIsoPasting E U V := by
  rcases h₀ with ⟨p, rfl⟩
  rcases h₁ with ⟨q, rfl⟩
  rcases h₂ with ⟨r, rfl⟩
  exact ⟨p, q, r, hE⟩

/-- The original two-Iso pasting is exactly its complete two-region chronological word. -/
theorem isTransportedIsoPasting_iff_word {a b p q r s : C}
    (E : a ≅ b) (U : p ≅ q) (V : r ≅ s) :
    IsTransportedIsoPasting E U V ↔
      IsTransportedIsoWord E [isoWordRegionOf U, isoWordRegionOf V] := by
  constructor
  · rintro ⟨h₀, h₁, h₂, hE⟩
    change ∃ hp : a = p, ∃ tail : q ≅ b,
      E = eqToIso hp ≪≫ U ≪≫ tail ∧
        ∃ hq : q = r, ∃ last : s ≅ b,
          tail = eqToIso hq ≪≫ V ≪≫ last ∧ IsEqualityTransport last
    refine ⟨h₀, eqToIso h₁ ≪≫ V ≪≫ eqToIso h₂, ?_,
      h₁, eqToIso h₂, rfl, isEqualityTransport_eqToIso h₂⟩
    simpa only [Iso.trans_assoc] using hE
  · intro hE
    change ∃ hp : a = p, ∃ tail : q ≅ b,
      E = eqToIso hp ≪≫ U ≪≫ tail ∧
        ∃ hq : q = r, ∃ last : s ≅ b,
          tail = eqToIso hq ≪≫ V ≪≫ last ∧ IsEqualityTransport last at hE
    rcases hE with ⟨h₀, tail, hE, h₁, last, hTail, hLast⟩
    rcases hLast with ⟨h₂, hLast⟩
    refine ⟨h₀, h₁, h₂, ?_⟩
    simpa only [hTail, hLast, Iso.trans_assoc] using hE

end CategoryTheory
