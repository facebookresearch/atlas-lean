/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.Data.Int.Init

/-!
# Persistence of a spectral sequence term

A property closed under subobjects and quotients passes to later page terms.
At a fixed coordinate, zero source terms and the vanishing of every map from
the term to the outgoing targets give an isomorphism with each later page term,
with zero differentials at that term.
-/

@[expose] public section

set_option autoImplicit false

universe u v w

namespace CategoryTheory.SpectralSequence

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- At a fixed coordinate, a property closed under subobjects and quotients passes
from one page term to every later page term. -/
theorem prop_pageX_of_le (E : SpectralSequence C c r₀) (P : ObjectProperty C)
    [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]
    (pq : κ) {s r : ℤ} (hs : r₀ ≤ s) (hsr : s ≤ r) (hr : r₀ ≤ r)
    (h : P ((E.page s hs).X pq)) : P ((E.page r hr).X pq) := by
  have later : ∀ t : ℤ, s ≤ t → ∀ ht : r₀ ≤ t, P ((E.page t ht).X pq) :=
    Int.leInduction (motive := fun t _ => ∀ ht : r₀ ≤ t, P ((E.page t ht).X pq))
      (fun _ => h)
      (fun t hst ih _ => by
        have ht := le_trans hs hst
        let K := E.page t ht
        have hCycles : P (K.cycles pq) := P.prop_of_mono (K.iCycles pq) (ih ht)
        have hHomology : P (K.homology pq) := P.prop_of_epi (K.homologyπ pq) hCycles
        exact P.prop_of_epi (E.iso t (t + 1) pq rfl ht).hom hHomology)
  exact later r hsr hr

/-- Suppose each possible incoming source is zero on page `s`, and every map
from the term at `pq` on page `s` to a later outgoing target is zero.
Then that term persists at `pq`, with zero incoming and outgoing differentials. -/
theorem pageX_iso_and_zero_differentials (E : SpectralSequence C c r₀)
    {s : ℤ} (hs : r₀ ≤ s) (pq : κ)
    (hIn : ∀ t : ℤ, s ≤ t → ∀ i : κ, (c t).Rel i pq →
      IsZero ((E.page s hs).X i))
    (hOut : ∀ t : ℤ, s ≤ t → ∀ (ht : r₀ ≤ t) (i : κ), (c t).Rel pq i →
      ∀ f : (E.page s hs).X pq ⟶ (E.page t ht).X i, f = 0)
    (r : ℤ) (hsr : s ≤ r) (hr : r₀ ≤ r) :
    Nonempty ((E.page s hs).X pq ≅ (E.page r hr).X pq) ∧
      (∀ i : κ, (E.page r hr).d pq i = 0) ∧ (∀ i : κ, (E.page r hr).d i pq = 0) := by
  classical
  have incoming (t : ℤ) (hst : s ≤ t) (ht : r₀ ≤ t) (i : κ) :
      (E.page t ht).d i pq = 0 := by
    by_cases h : (c t).Rel i pq
    · exact (E.prop_pageX_of_le (IsZero (C := C)) i hs hst ht
        (hIn t hst i h)).eq_zero_of_src _
    · exact (E.page t ht).shape _ _ h
  have outgoing (t : ℤ) (hst : s ≤ t) (ht : r₀ ≤ t)
      (e : (E.page s hs).X pq ≅ (E.page t ht).X pq) (i : κ) :
      (E.page t ht).d pq i = 0 := by
    by_cases h : (c t).Rel pq i
    · exact zero_of_epi_comp e.hom (hOut t hst ht i h (e.hom ≫ (E.page t ht).d pq i))
    · exact (E.page t ht).shape _ _ h
  have later : ∀ t : ℤ, s ≤ t → ∀ ht : r₀ ≤ t,
      Nonempty ((E.page s hs).X pq ≅ (E.page t ht).X pq) :=
    Int.leInduction (motive := fun t _ => ∀ ht : r₀ ≤ t,
      Nonempty ((E.page s hs).X pq ≅ (E.page t ht).X pq))
      (fun _ => ⟨Iso.refl _⟩)
      (fun t hst ih _ => by
        have ht := le_trans hs hst
        obtain ⟨e⟩ := ih ht
        let K := E.page t ht
        let eCycles := K.iCyclesIso pq ((c t).next pq) rfl
          (outgoing t hst ht e ((c t).next pq))
        let eHomology := K.isoHomologyπ ((c t).prev pq) pq rfl
          (incoming t hst ht ((c t).prev pq))
        exact ⟨e ≪≫ eCycles.symm ≪≫ eHomology ≪≫ E.iso t (t + 1) pq rfl ht⟩)
  obtain ⟨e⟩ := later r hsr hr
  exact ⟨⟨e⟩, outgoing r hsr hr e, incoming r hsr hr⟩

end CategoryTheory.SpectralSequence
