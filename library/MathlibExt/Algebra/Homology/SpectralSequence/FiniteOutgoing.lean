/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import Mathlib.Algebra.Category.Grp.IsFinite
public import MathlibExt.Algebra.Category.Grp.DivisibleFinite
public import MathlibExt.Algebra.Homology.SpectralSequence.PageTermPersistence
meta import Lean.Elab.Tactic.Omega

/-!
# Divisible page terms with finite outgoing targets

A divisible term in a cohomological spectral sequence of abelian groups
persists if the possible incoming sources vanish and the possible
outgoing targets are finite on the starting page.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace CategoryTheory.SpectralSequence

open Limits

/-- A divisible term persists from page `s` when every possible incoming source
vanishes and every possible outgoing target is finite on page `s`.
Both differentials at the term vanish on every later page. -/
theorem pageX_iso_and_zero_differentials_of_finite_outgoing
    {r₀ s : ℤ} (E : CohomologicalSpectralSequence AddCommGrpCat.{u} r₀)
    (hs : r₀ ≤ s) (p q : ℤ) {A : AddCommGrpCat.{u}} [DivisibleBy A ℕ]
    (e : A ≅ (E.page s hs).X (p, q))
    (hIn : ∀ t : ℤ, s ≤ t → IsZero ((E.page s hs).X (p - t, q + t - 1)))
    (hOut : ∀ t : ℤ, s ≤ t → Finite ((E.page s hs).X (p + t, q + (1 - t))))
    (r : ℤ) (hsr : s ≤ r) (hr : r₀ ≤ r) :
    Nonempty ((E.page s hs).X (p, q) ≅ (E.page r hr).X (p, q)) ∧
      (∀ i : ℤ × ℤ, (E.page r hr).d (p, q) i = 0) ∧
      (∀ i : ℤ × ℤ, (E.page r hr).d i (p, q) = 0) := by
  refine E.pageX_iso_and_zero_differentials hs (p, q) ?_ ?_ r hsr hr
  · intro t hst i h
    change (i.1 + t, i.2 + (1 - t)) = (p, q) at h
    have hp : i.1 + t = p := congrArg (fun z : ℤ × ℤ => z.1) h
    have hq : i.2 + (1 - t) = q := congrArg (fun z : ℤ × ℤ => z.2) h
    have hi : i = (p - t, q + t - 1) := Prod.ext (by omega) (by omega)
    subst i
    exact hIn t hst
  · intro t hst ht i h f
    change (p + t, q + (1 - t)) = i at h
    subst i
    have hInitial : AddCommGrpCat.isFinite ((E.page s hs).X (p + t, q + (1 - t))) :=
      (AddCommGrpCat.prop_isFinite_iff _).mpr (hOut t hst)
    let _ : Finite ((E.page t ht).X (p + t, q + (1 - t))) :=
      (AddCommGrpCat.prop_isFinite_iff _).mp
        (E.prop_pageX_of_le AddCommGrpCat.isFinite _ hs hst ht hInitial)
    exact zero_of_epi_comp e.hom
      (AddCommGrpCat.hom_eq_zero_of_divisibleBy_of_finite (e.hom ≫ f))

end CategoryTheory.SpectralSequence
