/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.LowDegreeVanishing

/-! # Pointwise tests of the low-degree relative homology criteria -/

open CategoryTheory Limits AlgebraicTopology

universe u

variable (G : AddCommGrpCat.{u}) [Nontrivial G] (P : TopPair.{u})

-- Each point admits a path to the included subspace. The ambient space can be disconnected.
example (h : ∀ x : P.fst, ∃ a : P.snd, Joined (P.map a) x) :
    IsZero ((relativeSingularHomologyFunctor _ G 0).obj P) := by
  apply (isZero_relativeH0_iff_surjective_components G P).mpr
  intro c
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨a, ⟨p⟩⟩ := h x
  exact ⟨.mk a, ZerothHomotopy.sound p⟩

-- Two distinct path components of the subspace join up in the ambient space.
example {a b : P.snd} (hab : ¬ Joined a b) (hX : Joined (P.map a) (P.map b)) :
    ¬ IsZero ((relativeSingularHomologyFunctor _ G 1).obj P) := by
  intro hz
  have hi := ((isZero_relativeH1_iff_surjective_h1_and_injective_components G P).mp hz).2
  have he : ZerothHomotopy.mk a = .mk b := hi (ZerothHomotopy.sound hX.some)
  exact hab (Quotient.exact he)

-- A missed first homology class is a separate obstruction, without assumptions on components.
example (z : ((singularHomologyFunctor.{u} AddCommGrpCat.{u} 1).obj G).obj P.fst)
    (hz : ∀ y, ((singularHomologyFunctor.{u} AddCommGrpCat.{u} 1).obj G).map P.map y ≠ z) :
    ¬ IsZero ((relativeSingularHomologyFunctor _ G 1).obj P) := by
  intro h
  obtain ⟨y, hy⟩ := ((isZero_relativeH1_iff_surjective_h1_and_injective_components G P).mp h).1 z
  exact hz y hy
