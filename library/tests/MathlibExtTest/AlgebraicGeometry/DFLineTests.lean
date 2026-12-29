/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFLineTests

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

-- Equality of all evaluations implies equality on the original open.
example {X : Scheme.{u}} {L : X.Modules} (hL : IsLineBundle L)
    {V : X.Opens} {s t : Γ(L, V)}
    (e : ∀ {Y : Scheme.{u}} (p : Y ⟶ X) h,
      TestSection.eval p h s = TestSection.eval p h t) : s = t :=
  TestSection.ext hL fun {Y} _ _ y => ⟨Y, 𝟙 Y, inferInstance, ⟨y, rfl⟩, e _ _⟩

-- Gluing all evaluations of a given section recovers it.
example {X : Scheme.{u}} {L : X.Modules} (hL : IsLineBundle L) (s : Γ(L, ⊤)) :
    ∃ t : Γ(L, ⊤), t = s ∧ ∀ {Y : Scheme.{u}} (p : Y ⟶ X),
      TestSection.eval p le_rfl t = TestSection.eval p le_rfl s := by
  let P {Y : Scheme.{u}} (p : Y ⟶ X) (u : TestSection L p) :=
    u = TestSection.eval p le_rfl s
  obtain ⟨t, ht⟩ := TestSection.glue (V := ⊤) P
    (fun {Y} _ _ y => ⟨Y, 𝟙 Y, inferInstance, ⟨y, rfl⟩, _, rfl⟩)
    (by rintro Y Z p _ rfl a; exact TestSection.res_eval _ _ _ _)
    (fun h k => Eq.trans h (Eq.symm k)) hL
  refine ⟨t, TestSection.ext hL ?_, fun p => ht p le_rfl _ rfl⟩
  exact fun {Y} p _ y => ⟨Y, 𝟙 Y, inferInstance, ⟨y, rfl⟩, ht _ _ _ rfl⟩
