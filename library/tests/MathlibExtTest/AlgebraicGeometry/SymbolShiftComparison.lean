/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SymbolShiftComparison

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry
open DeligneSymbolModels FourierMukai

-- The two independent choices agree even on negative shifts.
set_option linter.concreteInstances false in
example [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
    (s t : DerivedFunctorShiftSources) {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ) :
    Functor.commShiftIso (derivedPushforward f) (self := s.pushforward f) (-(n : ℤ)) =
    Functor.commShiftIso (derivedPushforward f) (self := t.pushforward f) (-(n : ℤ)) ∧
    Functor.commShiftIso (derivedPullback f) (self := s.pullback f) (n : ℤ) =
    Functor.commShiftIso (derivedPullback f) (self := t.pullback f) (n : ℤ) := by
  rw [s.unique t]
  exact ⟨rfl, rfl⟩
