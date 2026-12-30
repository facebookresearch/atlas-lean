/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DeligneSymbolsIndependent

open WantedExt.AlgebraicGeometry.DeligneSymbolModels
set_option linter.concreteInstances false
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.DeligneSymbolModels
open MathlibExt.AlgebraicGeometry.GlobalBoundedDeterminantModels
open MathlibExt.AlgebraicGeometry.RelativeDeterminantPairings

variable [MathlibExt.AlgebraicGeometry.FourierMukai.HasDerivedPullbacks.{0}]
  [MathlibExt.AlgebraicGeometry.FourierMukai.HasDerivedPushforwards.{0}]
  [MathlibExt.AlgebraicGeometry.AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  [∀ R : CommRingCat.{0},
    MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.ProjectiveSources R]

-- The range of all source sections has at most one member, without assuming existence.
example {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ)
    (scope : RelativeScope f n) (L : Fin (n + 1) → X.Modules)
    (I : DeterminantSources)
    (P : ∀ (R : CommRingCat.{0}) (a : Spec R ⟶ Y), Presentations f L R a)
    (D : DeligneLine I f n L P) (s : RegularTuple f n L) :
    (Set.range fun S : SymbolSources I f n L P D s ↦ S.sectionValue).Subsingleton := by
  rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩
  exact symbols_independent f n scope L I P D s S T
