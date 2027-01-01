/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.CoherentHigherGTheoryLocalization

/-!
# Tests for Quillen's localization theorem for the coherent S-construction

The localization theorem on the spectrum of the integers, for the open subscheme where `2` is
invertible.
-/

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.CoherentGTheory
open WantedExt.AlgebraicGeometry.CoherentHigherGTheoryWanted

/-- Suppose that the restriction of sheaves of modules to open subschemes is additive and exact and
preserves finite presentation. The coherent sheaves on the spectrum of the integers which vanish
where `2` is invertible have an S-construction with the homotopy type of the homotopy fibre of the
restriction map. -/
example (hR : ∀ (Y : Scheme.{0}) (V : Y.Opens), RestrictionFinitePresentation Y V)
    (U : (Spec (.of ℤ)).Opens) (_ : U = PrimeSpectrum.basicOpen (2 : ℤ)) :
    Nonempty (ContinuousMap.HomotopyEquiv (supportedSpace (Spec (.of ℤ)) U)
      (homotopyFiber (@restriction (Spec (.of ℤ)) U (hR _ U)) (fpBase U))) :=
  let ⟨e, _⟩ := localization (Spec (.of ℤ)) U hR
  ⟨e⟩
