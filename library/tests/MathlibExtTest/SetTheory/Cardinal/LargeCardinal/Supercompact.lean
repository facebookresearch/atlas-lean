/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.SetTheory.Cardinal.Basic
import MathlibExt.SetTheory.Cardinal.LargeCardinal.Supercompact

open Cardinal MetaMathlibExt

namespace MathlibExtTest

-- The predicate unfolds to its defining property.
example (κ : Cardinal.{0}) :
    IsSupercompact.1 κ ↔ ℵ₀ < κ ∧ ∀ lam : Cardinal.{0}, κ ≤ lam →
      ∃ U : Ultrafilter (powersetCardLT κ lam), IsNormalFineUltrafilter U :=
  Iff.rfl

-- The bundled property is the same statement.
example (κ : Cardinal.{0}) :
    IsSupercompact.1 κ ↔ ℵ₀ < κ ∧ ∀ lam : Cardinal.{0}, κ ≤ lam →
      ∃ U : Ultrafilter (powersetCardLT κ lam), IsNormalFineUltrafilter U :=
  IsSupercompact.2 κ

-- `ℵ₀` is not supercompact: the definition asks for an uncountable cardinal.
example : ¬ IsSupercompact.1 ℵ₀ := fun h ↦ lt_irrefl _ ((IsSupercompact.2 ℵ₀).1 h).1

-- No finite cardinal is supercompact.
example (n : ℕ) : ¬ IsSupercompact.1 (n : Cardinal.{0}) := fun h ↦
  (lt_asymm natCast_lt_aleph0) ((IsSupercompact.2 _).1 h).1

-- A supercompact cardinal is measurable, so it is uncountable and carries a complete
-- nonprincipal ultrafilter on a set of its size.
example (κ : Cardinal.{0}) (h : IsSupercompact.1 κ) :
    ∃ (I : Type) (_ : #I = κ) (U : Ultrafilter I),
      CardinalInterFilter (U : Filter I) κ ∧ (U : Filter I) ≤ Filter.cofinite :=
  (isMeasurable_of_isSupercompact h).2

-- Contrapositive: a cardinal that is not measurable, such as `ℵ₀`, is not supercompact.
example : ¬ IsSupercompact.1 ℵ₀ := fun h ↦ lt_irrefl _ (isMeasurable_of_isSupercompact h).1

end MathlibExtTest
