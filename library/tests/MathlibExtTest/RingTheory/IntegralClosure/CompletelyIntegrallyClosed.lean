/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.IntegralClosure.CompletelyIntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Int.Basic

/-! Tests for `MathlibExt.RingTheory.IsCompletelyIntegrallyClosed`.

* A domain is completely integrally closed exactly when the complete integral closure of $R$ in its
  fraction field is the image of $R$.
* Every field is completely integrally closed.
* The integers are completely integrally closed: they are Noetherian, so almost integral elements
  of $\mathbb{Q}$ are integral, and they are integrally closed. -/

open MathlibExt.RingTheory

namespace MathlibExtTest.RingTheory.IntegralClosure.CompletelyIntegrallyClosed

-- The definition says that the complete integral closure in the fraction field is the bottom.
example (R : Type) [CommRing R] [IsDomain R] :
    IsCompletelyIntegrallyClosed R ↔ completeIntegralClosure R (FractionRing R) = ⊥ := by
  rw [eq_bot_iff]
  refine ⟨fun h x hx => Algebra.mem_bot.2 (h x hx), fun h x hx => ?_⟩
  exact Algebra.mem_bot.1 (h hx)

-- Every field is completely integrally closed.
example (K : Type) [Field K] : IsCompletelyIntegrallyClosed K := by
  intro x _
  exact (IsFractionRing.surjective_iff_isField.2 (Field.toIsField K)) x

-- The integers are completely integrally closed.
example : IsCompletelyIntegrallyClosed ℤ := by
  intro x hx
  have hint : IsIntegral ℤ x := (isAlmostIntegral_iff_isIntegral (S := FractionRing ℤ)).1 hx
  exact IsIntegrallyClosed.isIntegral_iff.1 hint

end MathlibExtTest.RingTheory.IntegralClosure.CompletelyIntegrallyClosed
