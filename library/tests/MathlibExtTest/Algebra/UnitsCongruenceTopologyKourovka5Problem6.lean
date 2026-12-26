/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.UnitsCongruenceTopologyKourovka5Problem6
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Laurent

open MathlibExt.Algebra.UnitsCongruenceTopologyKourovka5Problem6Wanted

-- The Laurent variable is a unit of infinite order. No oddness condition on the index is needed.
example (H : Subgroup (LaurentPolynomial (ZMod 2))ˣ) [H.FiniteIndex] :
    ∃ I : Ideal (LaurentPolynomial (ZMod 2)), Finite (LaurentPolynomial (ZMod 2) ⧸ I) ∧
      (Units.map (Ideal.Quotient.mk I).toMonoidHom).ker ≤ H := by
  let R := LaurentPolynomial (ZMod 2)
  have : CharP R 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) R).injective 2
  have h : Algebra.FiniteType ℤ R :=
    Algebra.FiniteType.trans (S := ZMod 2) inferInstance inferInstance
  exact unitsProfiniteTopologyInduced_holds R h (by rw [ringChar.eq R 2]; decide) H inferInstance
