/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Valuation.FlatFiniteTypeLifting
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Polynomial.Basic

open Polynomial IsLocalRing

-- On the affine line we can supply an actual residue point, rather than assume the special
-- fibre is inhabited. A single lifted coordinate realizes every polynomial evaluation at it.
example (R K : Type*) [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [IsAlgClosed K] (a : ResidueField R) :
    ∃ r : R, ∀ f : R[X], residue R (f.eval r) = aeval a f := by
  obtain ⟨s, hs⟩ := ValuationRing.exists_algHom_lift_residue_of_flat_of_finiteType
    R K R[X] (aeval a)
  refine ⟨s X, fun f => ?_⟩
  have he : aeval (s X) = s := Polynomial.algHom_ext <| by simp
  rw [← Polynomial.coe_aeval_eq_eval (s X), he]
  exact hs f
