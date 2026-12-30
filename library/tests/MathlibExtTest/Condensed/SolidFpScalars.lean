/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Condensed.SolidFpScalars

/-! # Characteristic functions and Frobenius on local scalars -/

open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.Condensed.LocalSolidCoefficientModels
open MathlibExt.Condensed.SolidTorsionFrobeniusModels
open MathlibExt.Condensed.SolidFpScalarModels
open WantedExt.AlgebraicGeometry.SolidFrobeniusComparison

variable (p : ℕ) [Fact p.Prime] (P : AffineUntilting p) (π : Pseudouniformizer p P)
  (hdiv : π.element ∣ (p : P.pair.plus)) (hP : IsStrictlyTotallyDisconnected p P)

local instance discreteFp : TopologicalSpace (ZMod p) := ⊥

example (f : C(P.pair.toHuberPair.Space, ZMod p)) (hf : ∀ x, f x = 0 ∨ f x = 1) :
    ∃ e : P.pair.plus, e * e = e ∧
      (∀ x : P.pair.toHuberPair.Space, ¬ x.val.relation.vle (e : P.pair.ring) 0 ↔ f x = 1) ∧
      (localFpScalars p P π hdiv hP).map (ULift.up f) = reduction p P π (ULift.up e) :=
  (localFpScalars p P π hdiv hP).idempotents f hf

example (f : FpFunctions p P) :
    coefficientFrobenius p P π hdiv ((localFpScalars p P π hdiv hP).map f) =
      (localFpScalars p P π hdiv hP).map f :=
  DFunLike.congr_fun (frobenius_scalar_fixed p P π hdiv (localFpScalars p P π hdiv hP)) f

#print axioms localFpScalars
