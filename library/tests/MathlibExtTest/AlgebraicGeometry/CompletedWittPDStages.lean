/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CompletedWittPDStages
import MathlibExt.RingTheory.UniversalWittPDEnvelope
import Batteries.Tactic.Lint

open MathlibExt.RingTheory.SemiperfectWittPDEnvelopes
open MathlibExt.RingTheory.SemiperfectCrystallineResidues
open MathlibExt.AlgebraicGeometry.SemiperfectCrystallinePDStages
open WantedExt.RingTheory.SemiperfectCrystallinePeriodRings
open WantedExt.AlgebraicGeometry.SemiperfectCrystallinePDStages

noncomputable section

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] (hR : IsSemiperfect p R)
  (A : UniversalEnvelope p R) (E : ResidueIdentification A)

-- Use the constructed envelope and residue dictionary, including the first stage modulo p.
example (x : WittRing p R) (hx : x ∈ reductionIdeal p R) (k : ℕ) :
    let U := universalWittPDEnvelope p R hR
    let P := completedWittPDStages p R hR U (universalWittPDResidue p R hR U)
    (P.dividedPowers 0).dpow k (finiteHullMap p R U 0 (U.algebra.scalars x)) =
      finiteHullMap p R U 0 (U.algebra.dividedPowers.dpow k (U.algebra.scalars x)) := by
  intro U P
  exact (P.hull 0).dpow_comp _ (U.algebra.kernel_mem (Ideal.mem_map_of_mem _ hx))

-- Any element reducing to zero is allowed, not just a multiple of p.
example {n m : ℕ} (h : n ≤ m) (y : FiniteRing p R A m) (hy : finiteResidue p R A E m y = 0)
    (k : ℕ) :
    let P := completedWittPDStages (p := p) (R := R) (hR := hR) (A := A) (E := E)
    finiteTransition p R A h ((P.dividedPowers m).dpow k y) =
      (P.dividedPowers n).dpow k (finiteTransition p R A h y) := by
  intro P
  exact (P.transition h).map_dpow hy

-- Compatibility with the hull alone determines the operations on the entire finite ideal.
example (P : PDStages p R A E) (n : ℕ) :
    P.dividedPowers n = (completedWittPDStages p R hR A E).dividedPowers n :=
  DividedPowers.Quotient.OfSurjective.dividedPowers_unique A.algebra.dividedPowers
    (finiteHullMap_surjective p R A n) (finiteIdeal_eq_map p R A E n)
    (finiteHullMap_subDPIdeal p R A n) _ (P.hull n)

#print axioms finiteHullMap_surjective
#print axioms finiteIdeal_eq_map
#print axioms finiteHullMap_subDPIdeal
#print axioms completedWittPDStages
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.CompletedWittPDStages
