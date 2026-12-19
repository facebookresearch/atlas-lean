/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.UniversalWittPDEnvelope
import Batteries.Tactic.Lint

open MathlibExt.RingTheory.SemiperfectWittPDEnvelopes
open WantedExt.RingTheory.SemiperfectCrystallinePeriodRings

noncomputable section

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] (hR : IsSemiperfect p R)

private abbrev A := universalWittPDEnvelope p R hR

-- The hull really has a unique map to every compatible PD algebra, not only to quotients.
example (B : PDAlgebra p R) (g : PDHom (A p R hR).algebra B) (x : WittRing p R) :
    g.hom ((A p R hR).algebra.scalars x) = B.scalars x ∧ g = (A p R hR).to B :=
  ⟨RingHom.congr_fun g.scalars x, (A p R hR).to_unique B g⟩

-- Evaluation into an arbitrary target commutes with divided powers of Witt kernel elements.
example (B : PDAlgebra p R) (x : WittRing p R) (hx : x ∈ reductionIdeal p R) (n : ℕ) :
    ((A p R hR).to B).hom
      ((A p R hR).algebra.dividedPowers.dpow n ((A p R hR).algebra.scalars x)) =
      B.dividedPowers.dpow n (B.scalars x) := by
  let f : PDHom (A p R hR).algebra B := (A p R hR).to B
  exact (f.dividedPowers.map_dpow ((A p R hR).algebra.kernel_mem (Ideal.mem_map_of_mem _ hx))).trans
    (congrArg (B.dividedPowers.dpow n) (RingHom.congr_fun f.scalars x))

-- Positive divided powers of every element of the full Witt kernel reduce to zero.
example (x : WittRing p R) (hx : x ∈ reductionIdeal p R) (n : ℕ) (hn : n ≠ 0) :
    (universalWittPDResidue p R hR (A p R hR)).equiv
      (Ideal.Quotient.mk (A p R hR).algebra.ideal
        ((A p R hR).algebra.dividedPowers.dpow n ((A p R hR).algebra.scalars x))) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ((A p R hR).algebra.dividedPowers.dpow_mem hn
    ((A p R hR).algebra.kernel_mem (Ideal.mem_map_of_mem _ hx))), map_zero]

-- The inverse identification recovers the class of any original Witt lift, for any hull.
example (U : UniversalEnvelope p R) (x : WittRing p R) :
    (universalWittPDResidue p R hR U).equiv.symm (reduction p R x) =
      Ideal.Quotient.mk U.algebra.ideal (U.algebra.scalars x) :=
  (universalWittPDResidue p R hR U).equiv.symm_apply_eq.mpr
    ((universalWittPDResidue p R hR U).coefficients x).symm

#print axioms universalWittPDEnvelope
#print axioms universalWittPDResidue
#lint only unusedArguments in MathlibExt.RingTheory.UniversalWittPDEnvelope
