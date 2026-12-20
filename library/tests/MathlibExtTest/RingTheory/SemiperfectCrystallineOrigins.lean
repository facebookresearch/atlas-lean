/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.SemiperfectCrystallinePeriodRings
import MathlibExt.RingTheory.WittVector.Frobenius

/-!
The full original Witt kernel, literal p-completion and literal p-localization
are retained. Finite evaluation is checked against the original hull and
Witt coefficients on every p-nilpotent target, including zero algebras.
The universal-envelope constructor is tested in `MathlibExtTest.RingTheory.UniversalWittPDEnvelope`.
-/

open MathlibExt.RingTheory.SemiperfectWittPDEnvelopes
open MathlibExt.RingTheory.SemiperfectCrystallinePeriodRings

noncomputable section

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
  (A : UniversalEnvelope p R)

example : WittRing p R = WittVector p (Perfection R p) := rfl

example : reductionIdeal p R = RingHom.ker (reduction p R) := rfl

example : Acris p R A =
    AdicCompletion (Ideal.span {(p : A.algebra.ring)}) A.algebra.ring := rfl

example : BcrisPlus p R A = Localization.Away (p : Acris p R A) := rfl

example (B : Type) [CommRing B] (f : A.algebra.ring →+* B)
    (n : ℕ) (hn : (p : B) ^ n = 0) (x : WittRing p R) :
    finiteEvaluation f n hn (wittToAcris p R A x) = f (A.algebra.scalars x) :=
  finiteEvaluation_witt f n hn x

example (B : Type) [CommRing B] [Subsingleton B] (f : A.algebra.ring →+* B)
    (x : A.algebra.ring) :
    finiteEvaluation f 0 (Subsingleton.elim _ _)
      (hullToAcris p R A x) = f x := finiteEvaluation_hull f 0 _ x

example (hR : IsSemiperfect p R) (F : HullFrobenius (A := A))
    (n : ℕ) (x : Acris p R A) :
    finiteProjection p R A n
        ((WantedExt.RingTheory.SemiperfectCrystallinePeriodRings.completedWittPDFrobenius
          (p := p) (R := R) (hR := hR) (A := A) (F := F)).hom x) =
      MathlibExt.RingTheory.AdicCompletionMaps.quotientMap
        (completionIdeal p R A) (completionIdeal p R A) F.hom F.completion_preserved n
        (finiteProjection p R A n x) :=
  RingHom.congr_fun
    ((WantedExt.RingTheory.SemiperfectCrystallinePeriodRings.completedWittPDFrobenius
      p R hR A F).projection n) x

open WantedExt.RingTheory.SemiperfectCrystallinePeriodRings

-- Check the constructed map on every divided power of a Witt element of the full kernel.
example (hR : IsSemiperfect p R) (x : WittRing p R) (hx : x ∈ reductionIdeal p R) (n : ℕ) :
    (universalWittPDFrobenius p R hR A).hom (A.algebra.dividedPowers.dpow n (A.algebra.scalars x)) =
      A.algebra.dividedPowers.dpow n (A.algebra.scalars (WittVector.frobenius x)) := by
  let F := universalWittPDFrobenius p R hR A
  have hx' := A.algebra.kernel_mem (Ideal.mem_map_of_mem A.algebra.scalars hx)
  exact (F.dividedPowers.map_dpow hx').trans
    (congrArg (A.algebra.dividedPowers.dpow n) (RingHom.congr_fun F.coefficients x))

example (hR : IsSemiperfect p R) (z : PadicInt p) :
    (universalWittPDFrobenius p R hR A).hom (A.algebra.scalars (padicScalars p R z)) =
      A.algebra.scalars (padicScalars p R z) := by
  have h := RingHom.congr_fun (universalWittPDFrobenius p R hR A).coefficients (padicScalars p R z)
  simpa only [RingHom.comp_apply, padicScalars, ← WittVector.map_frobenius,
    WittVector.frobenius_zmodp] using h

-- An identity map would also fix the p-adic scalars, but not lift Frobenius on a moved residue.
example (hR : IsSemiperfect p R) (E : ResidueIdentification A) (x : WittRing p R)
    (hx : reduction p R (WittVector.frobenius x) ≠ reduction p R x) :
    (universalWittPDFrobenius p R hR A).hom (A.algebra.scalars x) ≠ A.algebra.scalars x := by
  intro fixed
  apply hx
  rw [← E.coefficients, ← E.coefficients]
  have h := RingHom.congr_fun (universalWittPDFrobenius p R hR A).coefficients x
  exact congrArg (fun a => E.equiv (Ideal.Quotient.mk A.algebra.ideal a)) (h.symm.trans fixed)

#print axioms WantedExt.RingTheory.SemiperfectCrystallinePeriodRings.universalWittPDFrobenius
#print axioms MathlibExt.RingTheory.SemiperfectWittPDEnvelopes.reduction
#print axioms MathlibExt.RingTheory.SemiperfectWittPDEnvelopes.padicScalars
#print axioms MathlibExt.RingTheory.SemiperfectWittPDEnvelopes.UniversalEnvelope.to_unique
#print axioms MathlibExt.RingTheory.SemiperfectCrystallinePeriodRings.finite_kernel
#print axioms MathlibExt.RingTheory.SemiperfectCrystallinePeriodRings.finiteEvaluation_hull
#print axioms MathlibExt.RingTheory.SemiperfectCrystallinePeriodRings.finiteEvaluation_witt
