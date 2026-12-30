/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SemiperfectCrystallineEvaluationMaps
import MathlibExt.AlgebraicGeometry.CompletedWittPDStages

/-!
# Factorization through a finite crystalline stage

At each positive exponent the hull maps onto the finite quotient of its completion.
This identifies the ideal on which divided power compatibility must be checked.
The statement retains semiperfectness of `R`, but the factorization needs no further
use of it once the hull, residue identification, and stages are supplied.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.RingTheory.SemiperfectWittPDEnvelopes
open MathlibExt.RingTheory.SemiperfectCrystallinePeriodRings
open MathlibExt.RingTheory.SemiperfectCrystallineResidues
open MathlibExt.AlgebraicGeometry.SemiperfectCrystallinePDStages
open MathlibExt.AlgebraicGeometry.SemiperfectCrystallineEvaluationMaps
open MathlibExt.AlgebraicGeometry.FullPDCrystallineTests

namespace WantedExt.AlgebraicGeometry.SemiperfectCrystallineEvaluation

set_option backward.isDefEq.respectTransparency false

/-- PD tests over the universal hull factor through the finite stages of $A_{\mathrm{cris}}$: let
$p$ be a prime, $R$ a semiperfect ring of characteristic $p$, $A$ the universal PD hull of
$W(R^\flat) \to R$ with its identification of residue ring with $R$, with divided powers on the
finite stages of $A_{\mathrm{cris}}$ (`PDStages`), and $B$ a full PD test over $A$ with
$p^{n+1} = 0$ in $B$. Then there is a morphism of PD tests from $B$ to the stage
$A_{\mathrm{cris}}/p^{n+1}$ whose ring map $A_{\mathrm{cris}}/p^{n+1} \to B$ is the one induced by
the structure map $A \to B$ (`TargetFactorization`). -/
public noncomputable def universalCrystallinePDTargetFactorization
    (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
    (_hR : IsSemiperfect p R) (A : UniversalEnvelope p R) (E : ResidueIdentification A)
    (P : PDStages p R A E)
    (B : MathlibExt.AlgebraicGeometry.FullPDCrystallineTests.Obj p
      (hullPDBase p R A) (baseScheme p R A E))
    (n : ℕ) (hn : (p : B.ring) ^ (n + 1) = 0) : TargetFactorization p R A E P B n hn := by
  let f : (finiteTest p R A E P n).ring →ₐ[A.algebra.ring] B.ring :=
    { __ := finiteTargetCoefficient p R A E B n hn
      commutes' := targetCoefficient_hull p R A E B n hn }
  have hdp : DividedPowers.IsDPMorphism (P.dividedPowers n) B.dividedPowers f.toRingHom := by
    apply DividedPowers.IsDPMorphism.of_comp A.algebra.dividedPowers _ _ _ _
      (finiteIdeal_eq_map p R A E n) (P.hull n)
    rw [show f.toRingHom.comp (finiteHullMap p R A n) = algebraMap A.algebra.ring B.ring from
      RingHom.ext f.commutes]
    exact B.baseCompatible
  refine ⟨⟨f, hdp, ?_⟩, rfl⟩
  -- Both residue points lie over the same isomorphism of base schemes.
  have : IsIso (baseScheme p R A E).hom := by
    change IsIso (Spec.map E.equiv.toCommRingCatIso.hom)
    infer_instance
  rw [← cancel_mono (baseScheme p R A E).hom, Category.assoc,
    (finiteTest p R A E P n).pointBase, B.pointBase, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (Ideal.Quotient.mk B.ideal) (f.commutes x)

end WantedExt.AlgebraicGeometry.SemiperfectCrystallineEvaluation
