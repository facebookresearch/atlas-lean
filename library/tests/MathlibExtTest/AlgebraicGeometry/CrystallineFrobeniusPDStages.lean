/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CrystallineFrobeniusPDStages

/-!
# Testing divided powers on finite crystalline thickenings

Let $R$ be semiperfect of prime characteristic $p$, and fix its universal Witt PD hull $A$ with
residue ring identified with $R$. Suppose $F_0$ lifts Witt Frobenius as a PD endomorphism of $A$
and induces the specified Frobenius on its completion. For `a ∈ A.algebra.ideal` and every stage
$m$, including zero, apply Frobenius to the $k$-th divided power of the image of $a$ and reduce
to stage zero. This gives the $k$-th divided power of the image of $F_0(a)$ there.
-/

namespace MathlibExtTest.AlgebraicGeometry.CrystallineFrobeniusPDStages

open MathlibExt.RingTheory.SemiperfectWittPDEnvelopes
open MathlibExt.RingTheory.SemiperfectCrystallinePeriodRings
open MathlibExt.RingTheory.SemiperfectCrystallineResidues
open MathlibExt.AlgebraicGeometry.PDCrystallineFrobeniusMaps
open WantedExt.AlgebraicGeometry.CrystallineFrobeniusNormalization

private theorem frobenius_transition_dpow (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
    (hR : IsSemiperfect p R) (A : UniversalEnvelope p R) (E : ResidueIdentification A)
    (F₀ : HullFrobenius (A := A)) (φ : CompletedFrobenius F₀) (m k : ℕ)
    (a : A.algebra.ring) (ha : a ∈ A.algebra.ideal) :
    let P := (crystallineFrobeniusPDStages p R hR A E F₀ φ).1
    finiteTransition p R A (Nat.zero_le m)
      (finiteFrobenius p R A F₀ φ m ((P.dividedPowers m).dpow k (finiteHullMap p R A m a))) =
      (P.dividedPowers 0).dpow k (finiteHullMap p R A 0 (F₀.hom a)) := by
  let S := crystallineFrobeniusPDStages p R hR A E F₀ φ
  change finiteTransition p R A (Nat.zero_le m) (finiteFrobenius p R A F₀ φ m
    ((S.1.dividedPowers m).dpow k (finiteHullMap p R A m a))) = _
  have hm := (Ideal.map_le_iff_le_comap.mp (S.1.hull m).ideal_comp) ha
  rw [(S.2.finitePD m).map_dpow hm, (S.1.transition (Nat.zero_le m)).map_dpow
    (Ideal.map_le_iff_le_comap.mp (S.2.finitePD m).ideal_comp hm), finiteFrobenius_hull]
  rfl

end MathlibExtTest.AlgebraicGeometry.CrystallineFrobeniusPDStages
