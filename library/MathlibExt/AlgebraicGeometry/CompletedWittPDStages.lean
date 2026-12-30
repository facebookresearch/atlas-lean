/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SemiperfectCrystallinePDStages
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
import MathlibExt.RingTheory.AdicCompletion.LocalRing

/-!
# Divided powers on the finite quotients of the completed Witt PD hull

The stages are the literal quotients of the $p$-adic completion by $p^{n+1}$, with their
entire residue kernels. We descend divided powers from the hull: completion does not change
these quotients, and compatibility with the divided powers on $p\mathbb{Z}_p$ makes every
positive power of $(p)$ a sub-PD-ideal. Neither freedom from $p$-torsion nor nilpotence of
the residue kernel is required. Semiperfectness enters in identifying the residue with $R$;
the descent itself uses the given identification.

## References

* [P. Scholze and J. Weinstein, *Moduli of p-divisible groups* (arXiv:1211.6357v2,
  Proposition 4.1.3 and Lemma 4.1.8)][scholzeweinstein2013moduli] (not read; unverified).
-/

set_option autoImplicit false

open MathlibExt.RingTheory.SemiperfectWittPDEnvelopes
open MathlibExt.RingTheory.SemiperfectCrystallinePeriodRings
open MathlibExt.RingTheory.SemiperfectCrystallineResidues

namespace MathlibExt.AlgebraicGeometry.SemiperfectCrystallinePDStages

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
  (A : UniversalEnvelope p R) (E : ResidueIdentification A)

-- The ideal of completion is principal, even when the full PD ideal is not finitely generated.
private theorem completedIdeal_pow_eq_ker (k : ℕ) :
    completedIdeal p R A ^ k = RingHom.ker (AdicCompletion.evalₐ (completionIdeal p R A) k) := by
  have hfg : (completionIdeal p R A).FG := Submodule.fg_span_singleton (p : A.algebra.ring)
  have hmap : (completionIdeal p R A).map (hullToAcris p R A) = completedIdeal p R A := by
    change (Ideal.span {(p : A.algebra.ring)}).map (hullToAcris p R A) = _
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rfl
  rw [AdicCompletion.ker_evalₐ_eq_map_pow _ hfg, Ideal.map_pow]
  exact congrArg (· ^ k) hmap.symm

public theorem finiteHullMap_surjective (n : ℕ) : Function.Surjective (finiteHullMap p R A n) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (completionIdeal p R A) (n + 1) x)
  refine ⟨a, Ideal.Quotient.eq.mpr ?_⟩
  rw [completedIdeal_pow_eq_ker, RingHom.sub_mem_ker_iff, hullToAcris,
    AdicCompletion.evalₐ_algebraMap, ha]

public theorem finiteIdeal_eq_map (n : ℕ) :
    finiteIdeal p R A E n = A.algebra.ideal.map (finiteHullMap p R A n) := by
  refine le_antisymm ?_ (hullIdeal_le_finiteIdeal p R A E n)
  intro y hy
  obtain ⟨x, rfl⟩ := finiteHullMap_surjective p R A n y
  apply Ideal.mem_map_of_mem
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply E.equiv.injective
  rw [map_zero]
  exact (finiteResidue_hull p R A E n x).symm.trans hy

public theorem finiteHullMap_subDPIdeal (n : ℕ) :
    A.algebra.dividedPowers.IsSubDPIdeal
      (RingHom.ker (finiteHullMap p R A n) ⊓ A.algebra.ideal) := by
  have hker : RingHom.ker (finiteHullMap p R A n) = completionIdeal p R A ^ (n + 1) := by
    ext x
    change Ideal.Quotient.mk _ (hullToAcris p R A x) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, completedIdeal_pow_eq_ker, RingHom.mem_ker,
      hullToAcris, AdicCompletion.evalₐ_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
  -- Take the image of (p) · (p)^n in the base PD ring ℤ_p, not of a power of the hull PD ideal.
  have hpow : A.algebra.dividedPowers.IsSubDPIdeal (completionIdeal p R A ^ (n + 1)) := by
    let I := Ideal.span {(p : PadicInt p)}
    have hI : (PadicInt.dividedPowers p).IsSubDPIdeal (I ^ (n + 1)) := by
      rw [pow_succ']
      exact (DividedPowers.SubDPIdeal.prod (hI := PadicInt.dividedPowers p) (I ^ n)).toIsSubDPIdeal
    simpa only [Ideal.map_pow, I, Ideal.map_span, Set.image_singleton, map_natCast, completionIdeal]
      using DividedPowers.isSubDPIdeal_map_of_isSubDPIdeal A.algebra.padicCompatible hI
  rwa [hker, inf_of_le_left hpow.isSubideal]

end MathlibExt.AlgebraicGeometry.SemiperfectCrystallinePDStages

namespace WantedExt.AlgebraicGeometry.SemiperfectCrystallinePDStages

open MathlibExt.AlgebraicGeometry.SemiperfectCrystallinePDStages

/-- **Divided powers on the finite stages of the crystalline period ring.** Let $p$ be a prime,
$R$ a semiperfect ring of characteristic $p$ (its Frobenius is surjective), $A$ the universal PD
hull of $W(R^\flat) \to R$, where $R^\flat$ is the inverse perfection of $R$ (`UniversalEnvelope`:
initial among the PD algebras under $W(R^\flat)$ whose PD ideal contains the kernel of
$W(R^\flat) \to R$ and whose divided powers are compatible with those of $p\mathbb{Z}_p$), and $E$
an identification of its residue ring with $R$ compatible with the Witt coefficients
(`ResidueIdentification`). Then there are divided powers on the kernel of the residue map
$A_{cris}/p^{n+1} → R$ for every $n$, where $A_{cris}$ is the $p$-adic completion of $A$, such that
the maps from $A$ and the transition maps $A_{cris}/p^{m+1} → A_{cris}/p^{n+1}$ for $n ≤ m$ are PD
morphisms (`PDStages`). -/
@[expose] public noncomputable def completedWittPDStages
    (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
    (hR : IsSemiperfect p R) (A : UniversalEnvelope p R) (E : ResidueIdentification A) :
    PDStages p R A E := by
  -- Keep the named argument of the semiperfect statement; E already supplies the residue.
  let _ := hR
  let γ (n : ℕ) := DividedPowers.Quotient.OfSurjective.dividedPowers A.algebra.dividedPowers
    (finiteHullMap_surjective p R A n) (finiteIdeal_eq_map p R A E n)
    (finiteHullMap_subDPIdeal p R A n)
  have hull (n : ℕ) : A.algebra.dividedPowers.IsDPMorphism (γ n) (finiteHullMap p R A n) :=
    DividedPowers.Quotient.OfSurjective.isDPMorphism _ _ _ _
  refine ⟨γ, hull, ?_⟩
  intro n m h
  apply DividedPowers.IsDPMorphism.of_comp _ _ _ _ _ (finiteIdeal_eq_map p R A E m) (hull m)
  rw [finiteTransition_hull]
  exact hull n

end WantedExt.AlgebraicGeometry.SemiperfectCrystallinePDStages
