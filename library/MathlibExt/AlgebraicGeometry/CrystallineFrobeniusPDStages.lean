/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDCrystallineFrobeniusMaps
import MathlibExt.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
import Mathlib.RingTheory.WittVector.Frobenius

/-!
# Frobenius-compatible divided powers on finite crystalline thickenings

Let $R$ be a semiperfect ring of prime characteristic $p$. Fix the universal PD hull $A$ of
$W(R^\flat) \to R$ and an identification of its residue ring with $R$ on Witt coefficients.
Let $F_0$ be a PD endomorphism of $A$ lifting Witt Frobenius, and let $\varphi$ be its specified
extension to the $p$-adic completion $A_{\mathrm{cris}}$. At every level $n$, the residue kernel
of $A_{\mathrm{cris}}/p^{n+1} \to R$ has divided powers compatible with those on $A$ and with
the transition maps. The endomorphism induced by $\varphi$ preserves these divided powers and
acts on the residue ring by Frobenius.

## References

* [P. Scholze and J. Weinstein, *Moduli of p-divisible groups*
  (§4.1, Proposition 4.1.3)][scholze-weinstein-moduli-v2] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.CrystallineFrobeniusNormalization

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.RingTheory.SemiperfectWittPDEnvelopes
open MathlibExt.RingTheory.SemiperfectCrystallineResidues
open MathlibExt.RingTheory.SemiperfectCrystallinePeriodRings
open MathlibExt.AlgebraicGeometry.PDCrystallineFrobeniusMaps
open MathlibExt.AlgebraicGeometry.SemiperfectCrystallinePDStages
open MathlibExt.AlgebraicGeometry.FrobeniusGeometry

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
  (hR : IsSemiperfect p R) (A : UniversalEnvelope p R) (E : ResidueIdentification A)

private theorem map_completionIdeal_pow (k : ℕ) :
    ((completionIdeal p R A) ^ k).map (hullToAcris p R A) = (completedIdeal p R A) ^ k := by
  simp only [Ideal.map_pow, completionIdeal, completedIdeal, Ideal.map_span, Set.image_singleton,
    map_natCast]

private theorem finiteHullMap_surjective (n : ℕ) : Function.Surjective (finiteHullMap p R A n) := by
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨a, y, hy, rfl⟩ := AdicCompletion.exists_eq_algebraMap_add (completionIdeal p R A)
    (Submodule.fg_span_singleton _) (n + 1) x
  refine ⟨a, ?_⟩
  change Ideal.Quotient.mk _ (algebraMap A.algebra.ring (Acris p R A) a) =
    Ideal.Quotient.mk _ (_ + y)
  have hy' : y ∈ completedIdeal p R A ^ (n + 1) := map_completionIdeal_pow p R A _ ▸ hy
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hy', add_zero]

private theorem finiteHullMap_ker (n : ℕ) :
    RingHom.ker (finiteHullMap p R A n) = completionIdeal p R A ^ (n + 1) := by
  ext a
  change Ideal.Quotient.mk _ (hullToAcris p R A a) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, ← map_completionIdeal_pow, hullToAcris,
    ← AdicCompletion.ker_evalₐ_eq_map_pow (completionIdeal p R A) (Submodule.fg_span_singleton _),
    RingHom.mem_ker]
  change AdicCompletion.evalₐ _ _ (algebraMap A.algebra.ring (Acris p R A) a) = 0 ↔ _
  rw [AdicCompletion.evalₐ_algebraMap, Ideal.Quotient.eq_zero_iff_mem]

private theorem completionPow_subPD (n : ℕ) :
    A.algebra.dividedPowers.IsSubDPIdeal (completionIdeal p R A ^ (n + 1)) := by
  let I : Ideal (PadicInt p) := Ideal.span {(p : PadicInt p)}
  have h : (PadicInt.dividedPowers p).IsSubDPIdeal (I ^ (n + 1)) := by
    rw [pow_succ']
    exact (DividedPowers.SubDPIdeal.prod (hI := PadicInt.dividedPowers p) (I ^ n)).toIsSubDPIdeal
  simpa only [I, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast, completionIdeal]
    using DividedPowers.isSubDPIdeal_map_of_isSubDPIdeal A.algebra.padicCompatible h

private theorem finiteIdeal_eq_map (n : ℕ) :
    finiteIdeal p R A E n = A.algebra.ideal.map (finiteHullMap p R A n) := by
  refine le_antisymm ?_ (hullIdeal_le_finiteIdeal p R A E n)
  intro q hq
  obtain ⟨a, rfl⟩ := finiteHullMap_surjective p R A n q
  change finiteResidue p R A E n (finiteHullMap p R A n a) = 0 at hq
  rw [finiteResidue_hull] at hq
  exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp (E.equiv.map_eq_zero_iff.mp hq))

private theorem ker_inf_subPD (n : ℕ) :
    A.algebra.dividedPowers.IsSubDPIdeal
      (RingHom.ker (finiteHullMap p R A n) ⊓ A.algebra.ideal) := by
  have h := completionPow_subPD p R A n
  rwa [finiteHullMap_ker, inf_eq_left.mpr h.isSubideal]

variable (F₀ : HullFrobenius (A := A)) (φ : CompletedFrobenius F₀)

private theorem baseFrobenius_spec :
    baseFrobenius p R = Spec.map (CommRingCat.ofHom (frobenius R p)) := by
  apply ext_to_Spec
  change (Scheme.ΓSpecIso (.of R)).inv ≫ (baseFrobenius p R).appTop =
    (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map _).appTop
  rw [← Scheme.ΓSpecIso_inv_naturality]
  ext x
  let S := MathlibExt.AlgebraicGeometry.PDivisibleCartierGroupMaps.primeFieldBase p R
  let g := (Scheme.ΓSpecIso (.of R)).inv.hom x
  exact (absoluteFrobenius_pow_appTop_apply S.left p (isInCharacteristic_of_over S) 1 g).trans
    (by rw [pow_one]; exact (map_pow (Scheme.ΓSpecIso (.of R)).inv.hom x p).symm)

section

include hR

private theorem residue_frobenius (q : A.algebra.ring ⧸ A.algebra.ideal) :
    E.equiv (hullReductionFrobenius p R A F₀ q) = E.equiv q ^ p := by
  obtain ⟨w, hw⟩ := reduction_surjective hR (E.equiv q)
  replace hw := E.equiv.injective ((E.coefficients w).trans hw)
  subst q
  change E.equiv (Ideal.Quotient.mk _ (F₀.hom (A.algebra.scalars w))) = _
  have hw : F₀.hom (A.algebra.scalars w) = A.algebra.scalars (WittVector.frobenius w) :=
    RingHom.congr_fun F₀.coefficients w
  rw [hw, E.coefficients, E.coefficients]
  change Perfection.coeff R p 0 ((WittVector.frobenius w).coeff 0) = _
  rw [WittVector.coeff_frobenius_charP, map_pow]
  rfl

private theorem base_square :
    baseFrobenius p R ≫ (baseScheme p R A E).hom =
      (baseScheme p R A E).hom ≫
        Spec.map (CommRingCat.ofHom (hullReductionFrobenius p R A F₀)) := by
  rw [baseFrobenius_spec]
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun q ↦
    (residue_frobenius p R hR A E F₀ q).symm))

private theorem finite_square (P : PDStages p R A E) (n : ℕ)
    (hd : DividedPowers.IsDPMorphism (P.dividedPowers n) (P.dividedPowers n)
      (finiteFrobenius p R A F₀ φ n)) :
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap (finiteIdeal p R A E n)
      (finiteFrobenius p R A F₀ φ n) (Ideal.map_le_iff_le_comap.mp hd.ideal_comp))) ≫
      (finiteTest p R A E P n).point = (finiteTest p R A E P n).point ≫ baseFrobenius p R := by
  rw [baseFrobenius_spec]
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  obtain ⟨x, rfl⟩ := finiteResidue_surjective p R A E n r
  obtain ⟨a, rfl⟩ := finiteHullMap_surjective p R A n x
  apply (finiteResidueEquiv p R A E n).injective
  change (finiteResidueEquiv p R A E n) (Ideal.quotientMap _ _ (Ideal.map_le_iff_le_comap.mp hd.1)
    ((finiteResidueEquiv p R A E n).symm (finiteResidue p R A E n (finiteHullMap p R A n a)))) =
    (finiteResidueEquiv p R A E n) ((finiteResidueEquiv p R A E n).symm _)
  rw [RingEquiv.apply_symm_apply]
  rw [show (finiteResidueEquiv p R A E n).symm
      (finiteResidue p R A E n (finiteHullMap p R A n a)) =
      Ideal.Quotient.mk _ (finiteHullMap p R A n a) from
    RingHom.quotientKerEquivOfSurjective_symm_apply _ _]
  change finiteResidue p R A E n (finiteFrobenius p R A F₀ φ n (finiteHullMap p R A n a)) =
    finiteResidue p R A E n (finiteHullMap p R A n a) ^ p
  rw [finiteFrobenius_hull, finiteResidue_hull, finiteResidue_hull]
  exact residue_frobenius p R hR A E F₀ (Ideal.Quotient.mk _ a)

end

/-- Divided powers on the finite stages of $A_{\mathrm{cris}}$ compatible with Frobenius: let $p$ be
a prime, $R$ a semiperfect ring of characteristic $p$, $A$ the universal PD hull of
$W(R^\flat) \to R$ with its identification of residue ring with $R$, $F_0$ a PD endomorphism of $A$
lifting the Witt vector Frobenius, and φ its completion on $A_{\mathrm{cris}}$. Then there are
divided powers on the kernel of each $A_{\mathrm{cris}}/p^{n+1} \to R$, compatible with those of $A$
and with the transition maps (`PDStages`), for which φ induces PD endomorphisms of all these stages
compatible with the Frobenius of $R$ (`Compatibility`). -/
public def crystallineFrobeniusPDStages
    (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
    (hR : IsSemiperfect p R) (A : UniversalEnvelope p R) (E : ResidueIdentification A)
    (F₀ : HullFrobenius (A := A)) (φ : CompletedFrobenius F₀) :
    {P : PDStages p R A E // Compatibility p R A E P F₀ φ} := by
  let d (n : ℕ) : {D : DividedPowers (finiteIdeal p R A E n) //
      A.algebra.dividedPowers.IsDPMorphism D (finiteHullMap p R A n)} :=
    ⟨_, DividedPowers.Quotient.OfSurjective.isDPMorphism _
      (by exact finiteHullMap_surjective p R A n) (by exact finiteIdeal_eq_map p R A E n)
      (by exact ker_inf_subPD p R A n)⟩
  let P : PDStages p R A E := {
    dividedPowers := fun n ↦ (d n).1
    hull := fun n ↦ (d n).2
    transition := fun {n m} h ↦ DividedPowers.IsDPMorphism.of_comp _ _ _ _ _
      (by exact finiteIdeal_eq_map p R A E m) (d m).2 (by
        rw [finiteTransition_hull]
        exact (d n).2) }
  have pd (n : ℕ) : DividedPowers.IsDPMorphism (P.dividedPowers n) (P.dividedPowers n)
      (finiteFrobenius p R A F₀ φ n) := by
    apply DividedPowers.IsDPMorphism.of_comp _ _ _ _ _
      (by exact finiteIdeal_eq_map p R A E n) (P.hull n)
    have square : (finiteFrobenius p R A F₀ φ n).comp (finiteHullMap p R A n) =
        (finiteHullMap p R A n).comp F₀.hom := RingHom.ext (finiteFrobenius_hull p R A F₀ φ n)
    rw [square]
    exact (P.hull n).comp _ F₀.dividedPowers
  exact ⟨P, by
    exact ⟨base_square p R hR A E F₀, pd,
      fun n ↦ finite_square p R hR A E F₀ φ P n (pd n)⟩⟩

end WantedExt.AlgebraicGeometry.CrystallineFrobeniusNormalization
