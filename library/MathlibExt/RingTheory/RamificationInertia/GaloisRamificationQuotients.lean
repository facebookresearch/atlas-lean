/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DiscreteValuationRing.InertiaAdjoinUniformizer
public import MathlibExt.RingTheory.DiscreteValuationRing.IntegralClosureComplete
public import MathlibExt.RingTheory.RamificationInertia.RamificationQuotientStructure
public import MathlibExt.RingTheory.RamificationInertia.RamificationQuotientUnits
public import MathlibExt.RingTheory.RamificationInertia.WildInertiaComplement
public import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.IsGaloisGroup.Basic
import Mathlib.RingTheory.Localization.Integral

/-!
# Ramification groups of a finite Galois extension of complete discretely valued fields

Let `A` be a complete discrete valuation ring with fraction field `K` and perfect residue field,
let `L / K` be a finite Galois extension, let `B` be the integral closure of `A` in `L` (a
discrete valuation ring, by `IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete`), on
which `G = Gal(L/K)` acts by restriction, and let `G_i = Ideal.ramificationGroup G 𝔪_B i` be the
lower ramification groups. This file proves, in this setting, the results of J.-M. Fontaine and
Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022),
§1.3.1, pp. 22–23, Proposition 1.62, Proposition 1.64 and Remark 1.65 (b).

The ramification API of `MathlibExt.RingTheory.RamificationInertia.RamificationQuotients` and of
the files built on it assumes that a uniformizer `ϖ` generates `B` as an algebra over a ring on
which `G_0` acts trivially. Here that hypothesis is derived, as in the proof of Proposition 1.62,
where Fontaine and Ouyang pass from `G` to `G_0` to reduce to a totally ramified extension, in
which a uniformizer of `L` generates its ring of integers as an algebra over that of `K`: the ring
`B ^ {G_0}` of invariants of the inertia group is a discrete valuation ring (derived here: it is a
valuation ring, as a quotient of two invariants that lies in `B` is invariant, and it is
noetherian, being an `A`-submodule of the finite `A`-module `B`), and
`Ideal.adjoin_uniformizer_eq_top_of_isInvariant_ramificationGroup_zero` applies over it.

## Main results

* `Ideal.mem_ramificationGroup_iff_uniformizerRatio_mem_principalUnits_of_isAdicComplete`: for
  `σ ∈ G_0` and `i ≥ 1`, `σ ∈ G_i` if and only if `σ(ϖ)/ϖ ∈ U_L^i` (Proposition 1.62).
* `Ideal.ramificationQuotientUnitsHom_injective_of_isAdicComplete`: the map
  `θ_i : G_i / G_{i+1} → U_L^i / U_L^{i+1}` is injective and does not depend on the uniformizer
  (Proposition 1.64, the map (1.34)).
* `Ideal.ramificationQuotient_structure_of_isAdicComplete`: the structure of the quotients
  `G_i / G_{i+1}` (Proposition 1.64 (1) and (2)).
* `Ideal.exists_isComplement'_ramificationGroup_one_of_isAdicComplete`: `G_1` is a normal
  `p`-subgroup of `G_0` of index prime to `p` with a cyclic complement, `G_0` is solvable, and so
  is `G` when the residue field of `K` is finite (Proposition 1.64 (3) and Remark 1.65 (b)).

Each is proved from a private version for discrete valuation rings `A ⊆ B` with `B` the integral
closure of `A` in `L`, assumed to be a discrete valuation ring, in place of the completeness of
`A`.
-/

@[expose] public section

open IsLocalRing IsDiscreteValuationRing

namespace Ideal

section Invariants

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] {G : Type*} [Group G] [MulSemiringAction G B]

/-- The invariants of a subgroup in a discrete valuation ring form a valuation ring: if
`a * c = b` with `a ≠ 0` and `a`, `b` invariant, then `c` is invariant. -/
private theorem valuationRing_fixedPoints (H : Subgroup G) [SMulCommClass H A B] :
    ValuationRing (FixedPoints.subalgebra A B H) := by
  have key : ∀ a b : FixedPoints.subalgebra A B H, (a : B) ≠ 0 → ∀ c : B, (a : B) * c = b →
      c ∈ FixedPoints.subalgebra A B H := by
    intro a b ha c hc σ
    have h1 : σ • ((a : B) * c) = (a : B) * c := by rw [hc]; exact b.2 σ
    rw [smul_mul', a.2 σ] at h1
    exact mul_left_cancel₀ ha h1
  refine { cond' := fun a b => ?_ }
  obtain ⟨c, hc⟩ := ValuationRing.cond (a : B) (b : B)
  by_cases ha : (a : B) = 0
  · by_cases hb : (b : B) = 0
    · exact ⟨0, Or.inl (Subtype.ext (by simp [hb]))⟩
    · exact ⟨0, Or.inr (Subtype.ext (by simp [ha]))⟩
  by_cases hb : (b : B) = 0
  · exact ⟨0, Or.inl (Subtype.ext (by simp [hb]))⟩
  rcases hc with hc | hc
  · exact ⟨⟨c, key a b ha c hc⟩, Or.inl (Subtype.ext hc)⟩
  · exact ⟨⟨c, key b a hb c hc⟩, Or.inr (Subtype.ext hc)⟩

/-- The invariants of a subgroup of a finite Galois group of `B` over a noetherian ring `A`, with
`B` a finite `A`-module, form a discrete valuation ring. -/
private theorem isDiscreteValuationRing_fixedPoints [IsNoetherianRing A] [Module.Finite A B]
    [Finite G] [IsGaloisGroup G A B] (H : Subgroup G) :
    IsDiscreteValuationRing (FixedPoints.subalgebra A B H) := by
  have hv := valuationRing_fixedPoints (A := A) (B := B) H
  have : IsNoetherianRing (FixedPoints.subalgebra A B H) := by
    have : IsNoetherian A (FixedPoints.subalgebra A B H) :=
      isNoetherian_of_injective (FixedPoints.subalgebra A B H).val.toLinearMap
        Subtype.val_injective
    exact isNoetherian_of_tower A this
  have hnf : ¬ IsField (FixedPoints.subalgebra A B H) := by
    intro hf
    have : Algebra.IsIntegral (FixedPoints.subalgebra A B H) B :=
      Algebra.IsInvariant.isIntegral _ B H
    exact IsDiscreteValuationRing.not_isField B
      ((Algebra.IsIntegral.isField_iff_isField Subtype.val_injective).mp hf)
  exact ((IsDiscreteValuationRing.TFAE _ hnf).out 1 2).mpr hv

/-- A uniformizer generates `B` over the invariants of the inertia group `G_0`, for a finite
Galois group `G` of `B` over a discrete valuation ring `A`, with `B` finite over `A`, the map
`A → B` local and the residue field extension separable. -/
private theorem adjoin_fixedPoints_eq_top [IsDomain A] [IsDiscreteValuationRing A]
    [Module.Finite A B] [Finite G] [IsGaloisGroup G A B] [IsLocalHom (algebraMap A B)]
    [Algebra.IsSeparable (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)] {ϖ : B}
    (hϖ : Irreducible ϖ) :
    Algebra.adjoin (FixedPoints.subalgebra A B (ramificationGroup G (maximalIdeal B) 0)) {ϖ} =
      ⊤ := by
  set H := ramificationGroup G (maximalIdeal B) 0
  have hdvr := isDiscreteValuationRing_fixedPoints (A := A) (B := B) H
  have hloc : IsLocalHom (algebraMap (FixedPoints.subalgebra A B H) B) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨u, hu⟩ := hx
    have hu' : (x : B) = u := hu.symm
    have hy : ((u⁻¹ : Bˣ) : B) ∈ FixedPoints.subalgebra A B H := by
      intro σ
      have h1 : σ • ((u⁻¹ : Bˣ) : B) * (u : B) = 1 := by
        rw [← hu', ← x.2 σ, ← smul_mul', hu', Units.inv_mul, smul_one]
      calc σ • ((u⁻¹ : Bˣ) : B) = σ • ((u⁻¹ : Bˣ) : B) * ((u : B) * ((u⁻¹ : Bˣ) : B)) := by simp
        _ = ((u⁻¹ : Bˣ) : B) := by rw [← mul_assoc, h1, one_mul]
    refine ⟨⟨x, ⟨_, hy⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · change (x : B) * ((u⁻¹ : Bˣ) : B) = 1
      rw [hu']
      simp
    · change ((u⁻¹ : Bˣ) : B) * (x : B) = 1
      rw [hu']
      simp
  have hlocA : IsLocalHom (algebraMap A (FixedPoints.subalgebra A B H)) := by
    have : IsLocalHom ((algebraMap (FixedPoints.subalgebra A B H) B).comp
        (algebraMap A (FixedPoints.subalgebra A B H))) := by
      rw [← IsScalarTower.algebraMap_eq]
      infer_instance
    exact isLocalHom_of_comp _ (algebraMap (FixedPoints.subalgebra A B H) B)
  have : Module.Finite (FixedPoints.subalgebra A B H) B :=
    Module.Finite.of_restrictScalars_finite A _ B
  have : Algebra.IsSeparable (IsLocalRing.ResidueField (FixedPoints.subalgebra A B H))
      (IsLocalRing.ResidueField B) :=
    Algebra.isSeparable_tower_top_of_isSeparable (IsLocalRing.ResidueField A) _ _
  exact adjoin_uniformizer_eq_top_of_isInvariant_ramificationGroup_zero G hϖ

end Invariants

section IntegralClosure

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  (A : Type*) {B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Algebra A K] [IsFractionRing A K] [PerfectField (IsLocalRing.ResidueField A)]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] [Algebra B L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L] [IsIntegralClosure B A L]
  [MulSemiringAction Gal(L/K) B] [SMulDistribClass Gal(L/K) B L]

omit [FiniteDimensional K L] [IsGalois K L] [IsDomain A] [IsDiscreteValuationRing A]
  [PerfectField (IsLocalRing.ResidueField A)] [IsDomain B] [IsDiscreteValuationRing B]
  [IsIntegralClosure B A L] [MulSemiringAction Gal(L/K) B] [SMulDistribClass Gal(L/K) B L] in
include K L in
private theorem faithfulSMul_of_isIntegralClosure : FaithfulSMul A B := by
  refine (faithfulSMul_iff_algebraMap_injective A B).mpr fun x y h => ?_
  have h2 := congrArg (algebraMap B L) h
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A K L] at h2
  exact IsFractionRing.injective A K ((algebraMap K L).injective h2)

omit [PerfectField (IsLocalRing.ResidueField A)] [IsDiscreteValuationRing B] in
private theorem isGaloisGroup_of_isIntegralClosure : IsGaloisGroup Gal(L/K) A B := by
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A L
  exact IsGaloisGroup.of_isFractionRing Gal(L/K) A B K L

/-- In the setting of this section, a uniformizer generates `B` over a subalgebra on which `G_0`
acts trivially. -/
private theorem exists_adjoin_eq_top_of_isIntegralClosure {ϖ : B} (hϖ : Irreducible ϖ) :
    ∃ (A₀ : Subalgebra A B) (_ : SMulCommClass (ramificationGroup Gal(L/K) (maximalIdeal B) 0)
      A₀ B), Algebra.adjoin A₀ {ϖ} = ⊤ := by
  have := faithfulSMul_of_isIntegralClosure (K := K) (L := L) A (B := B)
  have := isGaloisGroup_of_isIntegralClosure (K := K) (L := L) A (B := B)
  have : Module.Finite A B := IsIntegralClosure.finite A K L B
  have : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A L
  have : IsLocalHom (algebraMap A B) := Algebra.IsIntegral.isLocalHom A B
  have : Module.Finite (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) :=
    IsLocalRing.ResidueField.finite_of_module_finite
  have : Algebra.IsSeparable (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact ⟨_, inferInstance, adjoin_fixedPoints_eq_top (A := A) (G := Gal(L/K)) hϖ⟩

include A in
private theorem mem_ramificationGroup_iff_uniformizerRatio_mem_principalUnits_aux {ϖ : B}
    (hϖ : Irreducible ϖ) {σ : Gal(L/K)} (hσ : σ ∈ ramificationGroup Gal(L/K) (maximalIdeal B) 0)
    (i : ℕ) :
    (σ ∈ ramificationGroup Gal(L/K) (maximalIdeal B) i ↔
        (uniformizerRatio hϖ σ : B) - 1 ∈ maximalIdeal B ^ i) ∧
      ((uniformizerRatio hϖ σ : B) - 1 ∈ maximalIdeal B ^ i ↔
        uniformizerRatio hϖ σ ∈ principalUnits B i) := by
  obtain ⟨A₀, _, hgen⟩ := exists_adjoin_eq_top_of_isIntegralClosure (K := K) (L := L) A hϖ
  exact ⟨mem_ramificationGroup_iff_uniformizerRatio_sub_one_mem hϖ hgen hσ i,
    mem_principalUnits_iff.symm⟩

include A in
private theorem ramificationQuotientUnitsHom_injective_aux {ϖ : B} (hϖ : Irreducible ϖ)
    (n : ℕ) :
    Function.Injective (ramificationQuotientUnitsHom (G := Gal(L/K)) hϖ n) ∧
      ∀ {ϖ' : B} (hϖ' : Irreducible ϖ'),
        ramificationQuotientUnitsHom (G := Gal(L/K)) hϖ n =
          ramificationQuotientUnitsHom hϖ' n := by
  obtain ⟨A₀, _, hgen⟩ := exists_adjoin_eq_top_of_isIntegralClosure (K := K) (L := L) A hϖ
  refine ⟨ramificationQuotientUnitsHom_injective hϖ n hgen,
    fun hϖ' => QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun σ => ?_)⟩
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, ramificationQuotientUnitsHom_mk,
    ramificationGroupUnitsHom_eq hϖ hϖ']

include A in
private theorem ramificationQuotient_structure_aux {ϖ : B} (hϖ : Irreducible ϖ) (p : ℕ)
    [Fact p.Prime] [CharP (IsLocalRing.ResidueField B) p] :
    (IsCyclic (ramificationGroup Gal(L/K) (maximalIdeal B) 0 ⧸
        (ramificationGroup Gal(L/K) (maximalIdeal B) 1).subgroupOf
          (ramificationGroup Gal(L/K) (maximalIdeal B) 0)) ∧
      (Nat.card (ramificationGroup Gal(L/K) (maximalIdeal B) 0 ⧸
        (ramificationGroup Gal(L/K) (maximalIdeal B) 1).subgroupOf
          (ramificationGroup Gal(L/K) (maximalIdeal B) 0))).Coprime p ∧
      Function.Injective (ramificationQuotientZeroHom (G := Gal(L/K)) hϖ) ∧
      (ramificationQuotientZeroHom (G := Gal(L/K)) hϖ).range =
        rootsOfUnity (Nat.card (ramificationGroup Gal(L/K) (maximalIdeal B) 0 ⧸
          (ramificationGroup Gal(L/K) (maximalIdeal B) 1).subgroupOf
            (ramificationGroup Gal(L/K) (maximalIdeal B) 0))) (IsLocalRing.ResidueField B)) ∧
    ∀ n : ℕ, 1 ≤ n →
      (∀ x y : ramificationGroup Gal(L/K) (maximalIdeal B) n ⧸
          (ramificationGroup Gal(L/K) (maximalIdeal B) (n + 1)).subgroupOf
            (ramificationGroup Gal(L/K) (maximalIdeal B) n), x * y = y * x) ∧
      (∃ k : ℕ, Nat.card (ramificationGroup Gal(L/K) (maximalIdeal B) n ⧸
          (ramificationGroup Gal(L/K) (maximalIdeal B) (n + 1)).subgroupOf
            (ramificationGroup Gal(L/K) (maximalIdeal B) n)) = p ^ k) ∧
      ∃ (ι : Type) (_ : Fintype ι), Nonempty (ramificationGroup Gal(L/K) (maximalIdeal B) n ⧸
          (ramificationGroup Gal(L/K) (maximalIdeal B) (n + 1)).subgroupOf
            (ramificationGroup Gal(L/K) (maximalIdeal B) n) ≃* (ι → Multiplicative (ZMod p))) := by
  obtain ⟨A₀, _, hgen⟩ := exists_adjoin_eq_top_of_isIntegralClosure (K := K) (L := L) A hϖ
  exact ramificationQuotient_structure hϖ hgen p

private theorem exists_isComplement'_ramificationGroup_one_aux {ϖ : B} (hϖ : Irreducible ϖ)
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField B) p] :
    ((ramificationGroup Gal(L/K) (maximalIdeal B) 1).subgroupOf
          (ramificationGroup Gal(L/K) (maximalIdeal B) 0)).Normal ∧
      IsPGroup p ((ramificationGroup Gal(L/K) (maximalIdeal B) 1).subgroupOf
          (ramificationGroup Gal(L/K) (maximalIdeal B) 0)) ∧
      ((ramificationGroup Gal(L/K) (maximalIdeal B) 1).subgroupOf
          (ramificationGroup Gal(L/K) (maximalIdeal B) 0)).index.Coprime p ∧
      (∃ C : Subgroup (ramificationGroup Gal(L/K) (maximalIdeal B) 0),
        ((ramificationGroup Gal(L/K) (maximalIdeal B) 1).subgroupOf
          (ramificationGroup Gal(L/K) (maximalIdeal B) 0)).IsComplement' C ∧
        IsCyclic C ∧ (Nat.card C).Coprime p) ∧
      Group.IsSolvable (ramificationGroup Gal(L/K) (maximalIdeal B) 0) ∧
      (Finite (IsLocalRing.ResidueField A) → Group.IsSolvable Gal(L/K)) := by
  obtain ⟨A₀, _, hgen⟩ := exists_adjoin_eq_top_of_isIntegralClosure (K := K) (L := L) A hϖ
  have := faithfulSMul_of_isIntegralClosure (K := K) (L := L) A (B := B)
  have := isGaloisGroup_of_isIntegralClosure (K := K) (L := L) A (B := B)
  have : FaithfulSMul Gal(L/K) B := IsGaloisGroup.faithful (A := A)
  have : SMulCommClass Gal(L/K) A B := IsGaloisGroup.commutes
  have : Algebra.IsInvariant A B Gal(L/K) := IsGaloisGroup.isInvariant
  have : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A L
  have : IsLocalHom (algebraMap A B) := Algebra.IsIntegral.isLocalHom A B
  refine ⟨?_, (isPGroup_ramificationGroup_one hϖ hgen p).comap_of_injective _
      (Subgroup.subtype_injective _), coprime_card_ramificationQuotientZero hϖ hgen p,
    exists_isComplement'_ramificationGroup_one hϖ hgen p,
    isSolvable_ramificationGroup_zero hϖ hgen p, fun hfin => ?_⟩
  · rw [← ker_ramificationGroupZeroResidueHom (G := Gal(L/K)) hϖ hgen]
    exact MonoidHom.normal_ker _
  · have : Module.Finite A B := IsIntegralClosure.finite A K L B
    have := isSolvable_ramificationGroup_zero (G := Gal(L/K)) hϖ hgen p
    have : Finite (A ⧸ maximalIdeal A) := hfin
    have : Module.Finite (A ⧸ maximalIdeal A) (B ⧸ maximalIdeal B) :=
      module_finite_of_liesOver (maximalIdeal B) (maximalIdeal A)
    have : Finite (B ⧸ maximalIdeal B) := Module.finite_of_finite (A ⧸ maximalIdeal A)
    have : IsCyclic ((B ⧸ maximalIdeal B) ≃ₐ[A ⧸ maximalIdeal A] (B ⧸ maximalIdeal B)) := by
      let := Ideal.Quotient.field (maximalIdeal A)
      let := Ideal.Quotient.field (maximalIdeal B)
      exact FiniteField.instIsCyclicAlgEquivOfFinite _ _
    have : Group.IsSolvable
        ((B ⧸ maximalIdeal B) ≃ₐ[A ⧸ maximalIdeal A] (B ⧸ maximalIdeal B)) :=
      Group.isSolvable_of_comm IsCyclic.commGroup.mul_comm
    exact Group.isSolvable_of_ker_le_range (ramificationGroup Gal(L/K) (maximalIdeal B) 0).subtype
      ((IsLocalRing.quotientRamificationGroupZeroEquiv Gal(L/K) (maximalIdeal A)).toMonoidHom.comp
        (QuotientGroup.mk' _)) (by
          intro σ hσ
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulEquivClass.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hσ
          exact ⟨⟨σ, hσ⟩, rfl⟩)

end IntegralClosure

section Complete

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  (A : Type*) {B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [Algebra A K] [IsFractionRing A K]
  [PerfectField (IsLocalRing.ResidueField A)]
  [CommRing B] [IsDomain B] [Algebra A B] [Algebra B L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L] [IsIntegralClosure B A L]
  [MulSemiringAction Gal(L/K) B] [SMulDistribClass Gal(L/K) B L]

/-- **Higher ramification groups through a uniformizer** (Fontaine–Ouyang, §1.3.1, p. 22,
Proposition 1.62). Let `A` be a discrete valuation ring, complete for its maximal ideal, with
fraction field `K` and perfect residue field, let `L / K` be a finite Galois extension with group
`G = Gal(L/K)`, and let `B` be the integral closure of `A` in `L`, a discrete valuation ring by
`IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete`, on which `G` acts by ring
automorphisms compatibly with its action on `L`. Let `G_i` be the lower ramification groups at the
maximal ideal `𝔪_B`, `ϖ` a uniformizer of `B` and `U_L^i = 1 + 𝔪_B ^ i` for `i ≥ 1`. For
`σ ∈ G_0` and `i ≥ 1`, `σ ∈ G_i` if and only if `σ(ϖ)/ϖ ≡ 1 mod 𝔪_B ^ i`, if and only if
`σ(ϖ)/ϖ ∈ U_L^i`. The hypothesis `i ≥ 1` is the source's; the proof does not use it, as both
equivalences also hold for `i = 0`. -/
theorem mem_ramificationGroup_iff_uniformizerRatio_mem_principalUnits_of_isAdicComplete :
    haveI := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
    ∀ {ϖ : B} (hϖ : Irreducible ϖ) {σ : Gal(L/K)},
      σ ∈ ramificationGroup Gal(L/K) (maximalIdeal B) 0 → ∀ {i : ℕ}, 1 ≤ i →
        (σ ∈ ramificationGroup Gal(L/K) (maximalIdeal B) i ↔
            (uniformizerRatio hϖ σ : B) - 1 ∈ maximalIdeal B ^ i) ∧
          ((uniformizerRatio hϖ σ : B) - 1 ∈ maximalIdeal B ^ i ↔
            uniformizerRatio hϖ σ ∈ principalUnits B i) := by
  have := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
  intro ϖ hϖ σ hσ i _hi
  exact mem_ramificationGroup_iff_uniformizerRatio_mem_principalUnits_aux A hϖ hσ i

/-- **Embeddings of the quotients of the ramification filtration into the unit filtration**
(Fontaine–Ouyang, §1.3.1, p. 23, Proposition 1.64, the map (1.34) and its independence of the
uniformizer). In the setting of
`Ideal.mem_ramificationGroup_iff_uniformizerRatio_mem_principalUnits_of_isAdicComplete`, with
`U_L^0 = B^×` and `U_L^i = 1 + 𝔪_B ^ i` for `i ≥ 1`: for every `i ≥ 0` and every uniformizer
`ϖ`, the homomorphism `θ_i : G_i / G_{i+1} → U_L^i / U_L^{i+1}` induced by `σ ↦ σ(ϖ)/ϖ`
(`Ideal.ramificationQuotientUnitsHom`) is injective, and it is the same for every uniformizer. -/
theorem ramificationQuotientUnitsHom_injective_of_isAdicComplete :
    haveI := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
    ∀ {ϖ : B} (hϖ : Irreducible ϖ) (i : ℕ),
      Function.Injective (ramificationQuotientUnitsHom (G := Gal(L/K)) hϖ i) ∧
        ∀ {ϖ' : B} (hϖ' : Irreducible ϖ'),
          ramificationQuotientUnitsHom (G := Gal(L/K)) hϖ i =
            ramificationQuotientUnitsHom hϖ' i := by
  have := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
  intro ϖ hϖ i
  exact ramificationQuotientUnitsHom_injective_aux A hϖ i

/-- **Structure of the quotients of the ramification filtration** (Fontaine–Ouyang, §1.3.1,
p. 23, Proposition 1.64 (1) and (2)). In the setting of
`Ideal.mem_ramificationGroup_iff_uniformizerRatio_mem_principalUnits_of_isAdicComplete`, let the
residue field `k_L` of `B` have prime characteristic `p` and let `ϖ` be a uniformizer. Then:

1. `G_0 / G_1` is cyclic of order prime to `p`, and the embedding
   `θ_0 : G_0 / G_1 ↪ k_L^×`, `σ ↦ σ(ϖ)/ϖ mod 𝔪_B` (`Ideal.ramificationQuotientZeroHom`, which is
   `θ_0 : G_0 / G_1 → U_L^0 / U_L^1` followed by `U_L^0 / U_L^1 ≅ k_L^×`) maps it isomorphically
   onto the group `μ_N(k_L)` of `N`-th roots of unity, `N` the order of `G_0 / G_1`, a subgroup of
   the roots of unity of `k_L`;
2. for `i ≥ 1`, `G_i / G_{i+1}` is an abelian group of `p`-power order, isomorphic to a direct
   product of cyclic groups of order `p`. -/
theorem ramificationQuotient_structure_of_isAdicComplete :
    haveI := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
    ∀ {ϖ : B} (hϖ : Irreducible ϖ) (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField B) p],
      (IsCyclic (ramificationGroup Gal(L/K) (maximalIdeal B) 0 ⧸
          (ramificationGroup Gal(L/K) (maximalIdeal B) 1).subgroupOf
            (ramificationGroup Gal(L/K) (maximalIdeal B) 0)) ∧
        (Nat.card (ramificationGroup Gal(L/K) (maximalIdeal B) 0 ⧸
          (ramificationGroup Gal(L/K) (maximalIdeal B) 1).subgroupOf
            (ramificationGroup Gal(L/K) (maximalIdeal B) 0))).Coprime p ∧
        Function.Injective (ramificationQuotientZeroHom (G := Gal(L/K)) hϖ) ∧
        (ramificationQuotientZeroHom (G := Gal(L/K)) hϖ).range =
          rootsOfUnity (Nat.card (ramificationGroup Gal(L/K) (maximalIdeal B) 0 ⧸
            (ramificationGroup Gal(L/K) (maximalIdeal B) 1).subgroupOf
              (ramificationGroup Gal(L/K) (maximalIdeal B) 0))) (IsLocalRing.ResidueField B)) ∧
      ∀ i : ℕ, 1 ≤ i →
        (∀ x y : ramificationGroup Gal(L/K) (maximalIdeal B) i ⧸
            (ramificationGroup Gal(L/K) (maximalIdeal B) (i + 1)).subgroupOf
              (ramificationGroup Gal(L/K) (maximalIdeal B) i), x * y = y * x) ∧
        (∃ k : ℕ, Nat.card (ramificationGroup Gal(L/K) (maximalIdeal B) i ⧸
            (ramificationGroup Gal(L/K) (maximalIdeal B) (i + 1)).subgroupOf
              (ramificationGroup Gal(L/K) (maximalIdeal B) i)) = p ^ k) ∧
        ∃ (ι : Type) (_ : Fintype ι), Nonempty (ramificationGroup Gal(L/K) (maximalIdeal B) i ⧸
            (ramificationGroup Gal(L/K) (maximalIdeal B) (i + 1)).subgroupOf
              (ramificationGroup Gal(L/K) (maximalIdeal B) i) ≃*
                (ι → Multiplicative (ZMod p))) := by
  have := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
  intro ϖ hϖ p _ _
  exact ramificationQuotient_structure_aux A hϖ p

/-- **Wild inertia is a `p`-group with a cyclic complement in the inertia group**
(Fontaine–Ouyang, §1.3.1, p. 23, Proposition 1.64 (3) and Remark 1.65 (b)). In the setting of
`Ideal.mem_ramificationGroup_iff_uniformizerRatio_mem_principalUnits_of_isAdicComplete`, let the
residue field of `B` have prime characteristic `p`. Then the wild inertia group `G_1` is a normal
`p`-subgroup of the inertia group `G_0`, of index prime to `p`, and `G_0` is the semidirect
product of `G_1` with a subgroup `C`: a complement of `G_1` in `G_0` (`G_1 ∩ C = 1` and
`G_1 C = G_0`), cyclic and of order prime to `p`. In particular `G_0` is solvable, and so is `G`
when the residue field of `K` is finite. -/
theorem exists_isComplement'_ramificationGroup_one_of_isAdicComplete :
    haveI := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
    ∀ (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField B) p],
      ((ramificationGroup Gal(L/K) (maximalIdeal B) 1).subgroupOf
            (ramificationGroup Gal(L/K) (maximalIdeal B) 0)).Normal ∧
        IsPGroup p ((ramificationGroup Gal(L/K) (maximalIdeal B) 1).subgroupOf
            (ramificationGroup Gal(L/K) (maximalIdeal B) 0)) ∧
        ((ramificationGroup Gal(L/K) (maximalIdeal B) 1).subgroupOf
            (ramificationGroup Gal(L/K) (maximalIdeal B) 0)).index.Coprime p ∧
        (∃ C : Subgroup (ramificationGroup Gal(L/K) (maximalIdeal B) 0),
          ((ramificationGroup Gal(L/K) (maximalIdeal B) 1).subgroupOf
            (ramificationGroup Gal(L/K) (maximalIdeal B) 0)).IsComplement' C ∧
          IsCyclic C ∧ (Nat.card C).Coprime p) ∧
        Group.IsSolvable (ramificationGroup Gal(L/K) (maximalIdeal B) 0) ∧
        (Finite (IsLocalRing.ResidueField A) → Group.IsSolvable Gal(L/K)) := by
  have := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
  intro p _ _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  exact exists_isComplement'_ramificationGroup_one_aux A hϖ p

end Complete

end Ideal
