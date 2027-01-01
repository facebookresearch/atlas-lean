/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.DifferentRamificationForms
public import MathlibExt.RingTheory.DiscreteValuationRing.RamificationFiltration

/-!
# The different in a tower through the upper numbering

Let `L ⊇ M ⊇ K` be finite Galois extensions of `K`, with discrete valuation rings
`𝒪_K = A ⊆ 𝒪_M = C ⊆ 𝒪_L = B` with separable residue field extensions over `A`, in Mathlib's
setting of `differentIdeal` with Galois groups of `B` and of `C` over `A` (`IsGaloisGroup`). With
the formula (1.54) for `L / K` and `M / K`, from
`MathlibExt.RingTheory.RamificationInertia.DifferentRamificationForms`, and the transitivity of the
different, this file proves Fontaine–Ouyang, *Theory of p-adic Galois Representations*,
Corollary 1.83, (1.55):

`v_K(𝔇_{L/M}) = ∫_{-1}^{∞} (|Gal(M/K)^v|⁻¹ - |Gal(L/K)^v|⁻¹) dv`,

where `v_K` is the valuation of `L` extending the normalized valuation of `K`.

## Main result

* `IsDiscreteValuationRing.toNat_emultiplicity_differentIdeal_tower_div_eq_integral`: (1.55).

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.3.5,
  p. 31, Corollary 1.78; p. 32, Corollary 1.83, formula (1.55), and its proof.
-/

@[expose] public section

open IsLocalRing MeasureTheory

attribute [local instance] FractionRing.liftAlgebra

namespace IsDiscreteValuationRing

-- The separability of `L / K` gives that of the fraction fields of `B` over `A`, for Mathlib's
-- transitivity of the different.
private theorem isSeparable_fractionRing {A K L B : Type*} [CommRing A] [Field K] [CommRing B]
    [Field L] [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsDomain A] [IsFractionRing A K]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L] [IsDomain B]
    [Module.IsTorsionFree A B] :
    Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  let e₁ : K ≃+* FractionRing A := (FractionRing.algEquiv A K).symm.toRingEquiv
  let e₂ : L ≃+* FractionRing B := (FractionRing.algEquiv B L).symm.toRingEquiv
  refine Algebra.IsSeparable.of_equiv_equiv e₁ e₂ ?_
  refine IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a => ?_)
  have h1 : e₁ (algebraMap A K a) = algebraMap A (FractionRing A) a :=
    (FractionRing.algEquiv A K).symm.commutes a
  have h2 : e₂ (algebraMap B L (algebraMap A B a)) =
      algebraMap B (FractionRing B) (algebraMap A B a) :=
    (FractionRing.algEquiv B L).symm.commutes _
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
  rw [h1, ← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A B L, h2,
    ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B),
    ← IsScalarTower.algebraMap_apply A B (FractionRing B)]

variable {A C B : Type*} (K M L : Type*) [CommRing A] [CommRing C] [CommRing B] [Field K]
  [Field M] [Field L] [Algebra A K] [Algebra A C] [Algebra A B] [Algebra C B] [Algebra A M]
  [Algebra A L] [Algebra C M] [Algebra B L] [Algebra K M] [Algebra K L]
  [IsScalarTower A C B] [IsScalarTower A K M] [IsScalarTower A C M] [IsScalarTower A K L]
  [IsScalarTower A B L] [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K]
  [FiniteDimensional K M] [Algebra.IsSeparable K M] [IsIntegralClosure C A M]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
  [IsDomain C] [IsDiscreteValuationRing C] [Module.IsTorsionFree A C]
  [IsLocalHom (algebraMap A C)] [Module.Finite A C]
  [Algebra.HasSeparableResidueFieldsAt A C (maximalIdeal A)]
  [IsDomain B] [IsDiscreteValuationRing B] [Module.IsTorsionFree A B]
  [IsLocalHom (algebraMap A B)] [Module.Finite A B]
  [Algebra.HasSeparableResidueFieldsAt A B (maximalIdeal A)]
  [Module.IsTorsionFree C B] [IsLocalHom (algebraMap C B)] [Module.Finite C B]
  (G Q : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
  [Group Q] [Finite Q] [MulSemiringAction Q C] [IsGaloisGroup Q A C]

include K M L in
/-- **The different in a tower through the upper numbering** (Fontaine–Ouyang, Corollary 1.83,
(1.55)). Let `L ⊇ M ⊇ K` be fields with `L / K` and `M / K` finite Galois with groups `G` and `Q`,
in Mathlib's setting of `differentIdeal`: `A` a discrete valuation ring with fraction field `K`,
`C` and `B` the integral closures of `A` in `M` and in `L`, discrete valuation rings with
`A ⊆ C ⊆ B`, finite flat with local structure maps, with separable residue field extensions over
`A`, and `G`, `Q` finite Galois groups of `B` and `C` over `A` (`IsGaloisGroup`). Let `v_K` be the
valuation of `L` extending the normalized valuation of `K`, so that `v_K(𝔇_{L/M})` is the exponent
of `𝔪_B` in the different of `B` over `C` divided by the ramification index `e_{L/K}` of `B` over
`A`. Then

`v_K(𝔇_{L/M}) = ∫_{-1}^{∞} (|Gal(M/K)^v|⁻¹ - |Gal(L/K)^v|⁻¹) dv`,

with `Gal(M/K)^v = upperRamificationGroup Q 𝔪_C v` and
`Gal(L/K)^v = upperRamificationGroup G 𝔪_B v`, and the integral over `(-1, ∞)`. The result holds
without assuming `K` complete or its residue field perfect, only the separability of the residue
field extensions. -/
theorem toNat_emultiplicity_differentIdeal_tower_div_eq_integral :
    ((emultiplicity (maximalIdeal B) (differentIdeal C B)).toNat : ℝ) /
        (maximalIdeal B).ramificationIdx A =
      ∫ v in Set.Ioi (-1 : ℝ),
        ((Nat.card (Ideal.upperRamificationGroup Q (maximalIdeal C) v) : ℝ)⁻¹ -
          (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹) := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite Q
  have : FaithfulSMul G B := IsGaloisGroup.faithful A
  have : FaithfulSMul Q C := IsGaloisGroup.faithful A
  -- (1.54) for `L / K` and for `M / K`
  obtain ⟨⟨x, hx⟩, hallB⟩ :=
    different_ramification_properties_of_separable_residueField (A := A) (B := B) (G := G) K L
  obtain ⟨⟨y, hy⟩, hallC⟩ :=
    different_ramification_properties_of_separable_residueField (A := A) (B := C) (G := Q) K M
  have hL := (hallB x hx).2.2.2.2
  have hM := (hallC y hy).2.2.2.2
  -- the transitivity of the different
  have : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
    isSeparable_fractionRing (K := K) (L := L)
  have : Algebra.IsSeparable (FractionRing A) (FractionRing C) :=
    isSeparable_fractionRing (K := K) (L := M)
  have htr := differentIdeal_eq_differentIdeal_mul_differentIdeal A C B
  have hAB : differentIdeal A B ≠ ⊥ := differentIdeal_ne_bot
  have hAC : differentIdeal A C ≠ ⊥ := differentIdeal_ne_bot
  have hCB : differentIdeal C B ≠ ⊥ := fun h => hAB (by rw [htr, h, Ideal.bot_mul])
  have hmapAC : (differentIdeal A C).map (algebraMap C B) ≠ ⊥ := fun h => hAB (by
    rw [htr, h, Ideal.mul_bot])
  have hprime : Prime (maximalIdeal B) :=
    Ideal.prime_of_isPrime (not_a_field B) (maximalIdeal.isMaximal B).isPrime
  have hprimeC : Prime (maximalIdeal C) :=
    Ideal.prime_of_isPrime (not_a_field C) (maximalIdeal.isMaximal C).isPrime
  have hscale := addVal_algebraMap_eq_ramificationIdx_mul (B := B)
    (Submodule.IsPrincipal.generator (differentIdeal A C))
  rw [← emultiplicity_maximalIdeal_span_eq_addVal, ← emultiplicity_maximalIdeal_span_eq_addVal,
    ← Set.image_singleton, ← Ideal.map_span, Ideal.span_singleton_generator] at hscale
  have hexp := congrArg (emultiplicity (maximalIdeal B)) htr
  rw [emultiplicity_mul hprime, hscale] at hexp
  -- read the exponents as natural numbers
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp
    (finiteMultiplicity_iff_emultiplicity_ne_top.mp (.of_prime_left hprime hAB))
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp
    (finiteMultiplicity_iff_emultiplicity_ne_top.mp (.of_prime_left hprime hCB))
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp
    (finiteMultiplicity_iff_emultiplicity_ne_top.mp (.of_prime_left hprimeC hAC))
  rw [← ha, ← hb, ← hc] at hexp
  have hnat : a = b + (maximalIdeal B).ramificationIdx C * c := by exact_mod_cast hexp
  rw [← ha, ENat.toNat_natCast] at hL
  rw [← hc, ENat.toNat_natCast] at hM
  rw [← hb, ENat.toNat_natCast]
  -- the ramification indices
  have htower := Ideal.ramificationIdx_tower (R := A) (maximalIdeal C) (maximalIdeal B)
  have heCA : ((maximalIdeal C).ramificationIdx A : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.ramificationIdx_pos A (maximalIdeal C)).ne'
  have heBC : ((maximalIdeal B).ramificationIdx C : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.ramificationIdx_pos C (maximalIdeal B)).ne'
  -- subtract the two integrals
  have hsub := integral_sub (μ := volume.restrict (Set.Ioi (-1 : ℝ)))
    (integrableOn_one_sub_inv_card_upperRamificationGroup (B := B) G)
    (integrableOn_one_sub_inv_card_upperRamificationGroup (B := C) Q)
  have hcongr : (∫ v in Set.Ioi (-1 : ℝ),
      ((Nat.card (Ideal.upperRamificationGroup Q (maximalIdeal C) v) : ℝ)⁻¹ -
        (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹)) =
      ∫ v in Set.Ioi (-1 : ℝ),
        ((1 - (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹) -
          (1 - (Nat.card (Ideal.upperRamificationGroup Q (maximalIdeal C) v) : ℝ)⁻¹)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun v => by ring)
  rw [hcongr, hsub, ← hL, ← hM, htower, hnat]
  push_cast
  field_simp
  ring

end IsDiscreteValuationRing
