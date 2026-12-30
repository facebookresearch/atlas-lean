/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicAffine
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.Tactic.Ring
import MathlibExt.RingTheory.Localization.RegularAt

/-!
# Testing a change of affine chart at a valuation

If a chart generates the valuation ring by fractions with unit denominator, it gives a
localization at the centre. For a nontrivial valuation of a Noetherian domain this already
forces that prime to have height one.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
  {i : R →+* K} {j : S →+* K} {V : ValuationSubring K}

/-- A nonzero field element that is a unit in the valuation ring. -/
def UnitAt (V : ValuationSubring K) (z : K) : Prop := z ≠ 0 ∧ z ∈ V ∧ z⁻¹ ∈ V

/-- A quotient of chart elements whose denominator is a unit at the valuation. -/
def RegularAt (i : R →+* K) (V : ValuationSubring K) (z : K) : Prop :=
  ∃ a b : R, UnitAt V (i b) ∧ z * i b = i a

section Characterization

/-- An element of the valuation ring is a unit exactly when it is nonzero and its field inverse
also belongs to the ring. -/
theorem unitAt_iff {z : V} : UnitAt V z.val ↔ IsUnit z := by
  simpa [UnitAt, z.property, V.coe_mem_nonunits_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, not_or] using
    (not_congr (V.mem_nonunits_iff_or (x := z.val))).symm

private theorem regularAt_iff_isRegularAt [IsDomain R] {V : ValuationSubring (FractionRing R)}
    (hV : ∀ a, algebraMap R (FractionRing R) a ∈ V) (z : FractionRing R) :
    RegularAt (algebraMap R (FractionRing R)) V z ↔
      FractionRing.IsRegularAt ((IsLocalRing.residue V).comp
        ((algebraMap R (FractionRing R)).codRestrict V.toSubring hV)) z := by
  let i := (algebraMap R (FractionRing R)).codRestrict V.toSubring hV
  have hu (b : R) : IsLocalRing.residue V (i b) ≠ 0 ↔
      UnitAt V (algebraMap R (FractionRing R) b) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).trans (unitAt_iff (z := i b)).symm
  constructor
  · rintro ⟨a, b, hb, he⟩
    exact ⟨b, (hu b).mpr hb, a, he.symm.trans (mul_comm _ _)⟩
  · rintro ⟨b, hb, a, he⟩
    exact ⟨a, b, (hu b).mp hb, (mul_comm _ _).trans he.symm⟩

private theorem from_localization (hi : Function.Injective i) (h : AffineDivisor i V) :
    ¬ IsField V ∧ (∀ a, i a ∈ V) ∧ ∀ z ∈ V, RegularAt i V z := by
  have hm := h.mem
  obtain ⟨p, hp, ht, hv⟩ := h
  have hzero (b : R) (hb : b ∉ p) : i b ≠ 0 :=
    (map_ne_zero_iff i hi).mpr fun he => hb (he.symm ▸ p.zero_mem)
  refine ⟨?_, hm, ?_⟩
  · have : IsDomain R := hi.isDomain i
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.ne_bot_of_height_eq_one ht)
    intro hfield
    have hu : IsUnit (⟨i r, hm r⟩ : V) := by
      rw [← IsLocalRing.notMem_maximalIdeal, IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield,
        Ideal.mem_bot]
      exact fun h0 => hr0 (hi ((congrArg Subtype.val h0).trans (map_zero i).symm))
    obtain ⟨a, b, hb, he⟩ := (hv (i r)⁻¹).mp ((unitAt_iff.mpr hu).2.2)
    have hr' := (map_ne_zero_iff i hi).mpr hr0
    have hb' : b = r * a := by
      apply hi
      rw [map_mul, ← he, ← mul_assoc, mul_inv_cancel₀ hr', one_mul]
    exact hb (hb'.symm ▸ p.mul_mem_right a hr)
  · intro z hz
    obtain ⟨a, b, hb, he⟩ := (hv z).mp hz
    exact ⟨a, b, ⟨hzero b hb, hm b, (hv _).mpr ⟨1, b, hb,
      by rw [map_one, inv_mul_cancel₀ (hzero b hb)]⟩⟩, he⟩

private theorem to_localization [IsNoetherianRing R] (hi : Function.Injective i)
    (hne : ¬ IsField V) (hmem : ∀ a, i a ∈ V) (hgen : ∀ z ∈ V, RegularAt i V z) :
    AffineDivisor i V := by
  let ι := i.codRestrict V.toSubring hmem
  let alg : Algebra R V := ι.toAlgebra
  let p := (IsLocalRing.maximalIdeal V).under R
  have hp : p.IsPrime := inferInstanceAs (Ideal.under R (IsLocalRing.maximalIdeal V)).IsPrime
  have hunit (b : R) : b ∉ p ↔ UnitAt V (i b) := by
    change algebraMap R V b ∉ IsLocalRing.maximalIdeal V ↔ UnitAt V (algebraMap R V b).val
    rw [IsLocalRing.notMem_maximalIdeal, unitAt_iff]
  have hloc : IsLocalization.AtPrime V p := by
    refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
    · intro b
      exact IsLocalRing.notMem_maximalIdeal.mp b.2
    · intro z
      obtain ⟨a, b, hb, he⟩ := hgen z z.2
      exact ⟨⟨a, b, (hunit b).mpr hb⟩, Subtype.ext he⟩
    · intro a b hab
      have hab' : a = b := hi (congrArg Subtype.val hab)
      exact ⟨1, by rw [hab']⟩
  have hnoe := IsLocalization.isNoetherianRing p.primeCompl V (inferInstance : IsNoetherianRing R)
  have hdvr : IsDiscreteValuationRing V :=
    ((IsDiscreteValuationRing.TFAE V hne).out 1 2).mpr (inferInstance : ValuationRing V)
  have ht : p.height = 1 := by
    have he := (IsLocalization.AtPrime.ringKrullDim_eq_height p V).symm.trans
      (IsDiscreteValuationRing.ringKrullDim_eq_one V)
    exact WithBot.coe_injective he
  refine ⟨p, hp, ht, fun z => ⟨?_, ?_⟩⟩
  · intro hz
    obtain ⟨a, b, hb, he⟩ := hgen z hz
    exact ⟨a, b, (hunit b).mpr hb, he⟩
  · rintro ⟨a, b, hb, he⟩
    have hu := (hunit b).mp hb
    simpa only [← he, mul_assoc, mul_inv_cancel₀ hu.1, mul_one] using V.mul_mem _ _ (hmem a) hu.2.2

/-- For an injective chart map from a Noetherian ring, the divisor test is equivalent to the
valuation ring being a nonfield containing the chart and generated by chart fractions with unit
denominators. -/
private theorem affineDivisor_iff_regular [IsNoetherianRing R] (hi : Function.Injective i) :
    AffineDivisor i V ↔ ¬ IsField V ∧ (∀ a, i a ∈ V) ∧ ∀ z ∈ V, RegularAt i V z :=
  ⟨from_localization hi, fun ⟨hn, hm, hg⟩ => to_localization hi hn hm hg⟩

end Characterization

section Change

variable {x y : K}

/-- Invertible elements are closed under products. -/
theorem UnitAt.mul (hx : UnitAt V x) (hy : UnitAt V y) : UnitAt V (x * y) := by
  refine ⟨mul_ne_zero hx.1 hy.1, V.mul_mem _ _ hx.2.1 hy.2.1, ?_⟩
  rw [mul_inv_rev]
  exact V.mul_mem _ _ hy.2.2 hx.2.2

/-- A chart element needs no localization. -/
theorem RegularAt.of_map (V : ValuationSubring K) (i : R →+* K) (r : R) :
    RegularAt i V (i r) := by
  exact ⟨r, 1, by simp [UnitAt], by rw [map_one, mul_one]⟩

/-- The sum of fractions with unit denominators has a unit denominator. -/
theorem RegularAt.add (hx : RegularAt i V x) (hy : RegularAt i V y) : RegularAt i V (x + y) := by
  obtain ⟨a, b, hb, ha⟩ := hx
  obtain ⟨c, d, hd, hc⟩ := hy
  refine ⟨a * d + c * b, b * d, by rw [map_mul]; exact hb.mul hd, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, ← ha, ← hc]
  ring

/-- The product of fractions with unit denominators has a unit denominator. -/
theorem RegularAt.mul (hx : RegularAt i V x) (hy : RegularAt i V y) : RegularAt i V (x * y) := by
  obtain ⟨a, b, hb, ha⟩ := hx
  obtain ⟨c, d, hd, hc⟩ := hy
  refine ⟨a * c, b * d, by rw [map_mul]; exact hb.mul hd, ?_⟩
  rw [map_mul, map_mul, ← ha, ← hc]
  ring

/-- A regular unit has a regular inverse. -/
theorem RegularAt.inv (hx : RegularAt i V x) (hu : UnitAt V x) : RegularAt i V x⁻¹ := by
  obtain ⟨a, b, hb, ha⟩ := hx
  exact ⟨b, a, ha ▸ hu.mul hb, by rw [← ha, inv_mul_cancel_left₀ hu.1]⟩

/-- Regularity on a chart contained in a valuation ring implies membership in that ring. -/
private theorem RegularAt.mem (hx : RegularAt i V x) (hi : ∀ a, i a ∈ V) : x ∈ V := by
  obtain ⟨a, b, hb, ha⟩ := hx
  simpa only [← ha, mul_assoc, mul_inv_cancel₀ hb.1, mul_one] using V.mul_mem _ _ (hi a) hb.2.2

/-- For injective charts with Noetherian destination, mutual regularity of the chart elements
transfers the divisor test to the destination. -/
theorem AffineDivisor.change [IsNoetherianRing S] (h : AffineDivisor i V)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hij : ∀ a, RegularAt j V (i a)) (hji : ∀ b, RegularAt i V (j b)) : AffineDivisor j V := by
  obtain ⟨hn, hm, hg⟩ := from_localization hi h
  refine to_localization hj hn (fun b => (hji b).mem hm) ?_
  intro z hz
  obtain ⟨a, b, hb, he⟩ := hg z hz
  simpa only [← he, mul_assoc, mul_inv_cancel₀ hb.1, mul_one] using
    (hij a).mul ((hij b).inv hb)

end Change

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal
