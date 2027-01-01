/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.ErdosProblem92.RealBase
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Square classes of fundamental units

The coordinates in the free quotient detect squares up to sign. Boolean
reduction at two makes it possible to shift every unit radical by an integer
after adjoining a square root of minus one.
-/

open NumberField Module

namespace NumberField.RadicalTower

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem square_unit (u : (𝓞 F)ˣ) (h : IsSquare (u : F)) : IsSquare u := by
  obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).mp h
  have hi : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [← hx]
    exact (u : 𝓞 F).isIntegral_coe
  let z : 𝓞 F := ⟨x, hi⟩
  have he : (u : 𝓞 F) = z ^ 2 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_pow]
    exact hx
  have hz : IsUnit z := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (he ▸ u.isUnit)
  refine ⟨hz.unit, Units.ext ?_⟩
  rw [Units.val_mul, IsUnit.unit_spec, ← sq]
  exact he

private theorem fundamental_aux (s : Finset (Fin (Units.rank F))) (hs : s.Nonempty)
    (ζ : (𝓞 F)ˣ) (hζ : ζ ∈ Units.torsion F) :
    ¬ IsSquare (ζ * ∏ i ∈ s, Units.fundSystem F i) := by
  obtain ⟨i, hi⟩ := hs
  rintro ⟨v, hv⟩
  obtain ⟨⟨t, e⟩, hv', _⟩ := Units.exist_unique_eq_mul_prod F v
  obtain ⟨_, _, he⟩ := Units.exist_unique_eq_mul_prod F (v * v)
  let a : Fin (Units.rank F) → ℤ := fun j ↦ if j ∈ s then 1 else 0
  have h₁ := he (⟨ζ, hζ⟩, a) (by
    rw [← hv]
    change ζ * _ = ζ * ∏ j, Units.fundSystem F j ^ a j
    simp [a, Finset.prod_ite_mem])
  have h₂ := he (t * t, fun j ↦ e j + e j) (by
    change v * v = (t : (𝓞 F)ˣ) * t * ∏ j, Units.fundSystem F j ^ (e j + e j)
    simp only [zpow_add, Finset.prod_mul_distrib]
    rw [hv']
    exact mul_mul_mul_comm _ _ _ _)
  have heq : a i = e i + e i := congrArg (fun p ↦ p.2 i) (h₁.trans h₂.symm)
  simp [a, hi] at heq
  omega

/-- No nonempty subproduct of a number field's fundamental units is a square in
that field, even after a change of sign. -/
public theorem fundamental_nonsquare (s : Finset (Fin (Units.rank F))) (hs : s.Nonempty) :
    ¬ IsSquare ((∏ i ∈ s, Units.fundSystem F i : (𝓞 F)ˣ) : F) ∧
    ¬ IsSquare (-((∏ i ∈ s, Units.fundSystem F i : (𝓞 F)ˣ) : F)) := by
  constructor
  · intro h
    exact fundamental_aux s hs 1 (one_mem _) (by rw [one_mul]; exact square_unit _ h)
  · intro h
    have hm : (-1 : (𝓞 F)ˣ) ∈ Units.torsion F := by
      rw [Units.torsion, CommGroup.mem_torsion]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
    apply fundamental_aux s hs _ hm
    apply square_unit
    rwa [Units.coe_mul, Units.coe_neg_one, neg_one_mul]

omit [NumberField F] in
private theorem boolean_dvd (h : Fixed F 2 1) (z : 𝓞 F) : 2 ∣ z ^ 2 - z := by
  let I : Ideal (𝓞 F) := Ideal.span {2}
  let f := Ideal.Quotient.mk I
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change f (z ^ 2 - z) = 0
  rcases subsingleton_or_nontrivial (𝓞 F ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have h2 : f 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  let : CharP (𝓞 F ⧸ I) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    rw [map_ofNat] at h2
    simpa using h2)
  rw [map_sub, map_pow, sub_eq_zero]
  simpa using h f z

omit [NumberField F] in
/-- Suppose all images of the integers of `F` in rings of characteristic two are
idempotent. For a unit `u` there are integers `z,t` of `F` with `u = 1+2z` and
`z²−z = 2t`. -/
public theorem unit_shift (h : Fixed F 2 1) (u : (𝓞 F)ˣ) :
    ∃ z t : 𝓞 F, (u : 𝓞 F) = 1 + 2 * z ∧ z ^ 2 - z = 2 * t := by
  obtain ⟨y, hy⟩ := boolean_dvd h u
  let z := y * (↑u⁻¹ : 𝓞 F)
  obtain ⟨t, ht⟩ := boolean_dvd h z
  refine ⟨z, t, ?_, ht⟩
  have he : (u : 𝓞 F) - 1 = 2 * z := by
    unfold z
    rw [← mul_assoc, ← hy, sub_mul, sq, mul_assoc, Units.mul_inv, mul_one]
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

end NumberField.RadicalTower
