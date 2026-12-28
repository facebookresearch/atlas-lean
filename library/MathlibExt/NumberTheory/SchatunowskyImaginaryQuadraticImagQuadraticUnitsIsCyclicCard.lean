/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.Schatunowsky
public import MathlibExt.NumberTheory.SchatunowskyGaussian
public import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadratic
public import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticExistsQuadPrimeNormPowLtQuadPrimorialNorm
import MathlibExt.NumberTheory.NumberField.FiniteUnits
import MathlibExt.NumberTheory.NumberField.ImaginaryQuadraticOrderUnits
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers

/-!
# Unit groups of imaginary quadratic fields

`MetaMathlibExt.imagQuadratic_units_isCyclic_card` gives cyclicity and the order of the
unit group in terms of the field discriminant.
-/

open NumberField Polynomial

namespace MetaMathlibExt

@[expose] public section

section Helpers

variable {K : Type*} [Field K] [NumberField K]

private theorem primitive_four_iff {z : K} : IsPrimitiveRoot z 4 ↔ z ^ 2 + 1 = 0 := by
  have hΦ : cyclotomic 4 K = 1 + X ^ 2 := by
    simpa [Finset.sum_range_succ] using
      (cyclotomic_prime_pow_eq_geom_sum (R := K) (n := 1) Nat.prime_two)
  rw [← isRoot_cyclotomic_iff_charZero (by decide : 0 < 4), hΦ]
  simp [IsRoot.def, add_comm]

private theorem primitive_three_iff {z : K} : IsPrimitiveRoot z 3 ↔ z ^ 2 + z + 1 = 0 := by
  rw [← isRoot_cyclotomic_iff_charZero (by decide : 0 < 3), cyclotomic_three]
  simp [IsRoot.def]

private theorem exists_primitive_four_iff (hK : Module.finrank ℚ K = 2) :
    (∃ z : K, IsPrimitiveRoot z 4) ↔ discr K = -4 := by
  constructor
  · rintro ⟨z, hz⟩
    have hz' := primitive_four_iff.mp hz
    have hs : z ^ 2 = ((-1 : ℤ) : K) := by
      push_cast
      linear_combination hz'
    rw [NumberField.discr_eq_of_sq_eq hK hs isUnit_one.neg.squarefree (by decide)]
    decide
  · intro h
    obtain ⟨δ, hδ⟩ := NumberField.exists_sq_eq_discr hK
    rw [h] at hδ
    push_cast at hδ
    refine ⟨δ / 2, primitive_four_iff.mpr ?_⟩
    linear_combination hδ / 4

private theorem exists_primitive_three_iff (hK : Module.finrank ℚ K = 2) :
    (∃ z : K, IsPrimitiveRoot z 3) ↔ discr K = -3 := by
  constructor
  · rintro ⟨z, hz⟩
    have hz' := primitive_three_iff.mp hz
    have hs : (2 * z + 1) ^ 2 = ((-3 : ℤ) : K) := by
      push_cast
      linear_combination 4 * hz'
    have hsf : Squarefree (-3 : ℤ) :=
      Int.squarefree_natAbs.mp (show Squarefree (3 : ℕ) from (by decide : Nat.Prime 3).squarefree)
    rw [NumberField.discr_eq_of_sq_eq hK hs hsf (by decide)]
    decide
  · intro h
    obtain ⟨δ, hδ⟩ := NumberField.exists_sq_eq_discr hK
    rw [h] at hδ
    push_cast at hδ
    refine ⟨(δ - 1) / 2, primitive_three_iff.mpr ?_⟩
    linear_combination hδ / 4

omit [NumberField K] in
private theorem root_order_dvd_units_card {n : ℕ} (h : ∃ z : K, IsPrimitiveRoot z n)
    (hn : 0 < n) : n ∣ Nat.card (𝓞 K)ˣ := by
  obtain ⟨z, hz⟩ := h
  let x : 𝓞 K := ⟨z, hz.isIntegral hn⟩
  have hx : x ^ n = 1 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_one]
    exact hz.pow_eq_one
  let u := Units.ofPowEqOne x n hx hn.ne'
  have hu : IsPrimitiveRoot u n := IsPrimitiveRoot.coe_coe_iff.mp
    (show IsPrimitiveRoot (u : K) n from hz)
  rw [hu.eq_orderOf]
  exact orderOf_dvd_natCard u

end Helpers

/-- **Unit groups of imaginary quadratic fields.** Let $K$ be an imaginary quadratic field with
discriminant $d_K$. The unit group of its ring of integers $\mathcal{O}_K$ is cyclic, of order
$4$ if $d_K = -4$, of order $6$ if $d_K = -3$, and of order $2$ otherwise.

Source: Hirofumi Nakai, Ken Sasaki and Konoka Yoshida, *Schatunowsky-type Theorems for Imaginary
Quadratic Integer Rings of Class Number One*, INTEGERS 26 (2026), Article A110, Proposition 2
(`integers-2026-A110-prop-2`). -/
public theorem imagQuadratic_units_isCyclic_card {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] :
    IsCyclic (𝓞 K)ˣ ∧
      Nat.card (𝓞 K)ˣ = if discr K = -4 then 4 else if discr K = -3 then 6 else 2 := by
  have : Finite (𝓞 K)ˣ := NumberField.Units.finite_of_finrank_eq_two hK
  refine ⟨inferInstance, ?_⟩
  have hcard := NumberField.IsOrder.natCard_units_integralClosure hK
  change Nat.card (𝓞 K)ˣ = 2 ∨ Nat.card (𝓞 K)ˣ = 4 ∨ Nat.card (𝓞 K)ˣ = 6 at hcard
  by_cases h4 : discr K = -4
  · have hdvd := root_order_dvd_units_card ((exists_primitive_four_iff hK).mpr h4) (by decide)
    rw [ite_eq_left h4]
    omega
  by_cases h3 : discr K = -3
  · have hdvd := root_order_dvd_units_card ((exists_primitive_three_iff hK).mpr h3) (by decide)
    rw [ite_eq_right h4, ite_eq_left h3]
    omega
  rw [ite_eq_right h4, ite_eq_right h3]
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (𝓞 K)ˣ)
  have hprim : IsPrimitiveRoot (u : K) (Nat.card (𝓞 K)ˣ) :=
    IsPrimitiveRoot.coe_coe_iff.mpr (hu ▸ IsPrimitiveRoot.orderOf u)
  rcases hcard with h | h | h
  · exact h
  · rw [h] at hprim
    exact (h4 ((exists_primitive_four_iff hK).mp ⟨u, hprim⟩)).elim
  · rw [h] at hprim
    have hprim' : IsPrimitiveRoot ((u : K) ^ 2) 3 := hprim.pow (by decide) (by decide)
    exact (h3 ((exists_primitive_three_iff hK).mp ⟨_, hprim'⟩)).elim

end

end MetaMathlibExt
