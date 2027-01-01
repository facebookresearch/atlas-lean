/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Quadratic forms over valuation rings

Let `A` be a valuation ring in which `2` is a unit, with fraction field `K`. If a regular quadratic
form over `A` represents an element of `A` over `K`, then it already represents it over `A`.

## Main results

* `ValuationRing.exists_dotProduct_mulVec_eq_iff`: for a symmetric matrix `M` over `A` whose
  determinant is a unit, and for `a ∈ A`, the equation `xᵀ M x = a` has a solution with coordinates
  in `A` if and only if it has one with coordinates in `K`.

## References

* [Yong Hu, *The Pythagoras number and the u-invariant of Laurent series fields in several
  variables* (arXiv:1303.1005v2, §2, (2.2)(4), p. 4)][hu2015pythagoras]
-/

public section

open Matrix

/-- Let `q(x) = xᵀ M x` for a symmetric matrix `M` over a commutative ring. If `q(y) = t² a`, the
polar form of `q` has the value `1` at `(y, z)`, and `1 + t (a + q(z))` is a unit, then `q`
represents `a`. -/
private lemma exists_dotProduct_mulVec_eq {A ι : Type*} [CommRing A] [Fintype ι]
    {M : Matrix ι ι A} (hM : M.IsSymm) {a t : A} {y z : ι → A} (hy : y ⬝ᵥ M *ᵥ y = t ^ 2 * a)
    (hyz : 2 * (y ⬝ᵥ M *ᵥ z) = 1) (hd : IsUnit (1 + t * (a + z ⬝ᵥ M *ᵥ z))) :
    ∃ w : ι → A, w ⬝ᵥ M *ᵥ w = a := by
  obtain ⟨u, hu⟩ := hd.exists_right_inv
  refine ⟨u • ((z ⬝ᵥ M *ᵥ z - a) • y - (1 + 2 * t * a) • z), ?_⟩
  simp only [mulVec_smul, mulVec_sub, dotProduct_smul, smul_dotProduct, dotProduct_sub,
    sub_dotProduct, smul_eq_mul, hM.dotProduct_mulVec_comm (x := z) (y := y), hy]
  linear_combination a * ((1 + t * (a + z ⬝ᵥ M *ᵥ z)) * u + 1) * hu -
    u ^ 2 * (z ⬝ᵥ M *ᵥ z - a) * (1 + 2 * t * a) * hyz

/-- **Representation by regular quadratic forms over valuation rings.** Let `A` be a valuation ring
in which `2` is a unit, and let `K` be its fraction field. Let `M` be a symmetric matrix over `A`,
with rows and columns indexed by a finite type `ι`, whose determinant is a unit; it defines the
regular quadratic form `q(x) = xᵀ M x`. Then for every `a ∈ A`, there is a vector `x` with
coordinates in `A` and `q(x) = a` if and only if there is a vector `x` with coordinates in `K` and
`q(x) = a`. Over `K`, the entries of `M` and the element `a` are replaced by their images in `K`.

The type `ι` may be empty; both forms then have only the value `0`.

Source: [Yong Hu, *The Pythagoras number and the u-invariant of Laurent series fields in several
variables* (arXiv:1303.1005v2, §2, (2.2)(4), p. 4)][hu2015pythagoras], where the criterion is
attributed to Colliot-Thélène and Kneser. -/
theorem ValuationRing.exists_dotProduct_mulVec_eq_iff {A : Type*} (K : Type*) {ι : Type*}
    [CommRing A] [IsDomain A] [ValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Fintype ι] [DecidableEq ι] (h2 : IsUnit (2 : A)) {M : Matrix ι ι A} (hM : M.IsSymm)
    (hdet : IsUnit M.det) (a : A) :
    (∃ x : ι → A, x ⬝ᵥ M *ᵥ x = a) ↔
      ∃ x : ι → K, x ⬝ᵥ M.map (algebraMap A K) *ᵥ x = algebraMap A K a := by
  have hinj := IsFractionRing.injective A K
  have hv := ValuationRing.integers A K
  have hmap (x : ι → A) : algebraMap A K (x ⬝ᵥ M *ᵥ x) =
      (algebraMap A K ∘ x) ⬝ᵥ M.map (algebraMap A K) *ᵥ (algebraMap A K ∘ x) := by
    rw [RingHom.map_dotProduct, ← funext (RingHom.map_mulVec (algebraMap A K) M x)]
    rfl
  refine ⟨fun ⟨x, hx⟩ => ⟨algebraMap A K ∘ x, by rw [← hmap, hx]⟩, fun ⟨x, hx⟩ => ?_⟩
  by_cases hint : ∀ i, ValuationRing.valuation A K (x i) ≤ 1
  · choose y hy using fun i => hv.exists_of_le_one (hint i)
    obtain rfl : algebraMap A K ∘ y = x := funext hy
    exact ⟨y, hinj ((hmap y).trans hx)⟩
  -- Let `x j` be a coordinate of largest value. It is not in `A`, so its inverse `t` is a nonunit
  -- of `A`, and every `1 + t s` is a unit.
  obtain ⟨i₀, hi₀⟩ := not_forall.mp hint
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => ValuationRing.valuation A K (x i)
  have hj1 : 1 < ValuationRing.valuation A K (x j) := (not_le.mp hi₀).trans_le (hj i₀)
  have hj0 : x j ≠ 0 := fun h => by simp [h] at hj1
  obtain ⟨t, ht⟩ := hv.exists_of_le_one (r := (x j)⁻¹) (by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hj1.le)
  have htu : ¬IsUnit t := by
    rw [hv.isUnit_iff_valuation_eq_one, ht, map_inv₀]
    exact (inv_lt_one_of_one_lt₀ hj1).ne
  have hunit (s : A) : IsUnit (1 + t * s) := by
    simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(t * s)) fun h =>
      htu (isUnit_of_mul_isUnit_left ((IsUnit.neg_iff _).mp h))
  -- The vector `y = t • x` has coordinates in `A`, and `y j = 1`.
  choose y hy using fun i => hv.exists_of_le_one (r := (x j)⁻¹ * x i) (by
    rw [map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hj i) zero_le)
  have hyx : algebraMap A K ∘ y = algebraMap A K t • x := by
    ext i
    simp [hy, ht]
  have hyj : y j = 1 := hinj (by simp [hy, hj0])
  -- The vector `z = (2M)⁻¹ eⱼ` pairs with `y` to `1` under the polar form.
  obtain ⟨c, hc⟩ := h2.exists_right_inv
  refine exists_dotProduct_mulVec_eq hM (t := t) (y := y) (z := c • (M⁻¹ *ᵥ Pi.single j 1)) ?_ ?_
    (hunit _)
  · apply hinj
    rw [hmap, hyx, mulVec_smul, dotProduct_smul, smul_dotProduct, hx]
    simp only [smul_eq_mul, map_mul, map_pow]
    ring
  · rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec, dotProduct_smul,
      dotProduct_single_one, hyj, smul_eq_mul, mul_one, hc]
