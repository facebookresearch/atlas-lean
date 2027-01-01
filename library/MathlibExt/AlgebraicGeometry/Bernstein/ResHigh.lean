/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Bernstein.ResLow

/-!
# The highest exponent of the resultant in `y`

For generic coefficients, the highest exponent in `x` of the resultant in `y` of two sparse
Laurent polynomials is the combination of right trapezoid sums of their Newton polygons and of
their Minkowski sum.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.Bernstein

open MathlibExt.AlgebraicGeometry.BernsteinWanted
open Polynomial
open scoped Pointwise

variable {A B : Finset (Fin 2 → ℤ)}

private theorem negFirst_add (u v : Fin 2 → ℤ) : negFirst (u + v) = negFirst u + negFirst v := by
  ext i
  fin_cases i
  · simp [negFirst]
    ring
  · simp [negFirst]

private theorem refl_add (A B : Finset (Fin 2 → ℤ)) : refl (A + B) = refl A + refl B := by
  classical
  ext w
  simp only [refl, Finset.mem_map, Finset.mem_add, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨negFirst u, ⟨u, hu, rfl⟩, negFirst v, ⟨v, hv, rfl⟩, (negFirst_add u v).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, negFirst_add u v⟩

-- The bijection between a support and its reflection.
private def reflEquiv (A : Finset (Fin 2 → ℤ)) : A ≃ refl A where
  toFun u := ⟨negFirst u, Finset.mem_map_of_mem _ u.2⟩
  invFun v := ⟨negFirst.symm v, by
    obtain ⟨u, hu, h⟩ := Finset.mem_map.mp v.2
    rw [← h]
    simpa using hu⟩
  left_inv u := by ext1; simp
  right_inv v := by ext1; simp

private theorem ypoly_refl (hA : A.Nonempty) (a : A → ℂ) :
    ypoly (refl A) (refl_nonempty hA) (a ∘ (reflEquiv A).symm) =
      (ypoly A hA a).map (LaurentPolynomial.invert (R := ℂ)).toAlgHom.toRingHom := by
  rw [ypoly, ypoly, Polynomial.map_sum, ← (reflEquiv A).sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Polynomial.map_monomial, lo_refl hA]
  have h : (LaurentPolynomial.invert (R := ℂ)).toAlgHom.toRingHom
      (LaurentPolynomial.C (a u) * LaurentPolynomial.T ((u : Fin 2 → ℤ) 0)) =
      LaurentPolynomial.C (a u) * LaurentPolynomial.T (-(u : Fin 2 → ℤ) 0) := by
    simp
  rw [h]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rfl

private theorem res_refl (hA : A.Nonempty) (hB : B.Nonempty) (a : A → ℂ) (b : B → ℂ) :
    res (refl A) (refl B) (refl_nonempty hA) (refl_nonempty hB) (a ∘ (reflEquiv A).symm)
      (b ∘ (reflEquiv B).symm) = LaurentPolynomial.invert (res A B hA hB a b) := by
  rw [res, res, ypoly_refl hA, ypoly_refl hB, resultant_map_map, lo_refl hA, hi_refl hA,
    lo_refl hB, hi_refl hB]
  rfl

private theorem lowExp_invert {p : LaurentPolynomial ℂ} (hp : p ≠ 0) :
    lowExp (LaurentPolynomial.invert p) = -highExp p := by
  have hne : p.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    apply hp
    ext n
    simp [h]
  have hmem : ∀ n, n ∈ (LaurentPolynomial.invert p).coeff.support ↔ -n ∈ p.coeff.support := by
    intro n
    simp [Finsupp.mem_support_iff]
  have hne' : (LaurentPolynomial.invert p).coeff.support.Nonempty := by
    obtain ⟨n, hn⟩ := hne
    exact ⟨-n, (hmem _).mpr (by simpa using hn)⟩
  simp only [lowExp, highExp, hne, hne', dite_true]
  apply le_antisymm
  · apply Finset.min'_le
    rw [hmem, neg_neg]
    exact Finset.max'_mem _ _
  · apply Finset.le_min'
    intro n hn
    have := Finset.le_max' _ _ ((hmem n).mp hn)
    omega

private theorem Lsum_congr {S S' : Finset (Fin 2 → ℤ)} (h : S = S') (hS : S.Nonempty) :
    Lsum S hS = Lsum S' (h ▸ hS) := by
  subst h
  rfl

/-- **Highest exponent of the resultant.** Let `A` and `B` be nonempty supports. For generic
coefficients, the highest exponent in `x` of the resultant in `y` of the two sparse Laurent
polynomials is `Rsum (A + B) - Rsum A - Rsum B`, where `Rsum` is the trapezoid sum of the right
boundary of the Newton polygon. -/
theorem generic_res_high (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty) :
    IsGeneric A B (fun a b ↦
      (highExp (res A B hA hB a b) : ℝ) = Rsum (A + B) (hA.add hB) - Rsum A hA - Rsum B hB) := by
  obtain ⟨D, hD, hgood⟩ := generic_res_low (refl A) (refl B) (refl_nonempty hA) (refl_nonempty hB)
  refine ⟨MvPolynomial.rename (Sum.map (reflEquiv A).symm (reflEquiv B).symm) D, ?_, ?_⟩
  · exact fun h0 ↦ hD (MvPolynomial.rename_injective _
      (Sum.map_injective.mpr ⟨(reflEquiv A).symm.injective, (reflEquiv B).symm.injective⟩)
      (h0.trans (map_zero _).symm))
  intro a b hab
  rw [MvPolynomial.eval_rename, Sum.elim_comp_map] at hab
  obtain ⟨hne, hlow⟩ := hgood _ _ hab
  rw [res_refl hA hB] at hne hlow
  have hres : res A B hA hB a b ≠ 0 := fun h ↦ hne (by rw [h, map_zero])
  rw [lowExp_invert hres] at hlow
  have h1 : Lsum (refl A + refl B) ((refl_nonempty hA).add (refl_nonempty hB)) =
      Lsum (refl (A + B)) (refl_nonempty (hA.add hB)) :=
    (Lsum_congr (refl_add A B) (refl_nonempty (hA.add hB))).symm
  rw [h1, Lsum_refl (hA.add hB), Lsum_refl hA, Lsum_refl hB] at hlow
  push_cast at hlow
  linarith

end MathlibExt.AlgebraicGeometry.Bernstein
