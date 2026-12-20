/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.RingTheory.ClusterAlgebra.LaurentPhenomenonComplete

/-!
# Tests for `MathlibExt.RingTheory.ClusterAlgebra.LaurentPhenomenonComplete`
-/

namespace MathlibExtTest.RingTheory.ClusterAlgebra.LaurentPhenomenonComplete

open MathlibExt.RingTheory.ClusterAlgebra
open MathlibExt.RingTheory.ClusterAlgebra.LaurentPhenomenonWanted

/-! ### Positive nonzero tests for `laurent_phenomenon` -/

/-- Type `A₂` (`B = !![0, 1; -1, 0]`): 3-step mutation `[0, 1, 0]` stays in `laurentSubalgebra`. -/
example :
    (mutateSeq [0, 1, 0] (initialCluster (Fin 2), !![(0 : ℤ), 1; -1, 0])).1 0 ∈
      laurentSubalgebra (Fin 2) := by
  refine laurent_phenomenon !![0, 1; -1, 0] ?_ [0, 1, 0] 0
  refine ⟨![1, 1], fun i => by fin_cases i <;> decide, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> decide

/-- Skew-symmetrizable non-skew-symmetric Type `B₂` (`B = !![0, 2; -1, 0]`):
4-step mutation `[0, 1, 0, 1]` stays in `laurentSubalgebra`. -/
example :
    (mutateSeq [0, 1, 0, 1] (initialCluster (Fin 2), !![(0 : ℤ), 2; -1, 0])).1 0 ∈
      laurentSubalgebra (Fin 2) := by
  refine laurent_phenomenon !![0, 2; -1, 0] ?_ [0, 1, 0, 1] 0
  refine ⟨![1, 2], fun i => by fin_cases i <;> decide, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> decide

/-- Rank-3 Type `A₃` (`B = !![0, 1, 0; -1, 0, 1; 0, -1, 0]`):
4-step mutation `[0, 1, 2, 0]` stays in `laurentSubalgebra`. -/
example :
    (mutateSeq [0, 1, 2, 0]
      (initialCluster (Fin 3), !![(0 : ℤ), 1, 0; -1, 0, 1; 0, -1, 0])).1 0 ∈
      laurentSubalgebra (Fin 3) := by
  refine laurent_phenomenon !![0, 1, 0; -1, 0, 1; 0, -1, 0] ?_ [0, 1, 2, 0] 0
  refine ⟨![1, 1, 1], fun i => by fin_cases i <;> decide, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> decide

/-! ### Negative boundary test (dropping `IsSkewSymmetrizable B`) -/

/-- When `IsSkewSymmetrizable B` fails (`B = !![1]` on `Fin 1`, nonzero diagonal),
mutating along `[0, 0]` yields `(2 X₀ + 1) / (X₀ + 1) ∉ laurentSubalgebra (Fin 1)`. -/
example :
    ¬ IsSkewSymmetrizable !![(1 : ℤ)] ∧
      (mutateSeq [0, 0] (initialCluster (Fin 1), !![(1 : ℤ)])).1 0 ∉
        laurentSubalgebra (Fin 1) := by
  constructor
  · rintro ⟨d, hd, hsym⟩
    have h0 := hsym 0 0
    have hd0 := hd 0
    simp at h0
    omega
  · intro hmem
    -- Compute `(mutateSeq [0, 0] (initialCluster (Fin 1), !![1])).1 0 = (2 X₀ + 1) / (X₀ + 1)`
    set x : FractionRing (MvPolynomial (Fin 1) ℤ) := initialCluster (Fin 1) 0
    have hx_ne : x ≠ 0 := by
      change algebraMap (MvPolynomial (Fin 1) ℤ) _ (MvPolynomial.X 0) ≠ 0
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0)
    have hx1_ne : x + 1 ≠ 0 := by
      intro h0
      have hpoly : (MvPolynomial.X (0 : Fin 1) + 1 : MvPolynomial (Fin 1) ℤ) = 0 := by
        apply IsFractionRing.injective (MvPolynomial (Fin 1) ℤ)
          (FractionRing (MvPolynomial (Fin 1) ℤ))
        simpa [x, initialCluster] using h0
      have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℤ))) hpoly
      simp at hev
    have hval : (mutateSeq [0, 0] (initialCluster (Fin 1), !![(1 : ℤ)])).1 0 =
        (2 * x + 1) / (x + 1) := by
      have h1 : (seedMutation (0 : Fin 1) (initialCluster (Fin 1), !![(1 : ℤ)])).1 0 =
          (x + 1) / x := by
        simp [seedMutation, x]
      have hB1 : (seedMutation (0 : Fin 1) (initialCluster (Fin 1), !![(1 : ℤ)])).2 0 0 = -1 := by
        simp [seedMutation, matrixMutation]
      change (seedMutation (0 : Fin 1)
          (seedMutation (0 : Fin 1) (initialCluster (Fin 1), !![(1 : ℤ)]))).1 0 = _
      have hstep : (seedMutation (0 : Fin 1)
          (seedMutation (0 : Fin 1) (initialCluster (Fin 1), !![(1 : ℤ)]))).1 0 =
          (1 + (seedMutation (0 : Fin 1) (initialCluster (Fin 1), !![(1 : ℤ)])).1 0) /
            (seedMutation (0 : Fin 1) (initialCluster (Fin 1), !![(1 : ℤ)])).1 0 := by
        rw [seedMutation]
        simp only [Function.update_self, Fin.prod_univ_one, hB1]
        norm_num
      rw [hstep, h1]
      field_simp [hx_ne, hx1_ne]
      ring
    -- Every element of `laurentSubalgebra (Fin 1)` has the form `P / x ^ k`
    have hform : ∀ z ∈ laurentSubalgebra (Fin 1),
        ∃ (P : MvPolynomial (Fin 1) ℤ) (k : ℕ),
          z = algebraMap (MvPolynomial (Fin 1) ℤ) _ P / x ^ k := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · fin_cases i
          exact ⟨MvPolynomial.X 0, 0, by simp [x, initialCluster]⟩
        · fin_cases i
          refine ⟨1, 1, ?_⟩
          change x⁻¹ = algebraMap (MvPolynomial (Fin 1) ℤ) _ 1 / x ^ 1
          rw [map_one, pow_one, inv_eq_one_div]
      | algebraMap r =>
        exact ⟨MvPolynomial.C r, 0, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨P₁, k₁, rfl⟩ := ha
        obtain ⟨P₂, k₂, rfl⟩ := hb
        refine ⟨P₁ * MvPolynomial.X 0 ^ k₂ + P₂ * MvPolynomial.X 0 ^ k₁, k₁ + k₂, ?_⟩
        simp only [map_add, map_mul, map_pow]
        change _ = (_ * x ^ k₂ + _ * x ^ k₁) / x ^ (k₁ + k₂)
        rw [pow_add]
        field_simp [hx_ne]
      | mul a b _ _ ha hb =>
        obtain ⟨P₁, k₁, rfl⟩ := ha
        obtain ⟨P₂, k₂, rfl⟩ := hb
        refine ⟨P₁ * P₂, k₁ + k₂, ?_⟩
        rw [map_mul, pow_add, div_mul_div_comm]
    obtain ⟨P, k, hPk⟩ := hform _ hmem
    rw [hval] at hPk
    have hpoly : (2 * MvPolynomial.X (0 : Fin 1) + 1) * MvPolynomial.X 0 ^ k =
        P * (MvPolynomial.X 0 + 1) := by
      apply IsFractionRing.injective (MvPolynomial (Fin 1) ℤ)
        (FractionRing (MvPolynomial (Fin 1) ℤ))
      simp only [map_mul, map_add, map_pow, map_ofNat, map_one]
      change (2 * x + 1) * x ^ k = algebraMap _ _ P * (x + 1)
      have hxk_ne : x ^ k ≠ 0 := pow_ne_zero k hx_ne
      exact (div_eq_div_iff hx1_ne hxk_ne).mp hPk
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (-1 : ℤ))) hpoly
    simp only [map_mul, map_add, map_pow, map_ofNat, map_one, MvPolynomial.eval_X] at hev
    have h1 : (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := neg_one_pow_eq_or ℤ k
    rcases h1 with h | h <;> omega

end MathlibExtTest.RingTheory.ClusterAlgebra.LaurentPhenomenonComplete
