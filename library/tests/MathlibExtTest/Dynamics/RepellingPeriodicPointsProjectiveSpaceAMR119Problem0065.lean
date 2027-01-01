/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065

/-!
# Tests: repelling periodic points of holomorphic self-maps of ℙᵏ

The theorem is applied to the power maps of `ℙᵏ` in all dimensions `k ≥ 1` and degrees `d ≥ 2`, to
a map of `ℙ¹` that mixes the coordinates, and to a cubic map of `ℙ²`. The identity of `ℙ¹` shows
that the hypothesis `2 ≤ d` is needed, and a corollary extracts the periodic point.
-/

namespace MathlibExtTest.Dynamics.RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065

open MathlibExt.Dynamics.RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065Wanted

/-- The power map `[x₀ : ⋯ : xₖ] ↦ [x₀ᵈ : ⋯ : xₖᵈ]` has a repelling periodic point. -/
example (k d : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d) :
    HasRepellingPeriodicPoint (fun i : Fin (k + 1) ↦ (MvPolynomial.X i : MvPolynomial _ ℂ) ^ d)
      d := by
  refine everyEndomorphismHasRepellingPeriodicPoint_holds k d _ hk hd ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩
  · simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow d
  · funext i
    have h1 := congrFun hx i
    simp only [liftMap, map_pow, MvPolynomial.eval_X, Pi.zero_apply] at h1
    exact eq_zero_of_pow_eq_zero h1

/-- A quadratic map of `ℙ¹` that mixes the coordinates. -/
example : HasRepellingPeriodicPoint
    (![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, MvPolynomial.X 1 ^ 2] :
      Fin (1 + 1) → MvPolynomial (Fin (1 + 1)) ℂ) 2 := by
  refine everyEndomorphismHasRepellingPeriodicPoint_holds 1 2 _ le_rfl le_rfl
    ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 : ∀ j : Fin (1 + 1), (MvPolynomial.X j ^ 2 : MvPolynomial (Fin (1 + 1)) ℂ).IsHomogeneous
        2 := fun j ↦ by simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow 2
    fin_cases i
    · exact (h1 0).add (h1 1)
    · exact h1 1
  · have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    simp only [liftMap, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_pow,
      MvPolynomial.eval_X, Pi.zero_apply] at h0 h1
    have h2 : x 1 = 0 := eq_zero_of_pow_eq_zero h1
    have h3 : x 0 = 0 := by
      rw [h1, add_zero] at h0
      exact eq_zero_of_pow_eq_zero h0
    funext i
    fin_cases i
    · exact h3
    · exact h2

/-- The Fermat type cubic `[x : y : z] ↦ [y³ : z³ : x³]` of `ℙ²` permutes the coordinates. -/
example : HasRepellingPeriodicPoint
    (fun i : Fin (2 + 1) ↦ (MvPolynomial.X (i + 1) : MvPolynomial (Fin (2 + 1)) ℂ) ^ 3) 3 := by
  refine everyEndomorphismHasRepellingPeriodicPoint_holds 2 3 _ (by norm_num) (by norm_num)
    ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩
  · simpa using (MvPolynomial.isHomogeneous_X ℂ (i + 1)).pow 3
  · funext i
    have h1 := congrFun hx (i - 1)
    simp only [liftMap, map_pow, MvPolynomial.eval_X, Pi.zero_apply, sub_add_cancel] at h1
    exact eq_zero_of_pow_eq_zero h1

/-- The degree hypothesis is needed: the identity of `ℙ¹`, of degree one, has no repelling
periodic point. -/
example : ¬HasRepellingPeriodicPoint
    (fun i : Fin (1 + 1) ↦ (MvPolynomial.X i : MvPolynomial (Fin (1 + 1)) ℂ)) 1 := by
  rintro ⟨n, x, c, -, hx, -, hfix, hrep⟩
  have hid : liftMap (fun i : Fin (1 + 1) ↦ (MvPolynomial.X i : MvPolynomial (Fin (1 + 1)) ℂ)) =
      id := by
    funext y i
    simp [liftMap]
  rw [hid, Function.iterate_id] at hfix hrep
  have hc : c = 1 := by
    have h1 : (1 : ℂ) • x = c • x := by rw [one_smul]; exact hfix
    exact (smul_left_injective ℂ hx h1).symm
  have h2 := hrep 1 (by
    have h3 : LinearMap.charpoly (LinearMap.id : (Fin (1 + 1) → ℂ) →ₗ[ℂ] Fin (1 + 1) → ℂ) =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 1) := by
      have h4 := LinearMap.charpoly_one (R := ℂ) (M := Fin (1 + 1) → ℂ)
      rw [Module.finrank_fin_fun, pow_succ, pow_one] at h4
      simpa using! h4
    have h5 : ((ContinuousLinearMap.id ℂ (Fin (1 + 1) → ℂ) : (Fin (1 + 1) → ℂ) →L[ℂ]
        Fin (1 + 1) → ℂ) : (Fin (1 + 1) → ℂ) →ₗ[ℂ] Fin (1 + 1) → ℂ) = LinearMap.id := rfl
    rw [hc, inv_one, one_smul, fderiv_id, h5, h3, Nat.cast_one, one_pow,
      Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C 1)]
    simp)
  simp at h2

/-- Some line through the origin is mapped into itself by an iterate of the lift. -/
example {k d : ℕ} {P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    (hP : IsHolomorphicSelfMapLift P d) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ x : Fin (k + 1) → ℂ, x ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧
      (liftMap P)^[n] x = c • x := by
  obtain ⟨n, x, c, hn, hx, hc, hfix, -⟩ :=
    everyEndomorphismHasRepellingPeriodicPoint_holds k d P hk hd hP
  exact ⟨n, hn, x, hx, c, hc, hfix⟩

end MathlibExtTest.Dynamics.RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065
