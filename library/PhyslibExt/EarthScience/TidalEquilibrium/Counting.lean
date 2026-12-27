/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.TidalEquilibrium.Reduced
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
import PhyslibExt.EarthScience.TidalEquilibrium.Roots
import PhyslibExt.EarthScience.TidalEquilibrium.Stationary
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counting critical points of the reduced tidal energy

At fixed nonzero angular momentum, the orbital magnitude determines the whole reduced state.

## i. Overview

The stationarity equations force the orbital vector to point along the total
angular momentum `L`. A positive root `J` of the scalar equation selects the vector
`(J / |L|) L`, with spin difference and eccentricity both zero. Taking the orbital
magnitude reverses this construction. All lengths use the Euclidean dot product.

## ii. Key results

- `reduced_finite` proves finiteness of the admissible critical set.
- `reduced_count` counts its points below, at and above the critical momentum.

## iii. Table of contents

- A. Magnitudes and the scalar balance
- B. Matching roots with critical points
- C. Finiteness and cardinality

## iv. References

- `PhyslibExt.EarthScience.TidalEquilibrium.Stationary`, `reduced_critical_iff`.
- `PhyslibExt.EarthScience.TidalEquilibrium.Roots`, `orbitalRoots_finite`
  and `orbitalRoots_ncard`.
- Mathlib, `Data.Set.Card`, `Set.BijOn.ncard_eq`.
-/

namespace PhyslibExt.EarthScience.TidalEquilibrium

open Matrix Set Real

/-! ## A. Magnitudes and the scalar balance -/

private lemma length_pos {L : Fin 3 → ℝ} (hL : L ≠ 0) : 0 < √(L ⬝ᵥ L) := by
  have hn : L ⬝ᵥ L ≠ 0 := fun h => hL (dotProduct_self_eq_zero.mp h)
  apply sqrt_pos.mpr
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (L i)) hn.symm

private lemma length_smul {a : ℝ} (ha : 0 ≤ a) (v : Fin 3 → ℝ) :
    √((a • v) ⬝ᵥ (a • v)) = a * √(v ⬝ᵥ v) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    sqrt_mul (sq_nonneg _), sqrt_sq ha]

private lemma spin_balance (C h : ℝ) {J : ℝ} (hJ : 0 < J) :
    (1 + C * h ^ 3 / (J ^ 2) ^ 2) * J = J + C * (h ^ 3 / J ^ 3) := by
  field_simp

/-! ## B. Matching roots with critical points -/

private lemma reduced_bijOn {C D h : ℝ} {L : Fin 3 → ℝ}
    (hC : 0 < C) (hD : 0 < D) (hh : 0 < h) (hL : L ≠ 0) :
    BijOn (fun J : ℝ => (((J / √(L ⬝ᵥ L)) • L, 0, 0) : OrbitCoord))
      {J : ℝ | 0 < J ∧ J + C * (h ^ 3 / J ^ 3) = √(L ⬝ᵥ L)}
      {z : OrbitCoord | OrbitCoord.Valid z ∧ IsReducedCritical C D (h ^ 3) L z} := by
  let l := √(L ⬝ᵥ L)
  let p (J : ℝ) : OrbitCoord := ((J / l) • L, 0, 0)
  let mag (z : OrbitCoord) := √(z.1 ⬝ᵥ z.1)
  have hl : 0 < l := length_pos hL
  have hmag {J : ℝ} (hJ : 0 < J) : mag (p J) = J := by
    change √(((J / l) • L) ⬝ᵥ ((J / l) • L)) = J
    rw [length_smul (div_pos hJ hl).le]
    exact div_mul_cancel₀ _ hl.ne'
  change BijOn p {J : ℝ | 0 < J ∧ J + C * (h ^ 3 / J ^ 3) = l} _
  refine BijOn.mk ?_ ?_ ?_
  · rintro J ⟨hJ, he⟩
    have hz : OrbitCoord.Valid (p J) := by
      refine ⟨sqrt_pos.mp ?_, ?_⟩
      · change 0 < mag (p J)
        rwa [hmag hJ]
      · norm_num [p]
    refine ⟨hz, (reduced_critical_iff hC hD (pow_pos hh 3) hz).mpr ⟨rfl, rfl, ?_⟩⟩
    have hsq : (p J).1 ⬝ᵥ (p J).1 = J ^ 2 :=
      (sq_sqrt hz.1.le).symm.trans (congrArg (· ^ 2) (hmag hJ))
    rw [hsq]
    change L = (1 + C * h ^ 3 / (J ^ 2) ^ 2) • ((J / l) • L)
    rw [smul_smul, ← mul_div_assoc, spin_balance C h hJ, he, div_self hl.ne', one_smul]
  · rintro J ⟨hJ, _⟩ K ⟨hK, _⟩ e
    exact (hmag hJ).symm.trans ((congrArg mag e).trans (hmag hK))
  · rintro z ⟨hz, hc⟩
    obtain ⟨hs, he, hv⟩ := (reduced_critical_iff hC hD (pow_pos hh 3) hz).mp hc
    let k := 1 + C * h ^ 3 / (z.1 ⬝ᵥ z.1) ^ 2
    have hk : 0 < k := by unfold k; positivity
    have hv' : L = k • z.1 := hv
    have hm : 0 < mag z := sqrt_pos.mpr hz.1
    have hsq : mag z ^ 2 = z.1 ⬝ᵥ z.1 := sq_sqrt hz.1.le
    have hlk : l = k * mag z :=
      (congrArg (fun v : Fin 3 → ℝ => √(v ⬝ᵥ v)) hv').trans (length_smul hk.le z.1)
    refine ⟨mag z, ⟨hm, ?_⟩, ?_⟩
    · rw [← spin_balance C h hm, hsq]
      exact hlk.symm
    · apply Prod.ext
      · change (mag z / l) • L = z.1
        rw [hv', smul_smul, div_mul_eq_mul_div, mul_comm (mag z), ← hlk,
          div_self hl.ne', one_smul]
      · exact Prod.ext hs.symm he.symm

/-! ## C. Finiteness and cardinality -/

/-- For positive coefficients `C, D, h` and nonzero total angular momentum `L`,
the reduced tidal energy with orbital constant `h³` has finitely many admissible
critical points. -/
public lemma reduced_finite {C D h : ℝ} {L : Fin 3 → ℝ}
    (hC : 0 < C) (hD : 0 < D) (hh : 0 < h) (hL : L ≠ 0) :
    {z : OrbitCoord | OrbitCoord.Valid z ∧ IsReducedCritical C D (h ^ 3) L z}.Finite :=
  (reduced_bijOn hC hD hh hL).finite_iff_finite.mp
    (orbitalRoots_finite C h _ hC hh (length_pos hL))

/-- For positive coefficients `C, D, h` and nonzero total angular momentum `L`, the
reduced tidal energy with orbital constant `h³` has zero, one or two admissible critical
points according as the Euclidean length of `L` is below, equal to or above
`4 (C h³ / 27)^(1/4)`. -/
public lemma reduced_count {C D h : ℝ} {L : Fin 3 → ℝ}
    (hC : 0 < C) (hD : 0 < D) (hh : 0 < h) (hL : L ≠ 0) :
    {z : OrbitCoord | OrbitCoord.Valid z ∧ IsReducedCritical C D (h ^ 3) L z}.ncard =
      if Real.sqrt (L ⬝ᵥ L) < 4 * (C * h ^ 3 / 27) ^ ((1 : ℝ) / 4) then 0
      else if Real.sqrt (L ⬝ᵥ L) = 4 * (C * h ^ 3 / 27) ^ ((1 : ℝ) / 4) then 1 else 2 :=
  (reduced_bijOn hC hD hh hL).ncard_eq.symm.trans
    (orbitalRoots_ncard C h _ hC hh (length_pos hL))

end PhyslibExt.EarthScience.TidalEquilibrium
