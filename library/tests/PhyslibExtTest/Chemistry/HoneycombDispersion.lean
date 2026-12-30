/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Chemistry.HoneycombDispersion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Honeycomb dispersion at zero momentum

For bond length `2` and hopping `-1`, the two energies are `-3` and `3`.
The equal-amplitude wave picks out the negative branch.
-/

namespace PhyslibExtTest.Chemistry.HoneycombDispersion

open WantedExt.Physics Complex
open scoped InnerProductSpace

example (E : ℝ) :
    let wave (z : ℂ) (T : ℝ) := z * exp (-I * E * T)
    let solves (α : Fin 2 → ℂ) := ∀ T : ℝ,
      HasDerivAt (wave (α 0)) (3 * I * wave (α 1) T) T ∧
      HasDerivAt (wave (α 1)) (3 * I * wave (α 0) T) T
    (solves ![1, 1] ↔ E = -3) ∧ ((∃ α, α ≠ 0 ∧ solves α) ↔ E = -3 ∨ E = 3) := by
  intro wave solves
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, √3]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -√3]
  let k₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 3, Real.pi / 3 * √3]
  let k₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 3, -(Real.pi / 3 * √3)]
  have hΛ : (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) '' triangularLattice v₁ v₂ =
      honeycombBravais 2 := by
    ext x
    constructor
    · rintro ⟨_, ⟨m, n, rfl⟩, rfl⟩
      refine ⟨m, n, ?_⟩
      ext <;> simp [v₁, v₂, Prod.smul_mk, smul_eq_mul]
    · rintro ⟨m, n, rfl⟩
      refine ⟨_, ⟨m, n, rfl⟩, ?_⟩
      ext <;> simp [v₁, v₂, Prod.smul_mk, smul_eq_mul]
  have hdual : ⟪k₁, v₁⟫_ℝ = 2 * Real.pi ∧ ⟪k₁, v₂⟫_ℝ = 0 ∧
      ⟪k₂, v₁⟫_ℝ = 0 ∧ ⟪k₂, v₂⟫_ℝ = 2 * Real.pi := by
    norm_num [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      k₁, k₂, v₁, v₂]
    ring_nf
    norm_num [Real.sq_sqrt]
    exact ⟨by ring, by ring, by ring⟩
  have hk : ∀ G ∈ triangularLattice k₁ k₂, G ≠ 0 →
      dist (0 : EuclideanSpace ℝ (Fin 2)) 0 < dist 0 G := by
    intro G _ hG
    simpa using hG
  obtain ⟨hα, hE⟩ := honeycomb_nearestNeighbourDispersion (by norm_num : (0 : ℝ) < 2)
    v₁ v₂ k₁ k₂ 0 hΛ hdual hk (-1) (by norm_num) E
  have hne : (![1, 1] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hthree (z : ℂ) : I * (z + z + z) = 3 * I * z := by ring
  constructor
  · specialize hα ![1, 1] hne
    norm_num [solves, wave, hthree, Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, funext_iff,
      Fin.forall_fin_two] at hα ⊢
    have he : (-3 : ℂ) = E ↔ E = -3 := by rw [eq_comm]; norm_cast
    simpa only [map_ofNat, and_self, he] using hα
  · norm_num [solves, wave, hthree] at hE ⊢
    exact hE

end PhyslibExtTest.Chemistry.HoneycombDispersion
