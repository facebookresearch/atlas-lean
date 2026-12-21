/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.CoordinatewiseMaxima
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! # Tests for `Domains.Economics.CoordinatewiseMaxima`

Two players choose strategies in `[0, 1]`. The potential is
`Φ(x) = x₀ - x₀² + x₁ - x₁²`, concave and smooth on all of `ℝ²`, and the payoffs are
`u₀(x) = Φ(x) + x₁` and `u₁(x) = Φ(x) - 3 x₀`, which differ from `Φ` by terms not under the
player's own control, so `Φ` is an exact potential. The theorem shows that `(1/2, 1/2)` is a pure
Nash equilibrium, that every pure Nash equilibrium attains the maximal potential `1/2`, and that
the corner `(0, 1)` is not an equilibrium. -/

open MathlibExt.GameTheory.PotentialGame MathlibExt.GameTheory.PotentialGameWanted

namespace MathlibExtTest.Economics.CoordinatewiseMaxima

/-- Both strategy sets are the unit interval. -/
abbrev S : Fin 2 → Set ℝ := fun _ => Set.Icc 0 1

/-- The smooth concave extension of the potential. -/
noncomputable def F (z : Fin 2 → ℝ) : ℝ := z 0 - z 0 ^ 2 + (z 1 - z 1 ^ 2)

/-- The potential on feasible profiles. -/
noncomputable def Φ (x : ∀ i, ↥(S i)) : ℝ := F (fun i => (x i : ℝ))

/-- Payoffs: the potential plus a term depending only on the other player's strategy. -/
noncomputable def u (i : Fin 2) (x : ∀ i, ↥(S i)) : ℝ :=
  Φ x + if i = 0 then (x 1 : ℝ) else -3 * (x 0 : ℝ)

/-- The interior profile `(1/2, 1/2)`. -/
noncomputable def half : ∀ i, ↥(S i) := fun _ => ⟨1 / 2, Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩

/-- The corner profile `(0, 1)`. -/
noncomputable def corner : ∀ i, ↥(S i) := fun i =>
  ⟨if i = 0 then 0 else 1, by split_ifs <;> exact Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩

theorem F_concave : ConcaveOn ℝ (Set.pi Set.univ S) F := by
  refine ⟨convex_pi fun _ _ => convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [F, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]

theorem exact : IsExactPotential (fun i x => -u i x) (fun x => -Φ x) := by
  intro s i a
  by_cases hi : i = 0
  · subst hi
    have h : (Function.update s 0 a 1 : ℝ) = s 1 := by rw [Function.update_of_ne (by decide)]
    simp only [u, ↓reduceIte, h]
    ring
  · have h : (Function.update s i a 0 : ℝ) = s 0 := by rw [Function.update_of_ne (Ne.symm hi)]
    simp only [u, hi, ↓reduceIte, h]
    ring

theorem contDiff_F : ContDiff ℝ 1 F := by
  unfold F
  fun_prop

theorem nash_iff (x : ∀ i, ↥(S i)) :
    IsPureNash (fun i y => -u i y) x ↔ ∀ y, Φ y ≤ Φ x :=
  isPureNash_iff_forall_potential_le S (fun _ => ⟨0, Set.mem_Icc.2 ⟨le_rfl, zero_le_one⟩⟩)
    (fun _ => convex_Icc 0 1) u Φ F Set.univ isOpen_univ (Set.subset_univ _)
    (contDiff_F.contDiffOn) (fun _ => rfl) F_concave exact x

theorem Φ_half : Φ half = 1 / 2 := by
  simp only [Φ, F, half]
  norm_num

theorem Φ_le_half (y : ∀ i, ↥(S i)) : Φ y ≤ 1 / 2 := by
  simp only [Φ, F]
  nlinarith [sq_nonneg ((y 0 : ℝ) - 1 / 2), sq_nonneg ((y 1 : ℝ) - 1 / 2)]

/-- (a) Maximizer to equilibrium: `(1/2, 1/2)` maximizes the potential, hence is a pure Nash
equilibrium. -/
example : IsPureNash (fun i y => -u i y) half :=
  (nash_iff half).2 fun y => Φ_half ▸ Φ_le_half y

/-- (b) Equilibrium to maximizer: every pure Nash equilibrium attains the maximal potential. -/
example (x : ∀ i, ↥(S i)) (hx : IsPureNash (fun i y => -u i y) x) : Φ x = 1 / 2 :=
  le_antisymm (Φ_le_half x) (Φ_half ▸ (nash_iff x).1 hx half)

/-- (c) The corner `(0, 1)` has potential `0 < 1/2`, so it is not a pure Nash equilibrium. -/
example : ¬ IsPureNash (fun i y => -u i y) corner := by
  intro h
  have hle := (nash_iff corner).1 h half
  have hc : Φ corner = 0 := by simp [Φ, F, corner]
  rw [Φ_half, hc] at hle
  norm_num at hle

end MathlibExtTest.Economics.CoordinatewiseMaxima
