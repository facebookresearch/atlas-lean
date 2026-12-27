/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SteinerRatio
import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace MathlibExtTest.SteinerRatio

open MathlibExt.Geometry.SteinerRatio

/-- A degenerate edge has length zero. -/
example (x : Plane) : edgeLength s(x, x) = 0 := by
  simp

/-- Edge length is the Euclidean distance, symmetrically. -/
example (x y : Plane) : edgeLength s(x, y) = dist y x := by
  rw [edgeLength_mk, dist_comm]

/-- Steiner points never hurt, on every nonempty point set. -/
example {V : Finset Plane} (hV : V.Nonempty) :
    steinerLength V ≤ mstLength V :=
  steinerLength_le_mstLength hV

/-- The Steiner length is nonnegative on nonempty point sets. -/
example {V : Finset Plane} (hV : V.Nonempty) : 0 ≤ steinerLength V :=
  steinerLength_nonneg hV

open MathlibExt.Geometry.SteinerRatioWanted (steinerRatioOrder_wanted)

-- At the smallest admissible order the family consists exactly of two-point sets.
example : (steinerRatioOrder_wanted 2 (hn := le_rfl)).val =
    sInf { q | ∃ M : Finset Plane, M.card = 2 ∧ q = steinerLength M / mstLength M } := by
  rw [(steinerRatioOrder_wanted 2 le_rfl).property]
  congr 1
  ext q
  constructor
  · rintro ⟨M, hlo, hhi, hq⟩
    exact ⟨M, le_antisymm hhi hlo, hq⟩
  · rintro ⟨M, hM, hq⟩
    exact ⟨M, hM.ge, hM.le, hq⟩

-- A pair witnesses nonemptiness at every admissible order.
example (n : ℕ) (hn : 2 ≤ n) : 0 ≤ (steinerRatioOrder_wanted n hn).val := by
  classical
  rw [(steinerRatioOrder_wanted n hn).property]
  apply le_csInf
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne Plane
    exact ⟨_, {x, y}, (Finset.card_pair hxy).ge, (Finset.card_pair hxy).le.trans hn, rfl⟩
  · rintro _ ⟨M, hM, -, rfl⟩
    have hne : M.Nonempty := Finset.card_pos.mp (by omega)
    have hs := steinerLength_nonneg hne
    exact div_nonneg hs (hs.trans (steinerLength_le_mstLength hne))

-- The proved upper bound remains available under its original qualified name.
example : steinerRatioConstant ≤ Real.sqrt 3 / 2 :=
  MathlibExt.Geometry.SteinerRatioWanted.gilbertPollakUpperBound_wanted


-- An independent side-two triangle fixture, with its base on the horizontal axis.
-- It does not use the ATLAS witness, length definitions, or upper-bound proof.
private noncomputable def fixturePoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private theorem fixtureDistance (x y u v : ℝ) :
    dist (fixturePoint x y) (fixturePoint u v) = Real.sqrt ((x - u) ^ 2 + (y - v) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, fixturePoint, Real.dist_eq, sq_abs]

example :
    let A := fixturePoint 0 0
    let B := fixturePoint 2 0
    let C := fixturePoint 1 (Real.sqrt 3)
    let center := fixturePoint 1 (Real.sqrt 3 / 3)
    dist A B = 2 ∧ dist A C = 2 ∧ dist B C = 2 ∧
      dist center A = 2 * Real.sqrt 3 / 3 ∧ dist center B = 2 * Real.sqrt 3 / 3 ∧
      dist center C = 2 * Real.sqrt 3 / 3 ∧
      (dist center A + dist center B + dist center C) / (dist A B + dist A C) = Real.sqrt 3 / 2 := by
  dsimp only
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h₄ : Real.sqrt (4 : ℝ) = 2 := by
    have h : (2 : ℝ) ^ 2 = 4 := by norm_num
    simpa only [h] using Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
  have h₄₃ : Real.sqrt (4 / 3 : ℝ) = 2 * Real.sqrt 3 / 3 := by
    calc
      _ = Real.sqrt ((2 * Real.sqrt 3 / 3) ^ 2) := by congr 1; nlinarith
      _ = _ := Real.sqrt_sq (by positivity)
  have hab : dist (fixturePoint 0 0) (fixturePoint 2 0) = 2 := by
    rw [fixtureDistance, ← h₄]
    congr 1
    norm_num
  have hac : dist (fixturePoint 0 0) (fixturePoint 1 (Real.sqrt 3)) = 2 := by
    rw [fixtureDistance, ← h₄]
    congr 1
    nlinarith
  have hbc : dist (fixturePoint 2 0) (fixturePoint 1 (Real.sqrt 3)) = 2 := by
    rw [fixtureDistance, ← h₄]
    congr 1
    nlinarith
  have hca : dist (fixturePoint 1 (Real.sqrt 3 / 3)) (fixturePoint 0 0) =
      2 * Real.sqrt 3 / 3 := by
    rw [fixtureDistance, ← h₄₃]
    congr 1
    nlinarith
  have hcb : dist (fixturePoint 1 (Real.sqrt 3 / 3)) (fixturePoint 2 0) =
      2 * Real.sqrt 3 / 3 := by
    rw [fixtureDistance, ← h₄₃]
    congr 1
    nlinarith
  have hcc : dist (fixturePoint 1 (Real.sqrt 3 / 3)) (fixturePoint 1 (Real.sqrt 3)) =
      2 * Real.sqrt 3 / 3 := by
    rw [fixtureDistance, ← h₄₃]
    congr 1
    nlinarith
  refine ⟨hab, hac, hbc, hca, hcb, hcc, ?_⟩
  rw [hca, hcb, hcc, hab, hac]
  ring

end MathlibExtTest.SteinerRatio
