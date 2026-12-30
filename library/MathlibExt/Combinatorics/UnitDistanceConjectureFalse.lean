/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The statement and `unitDist` are adapted from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.Combinatorics.UnitDistanceConjectureFalse`,
manifest `manifests/problems/erdos_unit_distance_conjecture_false.toml`, rev 1,
submitter Kim Morrison. Changes: the statement and abbreviation are namespaced,
`unitDist` refers to `unitDistNum`, and the problem marker is replaced by a proof.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import MathlibExt.Combinatorics.UnitDistance.AdjI
public import MathlibExt.NumberTheory.QuadraticTower.Tower
public import MathlibExt.NumberTheory.QuadraticTower.Parameters

/-!
# Erdős's unit-distance conjecture is false

The result is due to OpenAI, *Planar Point Sets with Many Unit Distances*, 2026.
-/

@[expose] public section

open NumberField Module Finset

namespace UnitDistanceConstruction.Internal

open NumberField.QuadraticTower.Internal

private theorem class_budget {K : Type} [Field K] [NumberField K] (hd : finrank ℚ K = 2)
    {R : ℝ} (hr : 0 < R) (hdisc : |(discr K : ℝ)| ≤ R ^ 2)
    {t : ℕ} (ht : (4 * Real.exp 2 * (2 * R) / Real.pi) ^ 2 < (2 : ℝ) ^ t) :
    classNumber K ≤ 2 ^ t := by
  have hm := classNumber_le_of_abs_discr_le (K := K) (R := R) (by rwa [hd])
  rw [hd] at hm
  have hh : (classNumber K : ℝ) ≤ (2 : ℝ) ^ t := by
    refine hm.trans (le_trans ?_ ht.le)
    gcongr
    linarith
  exact_mod_cast hh

end UnitDistanceConstruction.Internal

namespace UnitDistanceConstruction

open Internal NumberField.QuadraticTower.Internal

theorem totallyRealTower : TotallyRealTower := by
  obtain ⟨S, T, hne, hs, ht, hi, hbudget⟩ := tower_parameters
  obtain ⟨K, _, _, _, _, U, z, hd, hz, hk, hdisc, hu, hdu, hloc, hsp⟩ := base_field hs hne ht
  let R := 2 * ((∏ p ∈ S, p : ℕ) : ℝ)
  have hR : 0 < R := by
    have hp : 0 < ∏ p ∈ S, p := prod_pos fun p h => (hs p h).1.pos
    unfold R
    positivity
  have hc := class_budget hd hR hdisc hbudget
  refine ⟨T, R, fun q h => ⟨(ht q h).1, (ht q h).2.1⟩, hR, hbudget, fun N => ?_⟩
  obtain ⟨L, _, _, _, ⟨hr, hg, _, he, hsplit⟩, hN⟩ := unramified_tower
    (fun p h => (hs p h).1) hne hz hloc hd hk hdu hu hc hi N
  refine ⟨L, inferInstance, inferInstance, hr, ?_, discr_tower he (by rwa [hd]), ?_⟩
  · rw [← finrank_mul_finrank ℚ K L]
    exact hN.trans (Nat.le_mul_of_pos_left _ finrank_pos)
  · intro q hq
    exact marked_factor (ht q hq).1 (hsp q hq).1 fun w hw => hsplit w ((hsp q hq).2 w hw)

end UnitDistanceConstruction

namespace MathlibExt.Combinatorics.UnitDistanceConjectureFalseWanted.Combinatorics

open UnitDistanceConstruction UnitDistanceConstruction.Internal

/-- **Unit distance count of a planar point set.** For a finite set $P$ of points in the Euclidean
plane $\mathbb{R}^2$, the unit distance count of $P$ is the number of unordered pairs of points of
$P$ at distance exactly $1$.

The distance is the Euclidean one, $\sqrt{(x_1 - y_1)^2 + (x_2 - y_2)^2}$ for $x = (x_1, x_2)$ and
$y = (y_1, y_2)$, not the largest coordinate difference used by the product metric on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable abbrev unitDist (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ := unitDistNum P

/-- **Planar point sets with many unit distances, as a statement to prove.**
The statement that there is a real number $\delta > 0$ such that for every natural number $N$ there
are an integer $n \ge N$ and a set $P$ of exactly $n$ points in the Euclidean plane $\mathbb{R}^2$
with at least $n^{1+\delta}$ unordered pairs of points of $P$ at distance exactly $1$.

Source: OpenAI, *Planar Point Sets with Many Unit Distances*, 2026.
Original conjecture: P. Erdős, *On sets of distances of n points*, Amer. Math. Monthly 53 (1946),
248-250. k-equidistant variant: P. Erdős, K. Falconer, *Some problems in combinatorial geometry*,
1997. Via leanprover/lean-eval@38361be, problem `erdos_unit_distance_conjecture_false`. -/
public theorem erdos_unit_distance_conjecture_false :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧ (n : ℝ) ^ (1 + δ) ≤ (unitDist P : ℝ) :=
  exists_unitDist_of_manyUnimodularIntegers
    (manyUnimodularIntegers_of_splitCMFamily (splitCMFamily_of_rdSplitCMFamily
      (rdSplitCMFamily_of_totallyRealTower totallyRealTower)))

end MathlibExt.Combinatorics.UnitDistanceConjectureFalseWanted.Combinatorics
