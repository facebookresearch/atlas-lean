/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DeathBirthWeakSelection
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the coalescence-time formula of weak-selection fixation under death-Birth updating

Each test graph comes with its coalescence times, checked against the coalescence-time
equations, and its effective population size `N_eff = ∑_i π_i τ_i`.

* The path `0 - 1 - 2` with unit weights: `τ_01 = τ_12 = 5/3`, `τ_02 = 8/3` and `N_eff = 8/3 < 3`.
  The first-order coefficient `(N_eff - 2) / (2N)` is `1/9`, below the complete graph's `1/6`, and
  the path suppresses weak selection: near `r = 1` its fixation probability lies above the complete
  graph's closed form for `r < 1` and below it for `r > 1`.
* The star with three leaves: `τ = 2` between the hub and a leaf, `τ = 3` between two leaves and
  `N_eff = 3 < 4`, the value `4n / (n + 1)` at `n = 3`; the star suppresses weak selection.
* The cycle on four vertices: `N_eff = 4 = N`, so the first-order coefficient `1/4` is the complete
  graph's `(N - 2) / (2N)`.
* The path `0 - 1 - 2 - 3 - 4` with weights `5, 1, 1, 5`: `N_eff = 4656/931 > 5`, so this graph
  amplifies weak selection: near `r = 1` its fixation probability lies below the complete graph's
  closed form for `r < 1` and above it for `r > 1`.
* The neutral fixation probabilities on the path `0 - 1 - 2`: `1/4` from an end vertex and `1/3`
  for a uniformly placed mutant.
-/

namespace DomainsTest.Biology.Ecology.DeathBirthWeakSelection

open Filter Topology Asymptotics Finset
open Domains.Biology.Ecology.DeathBirthMoran (fixationProb fixationProbFrom)
open Domains.Biology.Ecology.DeathBirthWeakSelection

-- The edges of a weight matrix are adjacencies of its graph.
private theorem adj_of_pos {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} {i j : Fin N} (h : 0 < W i j)
    (hij : i ≠ j) : (SimpleGraph.fromRel fun i j => 0 < W i j).Adj i j :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨hij, Or.inl h⟩

/-! ### The path on three vertices -/

private noncomputable def pathThree : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

private theorem pathThree_nonneg : ∀ i j, 0 ≤ pathThree i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pathThree]

private theorem pathThree_symm : pathThree.IsSymm :=
  Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

private theorem pathThree_loop : ∀ i, pathThree i i = 0 := by
  intro i
  fin_cases i <;> rfl

private theorem pathThree_connected :
    (SimpleGraph.fromRel fun i j => 0 < pathThree i j).Connected := by
  have h01 := (adj_of_pos (W := pathThree) (i := 0) (j := 1) (by simp [pathThree])
    (by decide)).reachable
  have h12 := (adj_of_pos (W := pathThree) (i := 1) (j := 2) (by simp [pathThree])
    (by decide)).reachable
  have h0 : ∀ v, (SimpleGraph.fromRel fun i j => 0 < pathThree i j).Reachable 0 v := by
    intro v
    fin_cases v
    exacts [SimpleGraph.Reachable.refl _, h01, h01.trans h12]
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

private noncomputable def tauPathThree : Fin 3 → Fin 3 → ℝ :=
  ![![0, 5 / 3, 8 / 3], ![5 / 3, 0, 5 / 3], ![8 / 3, 5 / 3, 0]]

private theorem tauPathThree_isCoalescenceTime : IsCoalescenceTime pathThree tauPathThree := by
  refine ⟨fun i => by fin_cases i <;> rfl, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [tauPathThree, transProb, vertexWeight, pathThree, Fin.sum_univ_succ] <;> norm_num

private theorem effectivePopSize_pathThree :
    effectivePopSize pathThree tauPathThree = 8 / 3 := by
  simp [effectivePopSize, remeetingTime, statDist, transProb, vertexWeight, pathThree,
    tauPathThree, Fin.sum_univ_succ]
  norm_num

-- The coalescence times of the path are the only solution of the coalescence-time equations.
example {τ : Fin 3 → Fin 3 → ℝ} (hτ : IsCoalescenceTime pathThree τ) : τ = tauPathThree :=
  isCoalescenceTime_unique (by norm_num) pathThree_nonneg pathThree_symm pathThree_connected hτ
    tauPathThree_isCoalescenceTime

-- The weak-selection expansion on the path: `ρ(1 + δ) = 1/3 + δ/9 + O(δ²)`.
example : (fun δ => fixationProb pathThree (1 + δ) - (1 / 3 + δ / 9)) =O[𝓝 0] fun δ => δ ^ 2 := by
  have h := (fixationProb_weakSelection (by norm_num) pathThree pathThree_nonneg pathThree_symm
    pathThree_loop pathThree_connected tauPathThree tauPathThree_isCoalescenceTime).1
  refine h.congr_left fun δ => ?_
  rw [effectivePopSize_pathThree]
  norm_num
  ring

-- The path suppresses weak selection.
example : ∃ a b : ℝ, a < 1 ∧ 1 < b ∧
    (∀ r, a < r → r < 1 → completeFixation 3 r < fixationProb pathThree r) ∧
    (∀ r, 1 < r → r < b → fixationProb pathThree r < completeFixation 3 r) :=
  (fixationProb_weakSelection (by norm_num) pathThree pathThree_nonneg pathThree_symm
    pathThree_loop pathThree_connected tauPathThree tauPathThree_isCoalescenceTime).2.2
    (by rw [effectivePopSize_pathThree]; norm_num)

-- Neutral fixation on the path: `π_0 = 1/4` from the end vertex `0`, and `1/3` on average.
example : fixationProbFrom pathThree 1 {0} = 1 / 4 := by
  rw [fixationProbFrom_one (by norm_num) pathThree_nonneg pathThree_symm pathThree_connected]
  simp [statDist, vertexWeight, pathThree, Fin.sum_univ_succ]
  norm_num

example : fixationProb pathThree 1 = 1 / 3 := by
  rw [fixationProb_one (by norm_num) pathThree_nonneg pathThree_symm pathThree_connected]
  norm_num

/-! ### The star with three leaves -/

private noncomputable def starThree : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 1, 1; 1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0]

private theorem starThree_nonneg : ∀ i j, 0 ≤ starThree i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [starThree]

private theorem starThree_symm : starThree.IsSymm :=
  Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

private theorem starThree_loop : ∀ i, starThree i i = 0 := by
  intro i
  fin_cases i <;> rfl

private theorem starThree_connected :
    (SimpleGraph.fromRel fun i j => 0 < starThree i j).Connected := by
  have h : ∀ v : Fin 4, v ≠ 0 → (SimpleGraph.fromRel fun i j => 0 < starThree i j).Reachable 0 v :=
    fun v hv => (adj_of_pos (W := starThree) (by fin_cases v <;> simp_all [starThree])
      hv.symm).reachable
  have h0 : ∀ v, (SimpleGraph.fromRel fun i j => 0 < starThree i j).Reachable 0 v := by
    intro v
    by_cases hv : v = 0
    · rw [hv]
    · exact h v hv
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

private noncomputable def tauStarThree : Fin 4 → Fin 4 → ℝ :=
  ![![0, 2, 2, 2], ![2, 0, 3, 3], ![2, 3, 0, 3], ![2, 3, 3, 0]]

private theorem tauStarThree_isCoalescenceTime : IsCoalescenceTime starThree tauStarThree := by
  refine ⟨fun i => by fin_cases i <;> rfl, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [tauStarThree, transProb, vertexWeight, starThree, Fin.sum_univ_succ] <;> norm_num

private theorem effectivePopSize_starThree :
    effectivePopSize starThree tauStarThree = 3 := by
  simp [effectivePopSize, remeetingTime, statDist, transProb, vertexWeight, starThree,
    tauStarThree, Fin.sum_univ_succ]
  norm_num

-- The star suppresses weak selection.
example : ∃ a b : ℝ, a < 1 ∧ 1 < b ∧
    (∀ r, a < r → r < 1 → completeFixation 4 r < fixationProb starThree r) ∧
    (∀ r, 1 < r → r < b → fixationProb starThree r < completeFixation 4 r) :=
  (fixationProb_weakSelection (by norm_num) starThree starThree_nonneg starThree_symm
    starThree_loop starThree_connected tauStarThree tauStarThree_isCoalescenceTime).2.2
    (by rw [effectivePopSize_starThree]; norm_num)

/-! ### The cycle on four vertices -/

private noncomputable def cycleFour : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0]

private theorem cycleFour_nonneg : ∀ i j, 0 ≤ cycleFour i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cycleFour]

private theorem cycleFour_symm : cycleFour.IsSymm :=
  Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

private theorem cycleFour_loop : ∀ i, cycleFour i i = 0 := by
  intro i
  fin_cases i <;> rfl

private theorem cycleFour_connected :
    (SimpleGraph.fromRel fun i j => 0 < cycleFour i j).Connected := by
  have h01 := (adj_of_pos (W := cycleFour) (i := 0) (j := 1) (by simp [cycleFour])
    (by decide)).reachable
  have h12 := (adj_of_pos (W := cycleFour) (i := 1) (j := 2) (by simp [cycleFour])
    (by decide)).reachable
  have h03 := (adj_of_pos (W := cycleFour) (i := 0) (j := 3) (by simp [cycleFour])
    (by decide)).reachable
  have h0 : ∀ v, (SimpleGraph.fromRel fun i j => 0 < cycleFour i j).Reachable 0 v := by
    intro v
    fin_cases v
    exacts [SimpleGraph.Reachable.refl _, h01, h01.trans h12, h03]
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

private noncomputable def tauCycleFour : Fin 4 → Fin 4 → ℝ :=
  ![![0, 3, 4, 3], ![3, 0, 3, 4], ![4, 3, 0, 3], ![3, 4, 3, 0]]

private theorem tauCycleFour_isCoalescenceTime : IsCoalescenceTime cycleFour tauCycleFour := by
  refine ⟨fun i => by fin_cases i <;> rfl, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [tauCycleFour, transProb, vertexWeight, cycleFour, Fin.sum_univ_succ] <;> norm_num

private theorem effectivePopSize_cycleFour :
    effectivePopSize cycleFour tauCycleFour = 4 := by
  simp [effectivePopSize, remeetingTime, statDist, transProb, vertexWeight, cycleFour,
    tauCycleFour, Fin.sum_univ_succ]
  norm_num

-- On the cycle `N_eff = N`: the first-order coefficient is the complete graph's `1/4`.
example : (fun δ => fixationProb cycleFour (1 + δ) - (1 / 4 + δ / 4)) =O[𝓝 0] fun δ => δ ^ 2 := by
  have h := (fixationProb_weakSelection (by norm_num) cycleFour cycleFour_nonneg cycleFour_symm
    cycleFour_loop cycleFour_connected tauCycleFour tauCycleFour_isCoalescenceTime).1
  refine h.congr_left fun δ => ?_
  rw [effectivePopSize_cycleFour]
  norm_num
  ring

/-! ### A weighted path that amplifies weak selection -/

private noncomputable def weightedPath : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 5, 0, 0, 0; 5, 0, 1, 0, 0; 0, 1, 0, 1, 0; 0, 0, 1, 0, 5; 0, 0, 0, 5, 0]

private theorem weightedPath_nonneg : ∀ i j, 0 ≤ weightedPath i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [weightedPath]

private theorem weightedPath_symm : weightedPath.IsSymm :=
  Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

private theorem weightedPath_loop : ∀ i, weightedPath i i = 0 := by
  intro i
  fin_cases i <;> rfl

private theorem weightedPath_connected :
    (SimpleGraph.fromRel fun i j => 0 < weightedPath i j).Connected := by
  have h01 := (adj_of_pos (W := weightedPath) (i := 0) (j := 1) (by simp [weightedPath])
    (by decide)).reachable
  have h12 := (adj_of_pos (W := weightedPath) (i := 1) (j := 2) (by simp [weightedPath])
    (by decide)).reachable
  have h23 := (adj_of_pos (W := weightedPath) (i := 2) (j := 3) (by simp [weightedPath])
    (by decide)).reachable
  have h34 := (adj_of_pos (W := weightedPath) (i := 3) (j := 4) (by simp [weightedPath])
    (by decide)).reachable
  have h0 : ∀ v, (SimpleGraph.fromRel fun i j => 0 < weightedPath i j).Reachable 0 v := by
    intro v
    fin_cases v
    exacts [SimpleGraph.Reachable.refl _, h01, h01.trans h12, (h01.trans h12).trans h23,
      ((h01.trans h12).trans h23).trans h34]
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

private noncomputable def tauWeightedPath : Fin 5 → Fin 5 → ℝ :=
  ![![0, 2045 / 931, 13368 / 931, 23453 / 931, 24384 / 931],
    ![2045 / 931, 0, 12125 / 931, 1184 / 49, 23453 / 931],
    ![13368 / 931, 12125 / 931, 0, 12125 / 931, 13368 / 931],
    ![23453 / 931, 1184 / 49, 12125 / 931, 0, 2045 / 931],
    ![24384 / 931, 23453 / 931, 13368 / 931, 2045 / 931, 0]]

private theorem tauWeightedPath_isCoalescenceTime :
    IsCoalescenceTime weightedPath tauWeightedPath := by
  refine ⟨fun i => by fin_cases i <;> rfl, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [tauWeightedPath, transProb, vertexWeight, weightedPath, Fin.sum_univ_succ] <;> norm_num

private theorem effectivePopSize_weightedPath :
    effectivePopSize weightedPath tauWeightedPath = 4656 / 931 := by
  simp [effectivePopSize, remeetingTime, statDist, transProb, vertexWeight, weightedPath,
    tauWeightedPath, Fin.sum_univ_succ]
  norm_num

-- The weighted path amplifies weak selection.
example : ∃ a b : ℝ, a < 1 ∧ 1 < b ∧
    (∀ r, a < r → r < 1 → fixationProb weightedPath r < completeFixation 5 r) ∧
    (∀ r, 1 < r → r < b → completeFixation 5 r < fixationProb weightedPath r) :=
  (fixationProb_weakSelection (by norm_num) weightedPath weightedPath_nonneg weightedPath_symm
    weightedPath_loop weightedPath_connected tauWeightedPath
    tauWeightedPath_isCoalescenceTime).2.1 (by rw [effectivePopSize_weightedPath]; norm_num)

end DomainsTest.Biology.Ecology.DeathBirthWeakSelection
