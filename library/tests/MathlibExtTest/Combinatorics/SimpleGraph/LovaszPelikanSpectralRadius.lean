/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.SimpleGraph.LovaszPelikanSpectralRadius

/-!
# Lovász–Pelikán spectral radius extremal theorem tests

Tests `SimpleGraph.largestAdjacencyEigenvalue`, path and star formulas on small paths and stars,
the equality and star-isomorphism branch on $P_3$, and the strict inequality
$2 \cos(\pi/5) < \sqrt{3}$ on $P_4$.
-/

@[expose] public section

namespace SimpleGraph.LovaszPelikanSpectralRadiusTest

/-- $P_1$ has largest adjacency eigenvalue $0 = 2 \cos(\pi / 2)$. -/
example : (pathGraph 1).largestAdjacencyEigenvalue = 0 := by
  rw [largestAdjacencyEigenvalue_pathGraph 1 le_rfl]
  norm_num [Real.cos_pi_div_two]

/-- $P_2$ has largest adjacency eigenvalue $1 = 2 \cos(\pi / 3)$. -/
example : (pathGraph 2).largestAdjacencyEigenvalue = 1 := by
  rw [largestAdjacencyEigenvalue_pathGraph 2 (by omega)]
  norm_num [Real.cos_pi_div_three]

/-- $K_{1,0}$ has largest adjacency eigenvalue $0$. -/
example : (starGraph (0 : Fin 1)).largestAdjacencyEigenvalue = 0 := by
  rw [largestAdjacencyEigenvalue_starGraph]
  norm_num

/-- $K_{1,3}$ has largest adjacency eigenvalue $\sqrt{3}$. -/
example : (starGraph (0 : Fin 4)).largestAdjacencyEigenvalue = Real.sqrt 3 := by
  rw [largestAdjacencyEigenvalue_starGraph]
  norm_num

/-- $P_3$ achieves both bounds with equality and is isomorphic to a star $K_{1,2}$ from the
theorem's small-order branch, giving $\lambda_1(P_3) = 2 \cos(\pi / 4) = \sqrt{2}$. -/
example :
    (pathGraph 3).largestAdjacencyEigenvalue = 2 * Real.cos (Real.pi / 4) ∧
      (pathGraph 3).largestAdjacencyEigenvalue = Real.sqrt 2 ∧
      ∃ c : Fin 3, Nonempty (pathGraph 3 ≃g starGraph c) := by
  have hP3 : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have hlp := lovasz_pelikan_largestAdjacencyEigenvalue_of_isTree (pathGraph 3) hP3
  have h1 : (pathGraph 3).largestAdjacencyEigenvalue = 2 * Real.cos (Real.pi / 4) := by
    rw [largestAdjacencyEigenvalue_pathGraph 3 (by omega)]
    norm_num
  have h2 : (pathGraph 3).largestAdjacencyEigenvalue = Real.sqrt 2 := by
    have hres := (hlp.2.2.2.2 (by simp)).2.2.2
    norm_num at hres
    exact hres
  exact ⟨h1, h2, (hlp.2.2.2.2 (by simp)).2.1⟩

/-- $P_4$ achieves the Lovász–Pelikán lower bound with equality, and fails the star upper bound
strictly, giving $2 \cos(\pi/5) < \sqrt{3}$. -/
example :
    2 * Real.cos (Real.pi / 5) = (pathGraph 4).largestAdjacencyEigenvalue ∧
      (pathGraph 4).largestAdjacencyEigenvalue <
        (starGraph (0 : Fin 4)).largestAdjacencyEigenvalue := by
  have hP4 : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have hlp := lovasz_pelikan_largestAdjacencyEigenvalue_of_isTree (pathGraph 4) hP4
  have hpath : (pathGraph 4).largestAdjacencyEigenvalue = 2 * Real.cos (Real.pi / 5) := by
    rw [largestAdjacencyEigenvalue_pathGraph 4 (by omega)]
    norm_num
  have hstar : (starGraph (0 : Fin 4)).largestAdjacencyEigenvalue = Real.sqrt 3 := by
    rw [largestAdjacencyEigenvalue_starGraph]
    norm_num
  have hnot_star :
      ¬ ∃ c : Fin 4, Nonempty (pathGraph 4 ≃g starGraph c) := by
    rintro ⟨c, ⟨e⟩⟩
    have hc : (starGraph c).degree c = 3 := by
      rw [degree_starGraph_center, Fintype.card_fin]
    have hp : (pathGraph 4).degree (e.symm c) ≤ 2 := by
      have hall : ∀ v : Fin 4, (pathGraph 4).degree v ≤ 2 := by decide
      exact hall (e.symm c)
    have heq_deg : (starGraph c).degree c = (pathGraph 4).degree (e.symm c) :=
      (e.symm.degree_eq c).symm
    rw [hc] at heq_deg
    omega
  have hlt : (pathGraph 4).largestAdjacencyEigenvalue < Real.sqrt 3 := by
    refine lt_of_le_of_ne ?_ ?_
    · have hle := hlp.2.1
      norm_num at hle
      exact hle
    · intro heq
      apply hnot_star
      have hiff := hlp.2.2.2.1 (by simp)
      norm_num at hiff
      exact hiff.mp heq
  exact ⟨hpath.symm, hlt.trans_eq hstar.symm⟩

end SimpleGraph.LovaszPelikanSpectralRadiusTest
