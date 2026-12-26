/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ChemicalGraphTheory.LovaszPelikanSpectralRadiusOfTrees
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.NormNum

/-!
# Lovász–Pelikán spectral radius extremal theorem for trees

Wrapper tests for `WantedExt.Chemistry.ChemicalGraphTheory` theorems on small paths and stars,
$P_3 \simeq K_{1,2}$ at $n = 3$, and $2 \cos(\pi/5) < \sqrt{3}$ on $P_4$.
-/

@[expose] public section

namespace DomainsTest.Chemistry.ChemicalGraphTheory

open Domains.Chemistry.ChemicalGraphTheory
open WantedExt.Chemistry.ChemicalGraphTheory

example : largestAdjacencyEigenvalue (SimpleGraph.pathGraph 1) = 0 := by
  rw [largestAdjacencyEigenvalue_pathGraph 1 le_rfl]
  norm_num [Real.cos_pi_div_two]

example : largestAdjacencyEigenvalue (SimpleGraph.starGraph (0 : Fin 4)) = Real.sqrt 3 := by
  rw [largestAdjacencyEigenvalue_starGraph]
  norm_num

example :
    largestAdjacencyEigenvalue (SimpleGraph.pathGraph 3) = 2 * Real.cos (Real.pi / 4) ∧
      largestAdjacencyEigenvalue (SimpleGraph.pathGraph 3) = Real.sqrt 2 ∧
      ∃ c : Fin 3, Nonempty (SimpleGraph.pathGraph 3 ≃g SimpleGraph.starGraph c) := by
  have hP3 : (SimpleGraph.pathGraph 3).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  have hlp := lovasz_pelikan_largestAdjacencyEigenvalue_of_isTree 3 (SimpleGraph.pathGraph 3) hP3
  have h1 : largestAdjacencyEigenvalue (SimpleGraph.pathGraph 3) =
      2 * Real.cos (Real.pi / 4) := by
    rw [largestAdjacencyEigenvalue_pathGraph 3 (by omega)]
    norm_num
  have h2 : largestAdjacencyEigenvalue (SimpleGraph.pathGraph 3) = Real.sqrt 2 := by
    have hres := (hlp.2.2.2.2 (by omega)).2.2.2
    norm_num at hres
    exact hres
  exact ⟨h1, h2, (hlp.2.2.2.2 (by omega)).2.1⟩

example :
    2 * Real.cos (Real.pi / 5) = largestAdjacencyEigenvalue (SimpleGraph.pathGraph 4) ∧
      largestAdjacencyEigenvalue (SimpleGraph.pathGraph 4) <
        largestAdjacencyEigenvalue (SimpleGraph.starGraph (0 : Fin 4)) := by
  have hP4 : (SimpleGraph.pathGraph 4).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  have hlp := lovasz_pelikan_largestAdjacencyEigenvalue_of_isTree 4 (SimpleGraph.pathGraph 4) hP4
  have hpath : largestAdjacencyEigenvalue (SimpleGraph.pathGraph 4) =
      2 * Real.cos (Real.pi / 5) := by
    rw [largestAdjacencyEigenvalue_pathGraph 4 (by omega)]
    norm_num
  have hstar : largestAdjacencyEigenvalue (SimpleGraph.starGraph (0 : Fin 4)) = Real.sqrt 3 := by
    rw [largestAdjacencyEigenvalue_starGraph]
    norm_num
  have hnot_star :
      ¬ ∃ c : Fin 4, Nonempty (SimpleGraph.pathGraph 4 ≃g SimpleGraph.starGraph c) := by
    rintro ⟨c, ⟨e⟩⟩
    have hc : (SimpleGraph.starGraph c).degree c = 3 := by
      rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin]
    have hp : (SimpleGraph.pathGraph 4).degree (e.symm c) ≤ 2 := by
      have hall : ∀ v : Fin 4, (SimpleGraph.pathGraph 4).degree v ≤ 2 := by decide
      exact hall (e.symm c)
    have heq_deg : (SimpleGraph.starGraph c).degree c =
        (SimpleGraph.pathGraph 4).degree (e.symm c) :=
      (e.symm.degree_eq c).symm
    rw [hc] at heq_deg
    omega
  have hlt : largestAdjacencyEigenvalue (SimpleGraph.pathGraph 4) < Real.sqrt 3 := by
    refine lt_of_le_of_ne ?_ ?_
    · have hle := hlp.2.1
      norm_num at hle
      exact hle
    · intro heq
      apply hnot_star
      have hiff := hlp.2.2.2.1 (le_refl 4)
      norm_num at hiff
      exact hiff.mp heq
  exact ⟨hpath.symm, hlt.trans_eq hstar.symm⟩

end DomainsTest.Chemistry.ChemicalGraphTheory
