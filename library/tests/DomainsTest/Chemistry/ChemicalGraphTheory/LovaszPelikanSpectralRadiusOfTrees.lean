/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ChemicalGraphTheory.LovaszPelikanSpectralRadiusOfTrees
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Lovász–Pelikán spectral radius extremal theorem for trees

Tests the exact path and star spectral radius formulas on small paths and stars, the equality case
$P_3 \simeq K_{1,2}$ at $n = 3$, and the strict inequality $2 \cos(\pi/5) < \sqrt{3}$ between
$P_4$ and $K_{1,3}$ at $n = 4$.
-/

@[expose] public section

namespace Domains.Chemistry.ChemicalGraphTheory

open WantedExt.Chemistry.ChemicalGraphTheory

/-- $P_1$ has largest adjacency eigenvalue $0 = 2 \cos(\pi / 2)$. -/
example : largestAdjacencyEigenvalue (SimpleGraph.pathGraph 1) = 0 := by
  rw [largestAdjacencyEigenvalue_pathGraph 1 le_rfl]
  norm_num [Real.cos_pi_div_two]

/-- $P_2$ has largest adjacency eigenvalue $1 = 2 \cos(\pi / 3)$. -/
example : largestAdjacencyEigenvalue (SimpleGraph.pathGraph 2) = 1 := by
  rw [largestAdjacencyEigenvalue_pathGraph 2 (by omega)]
  norm_num [Real.cos_pi_div_three]

/-- $K_{1,0}$ has largest adjacency eigenvalue $0$. -/
example : largestAdjacencyEigenvalue (SimpleGraph.starGraph (0 : Fin 1)) = 0 := by
  rw [largestAdjacencyEigenvalue_starGraph]
  norm_num

/-- $K_{1,3}$ has largest adjacency eigenvalue $\sqrt{3}$. -/
example : largestAdjacencyEigenvalue (SimpleGraph.starGraph (0 : Fin 4)) = Real.sqrt 3 := by
  rw [largestAdjacencyEigenvalue_starGraph]
  norm_num

/-- $P_3$ achieves both bounds with equality since $P_3 \simeq K_{1,2}$, giving
$\lambda_1(P_3) = 2 \cos(\pi / 4) = \sqrt{2}$. -/
example :
    largestAdjacencyEigenvalue (SimpleGraph.pathGraph 3) = 2 * Real.cos (Real.pi / 4) ∧
      largestAdjacencyEigenvalue (SimpleGraph.pathGraph 3) = Real.sqrt 2 := by
  have hP3 : (SimpleGraph.pathGraph 3).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  have hlp := lovasz_pelikan_largestAdjacencyEigenvalue_of_isTree 3 (SimpleGraph.pathGraph 3) hP3
  have e : SimpleGraph.pathGraph 3 ≃g SimpleGraph.starGraph (1 : Fin 3) :=
    { toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := fun {a b} => by
        fin_cases a <;> fin_cases b <;>
          simp [SimpleGraph.pathGraph_adj, SimpleGraph.starGraph_adj] }
  have h1 : largestAdjacencyEigenvalue (SimpleGraph.pathGraph 3) =
      2 * Real.cos (Real.pi / 4) := by
    rw [largestAdjacencyEigenvalue_pathGraph 3 (by omega)]
    norm_num
  have h2 : largestAdjacencyEigenvalue (SimpleGraph.pathGraph 3) = Real.sqrt 2 := by
    have hres := (hlp.2.2.2.2 (by omega)).2.2.2
    norm_num at hres
    exact hres
  have hstar_iso : Nonempty (SimpleGraph.pathGraph 3 ≃g SimpleGraph.starGraph (1 : Fin 3)) :=
    ⟨e⟩
  exact hstar_iso.elim fun _ => ⟨h1, h2⟩

/-- $P_4$ achieves the Lovász–Pelikán lower bound with equality, and fails the star upper bound
strictly, giving $2 \cos(\pi/5) < \sqrt{3}$. -/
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
    have hcard :
        (Finset.univ.filter fun w : Fin 4 => (SimpleGraph.starGraph c).Adj c w).card ≤
          (Finset.univ.filter fun u : Fin 4 =>
            (SimpleGraph.pathGraph 4).Adj (e.symm c) u).card := by
      refine Finset.card_le_card_of_injOn e.symm ?_ ?_
      · intro w hw
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
        exact e.symm.map_rel_iff.mpr hw
      · exact fun _ _ _ _ h => e.symm.injective h
    have hfalse : ∀ v c : Fin 4,
        ¬ ((Finset.univ.filter fun w : Fin 4 => (SimpleGraph.starGraph c).Adj c w).card ≤
          (Finset.univ.filter fun u : Fin 4 =>
            (SimpleGraph.pathGraph 4).Adj v u).card) := by
      decide
    exact hfalse (e.symm c) c hcard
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

end Domains.Chemistry.ChemicalGraphTheory
