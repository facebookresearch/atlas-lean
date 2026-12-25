/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.ChemicalGraphTheory.SzegedWienerIndexInequality
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases

/-!
# Klavžar–Rajapakse–Gutman Szeged–Wiener theorem tests

Checks equality on trees ($K_2$ and $K_{1,3}$) and clique-block graphs ($K_3$), and strict
inequality on the non-complete block graph $C_4$.
-/

@[expose] public section

namespace Domains.Chemistry.ChemicalGraphTheory

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)
open WantedExt.Chemistry.ChemicalGraphTheory

/- On the $2$-vertex star $K_{1,1}$, the Szeged and Wiener indices agree. -/
example : szegedIndexOfGraph (SimpleGraph.starGraph (0 : Fin 2)) =
    wienerIndex (SimpleGraph.starGraph (0 : Fin 2)) Finset.univ :=
  szegedIndexOfGraph_eq_wienerIndex_of_isTree 2 _ (SimpleGraph.isTree_starGraph 0)

/- On the $4$-vertex star $K_{1,3}$, the Szeged and Wiener indices agree. -/
example : szegedIndexOfGraph (SimpleGraph.starGraph (0 : Fin 4)) =
    wienerIndex (SimpleGraph.starGraph (0 : Fin 4)) Finset.univ :=
  szegedIndexOfGraph_eq_wienerIndex_of_isTree 4 _ (SimpleGraph.isTree_starGraph 0)

/- On the triangle $K_3$, every block is complete so $\operatorname{Sz}(K_3) = W(K_3)$. -/
example : szegedIndexOfGraph (⊤ : SimpleGraph (Fin 3)) =
    wienerIndex (⊤ : SimpleGraph (Fin 3)) Finset.univ := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v => ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1).reachable
    · exact (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2).reachable
  exact (wienerIndex_le_szegedIndexOfGraph 3 (⊤ : SimpleGraph (Fin 3)) hconn).2.mpr
    fun _ _ _ _ _ _ hne => hne

private def c4 : SimpleGraph (Fin 4) where
  Adj u v := (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> omega⟩

private instance : DecidableRel c4.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private def c4Next (v : Fin 4) : Fin 4 :=
  ⟨(v.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩

private theorem c4_adj_next (v : Fin 4) : c4.Adj v (c4Next v) :=
  Or.inl rfl

/- On the $4$-cycle $C_4$, the entire vertex set is a non-complete block so
$W(C_4) < \operatorname{Sz}(C_4)$. -/
example : wienerIndex c4 Finset.univ < szegedIndexOfGraph c4 := by
  have hconn : c4.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v => ?_⟩
    have h01 : c4.Adj 0 1 := by decide
    have h12 : c4.Adj 1 2 := by decide
    have h23 : c4.Adj 2 3 := by decide
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
  have hnonsep : IsNonseparableVertexSet c4 Set.univ := by
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨0, Set.mem_univ _⟩, fun w => ?_⟩
      obtain ⟨p⟩ := hconn 0 w.1
      exact ⟨p.induce Set.univ fun _ _ => Set.mem_univ _⟩
    · intro x _ _
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      let v1 := c4Next x
      let v2 := c4Next v1
      let v3 := c4Next v2
      have hx1 : v1 ≠ x := by fin_cases x <;> decide
      have hx2 : v2 ≠ x := by fin_cases x <;> decide
      have hx3 : v3 ≠ x := by fin_cases x <;> decide
      have h12 : (c4.induce (Set.univ \ {x})).Adj
          ⟨v1, Set.mem_univ _, hx1⟩ ⟨v2, Set.mem_univ _, hx2⟩ := c4_adj_next v1
      have h23 : (c4.induce (Set.univ \ {x})).Adj
          ⟨v2, Set.mem_univ _, hx2⟩ ⟨v3, Set.mem_univ _, hx3⟩ := c4_adj_next v2
      refine ⟨⟨v1, Set.mem_univ _, hx1⟩, fun ⟨w, hw⟩ => ?_⟩
      have hor : w = v1 ∨ w = v2 ∨ w = v3 := by
        have hwx : w ≠ x := hw.2
        fin_cases x <;> fin_cases w <;> simp_all [v1, v2, v3, c4Next]
      rcases hor with rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact h12.reachable
      · exact h12.reachable.trans h23.reachable
  have hblock : IsBlockVertexSet c4 Set.univ :=
    ⟨hnonsep, fun _ _ hsub => Set.eq_univ_of_univ_subset hsub⟩
  have hres := wienerIndex_le_szegedIndexOfGraph 4 c4 hconn
  have hne : szegedIndexOfGraph c4 ≠ wienerIndex c4 Finset.univ := by
    intro heq
    have hadj : c4.Adj 0 2 := hres.2.mp heq Set.univ hblock 0 (Set.mem_univ _) 2
      (Set.mem_univ _) (by decide)
    exact (by decide : ¬ c4.Adj 0 2) hadj
  exact lt_of_le_of_ne hres.1 hne.symm

end Domains.Chemistry.ChemicalGraphTheory
