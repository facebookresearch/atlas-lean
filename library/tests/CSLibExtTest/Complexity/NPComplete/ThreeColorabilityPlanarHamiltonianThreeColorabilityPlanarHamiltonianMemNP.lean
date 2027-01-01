/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonianThreeColorabilityPlanarHamiltonianMemNP
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum

/-!
# Tests for 3-COLORABILITY on planar Hamiltonian graphs in NP

The polynomially bounded verifier given by membership in NP is applied to one yes-instance, a
4-cycle with a diagonal, and to no-instances that each fail one condition: `K₄` is not 3-colorable,
`K₂,₂,₃` is 3-colorable and Hamiltonian but not planar, a path is not Hamiltonian, one instance asks
for four colors, and one lists an edge in both orientations.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonianThreeColorabilityPlanarHamiltonianMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonian

private theorem adj_iff (i : GraphColoringInstance) (u v : Fin i.1) : (Graph i).Adj u v ↔
    u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private instance instDecidableAdj (i : GraphColoringInstance) : DecidableRel (Graph i).Adj :=
  fun u v => decidable_of_iff _ (adj_iff i u v).symm

private abbrev diamond : GraphColoringInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)], 3)

private abbrev complete : GraphColoringInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)], 3)

-- The parts of `K₂,₂,₃` are `{0, 1}`, `{2, 3}` and `{4, 5, 6}`.
private abbrev tripartite : GraphColoringInstance :=
  (7, [(0, 2), (0, 3), (1, 2), (1, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 4),
    (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)], 3)

private abbrev path : GraphColoringInstance := (4, [(0, 1), (1, 2), (2, 3)], 3)

private abbrev fourColors : GraphColoringInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)], 4)

private abbrev doubled : GraphColoringInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 0)], 3)

private theorem diamond_isHamiltonian : (Graph diamond).IsHamiltonian := by
  let w : (Graph diamond).Walk 0 0 :=
    .cons (show (Graph diamond).Adj 0 1 by decide) (.cons (show (Graph diamond).Adj 1 2 by decide)
      (.cons (show (Graph diamond).Adj 2 3 by decide)
        (.cons (show (Graph diamond).Adj 3 0 by decide) .nil)))
  refine fun _ => ⟨0, w, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨?_, by simp [w]⟩⟩
  simp [w, SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff]

private theorem tripartite_isHamiltonian : (Graph tripartite).IsHamiltonian := by
  let w : (Graph tripartite).Walk 4 4 :=
    .cons (show (Graph tripartite).Adj 4 0 by decide)
      (.cons (show (Graph tripartite).Adj 0 5 by decide)
        (.cons (show (Graph tripartite).Adj 5 2 by decide)
          (.cons (show (Graph tripartite).Adj 2 6 by decide)
            (.cons (show (Graph tripartite).Adj 6 3 by decide)
              (.cons (show (Graph tripartite).Adj 3 1 by decide)
                (.cons (show (Graph tripartite).Adj 1 4 by decide) .nil))))))
  refine fun _ => ⟨4, w, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨?_, by simp [w]⟩⟩
  simp [w, SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff]

-- The sum of the degrees is `32`, and a planar graph on seven vertices has at most `30`.
private theorem tripartite_not_isPlanar : ¬(Graph tripartite).IsPlanar := by
  intro h
  have hsum := (SimpleGraph.IsPlanar.degree_sum_bounds _ h (by simp)).1
  revert hsum
  decide

-- The corners of a square, with one diagonal.
private noncomputable def corner (v : Fin 4) : ℝ × ℝ :=
  (if v = 1 ∨ v = 2 then 1 else 0, if v = 2 ∨ v = 3 then 1 else 0)

private theorem diamond_isPlanar : (Graph diamond).IsPlanar := by
  refine .inr ⟨corner, ?_, ?_, ?_⟩
  · intro v w h
    fin_cases v <;> fin_cases w <;> simp_all [corner]
  · intro v w h
    fin_cases v <;> fin_cases w <;> first | exact absurd h (by decide) | simp [corner]
  · rintro v w x y h₁ h₂ hne p ⟨⟨s, hs₀, hs₁, hx, hy⟩, ⟨t, ht₀, ht₁, hx', hy'⟩⟩
    fin_cases v <;> fin_cases w <;> first
      | exact absurd h₁ (by decide)
      | fin_cases x <;> fin_cases y <;> first
        | exact absurd h₂ (by decide)
        | exact absurd rfl hne
        | exact absurd (Set.pair_comm _ _) hne
        | simp [corner] at hx hy hx' hy' ⊢
          first
          | have e : p = (0, 0) := Prod.ext (by linarith) (by linarith)
            simp [e]
            done
          | have e : p = (1, 0) := Prod.ext (by linarith) (by linarith)
            simp [e]
            done
          | have e : p = (1, 1) := Prod.ext (by linarith) (by linarith)
            simp [e]
            done
          | have e : p = (0, 1) := Prod.ext (by linarith) (by linarith)
            simp [e]
            done
          | linarith

private theorem diamond_accepted :
    threeColorabilityPlanarHamiltonianDec (bitEncode diamond) = true := by
  simp only [threeColorabilityPlanarHamiltonianDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold GraphColoring.WellFormed; decide, rfl, diamond_isPlanar, by decide,
    diamond_isHamiltonian⟩, ⟨SimpleGraph.Coloring.mk (![0, 1, 2, 1] : Fin 4 → Fin 3) ?_⟩⟩
  intro u v
  revert u v
  decide

-- `K₂,₂,₃` meets every condition except planarity.
example : GraphColoring.WellFormed tripartite ∧ tripartite.2.2 = 3 ∧ 3 ≤ tripartite.1 ∧
    (Graph tripartite).IsHamiltonian ∧ GraphColoring.GraphColoringFeasible tripartite := by
  refine ⟨by unfold GraphColoring.WellFormed; decide, rfl, by decide, tripartite_isHamiltonian,
    ⟨SimpleGraph.Coloring.mk (![0, 0, 1, 1, 2, 2, 2] : Fin 7 → Fin 3) ?_⟩⟩
  intro u v
  revert u v
  decide

private theorem complete_not_feasible : ¬GraphColoring.GraphColoringFeasible complete := by
  rintro ⟨c⟩
  have h : ∀ f : Fin 4 → Fin 3, ∃ u v, u ≠ v ∧ f u = f v := by decide
  obtain ⟨u, v, huv, he⟩ := h c
  have hadj : ∀ u v : Fin 4, u ≠ v → (Graph complete).Adj u v := by decide
  exact c.valid (hadj u v huv) he

-- The edge between `0` and `1` is a bridge, and a Hamiltonian graph has none.
private theorem path_not_isHamiltonian : ¬(Graph path).IsHamiltonian := by
  apply SimpleGraph.IsBridge.not_isHamiltonian (e := s(0, 1))
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨d, -, h₀, h₁⟩ := p.exists_boundary_dart {0} rfl (by simp)
  have hd := SimpleGraph.deleteEdges_adj.mp d.adj
  rw [Set.mem_singleton_iff] at h₀ h₁
  rw [h₀] at hd
  have : ∀ v : Fin 4, (Graph path).Adj 0 v → v = 1 := by decide
  exact hd.2 (by rw [this _ hd.1]; rfl)

-- One verifier with a polynomial bound separates the yes-instance from the no-instances.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode diamond).length ∧
      V (bitEncode diamond, w) = true) ∧
    ∀ i ∈ [complete, tripartite, path, fourColors, doubled], ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode i).length → V (bitEncode i, w) = false := by
  obtain ⟨p, V, hV, h⟩ := threeColorabilityPlanarHamiltonian_mem_NP
  refine ⟨p, V, hV, (h _).mp diamond_accepted,
    fun i hi w hw => Bool.eq_false_iff.mpr fun hyes => ?_⟩
  have hdec := (h _).mpr ⟨w, hw, hyes⟩
  simp only [threeColorabilityPlanarHamiltonianDec, bitDecode_bitEncode, decide_eq_true_eq] at hdec
  obtain ⟨⟨hwell, hK, hplanar, -, hham⟩, hcol⟩ := hdec
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact complete_not_feasible hcol
  · exact tripartite_not_isPlanar hplanar
  · exact path_not_isHamiltonian hham
  · exact absurd hK (by decide)
  · exact absurd hwell (by unfold GraphColoring.WellFormed; decide)

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonianThreeColorabilityPlanarHamiltonianMemNP
