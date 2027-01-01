/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarBipartiteSubcubicHamiltonianCircuitPlanarBipartiteSubcubicMemNP
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples of the planar bipartite Hamiltonian circuit language

A four-cycle has a bounded certificate. Removing one edge leaves a path with no Hamiltonian
circuit. Adding a reversed copy of one edge instead violates the edge list conditions.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace HamiltonianCircuitPlanarBipartiteSubcubicHamiltonianCircuitPlanarBipartiteSubcubicMemNP

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarBipartiteSubcubic
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph)
open SimpleGraph

private abbrev square : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (0, 3)])

private abbrev fourPath : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (2, 3)])

private def repeated : HamiltonianCycleUndirectedInstance :=
  (4, (1, 0) :: square.2)

private def corner (i : Fin 4) : ℝ × ℝ :=
  if i = 0 then (0, 0) else if i = 1 then (1, 0) else if i = 2 then (1, 1) else (0, 1)

private theorem square_adj (i j : Fin 4) :
    (Graph square).Adj i j ↔
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
    (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 3) ∨ (j = 3 ∧ i = 0) := by
  change (i ≠ j ∧ ((i.val, j.val) ∈ square.2 ∨ (j.val, i.val) ∈ square.2)) ↔ _
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 4000000 in
-- Each pair of oriented square edges gives a separate segment intersection goal.
private theorem square_planar : (Graph square).IsPlanar := by
  have inj : Function.Injective corner := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [corner, Prod.ext_iff] at h
  refine .inr ⟨corner, inj, fun _ _ h => inj.ne h.ne, ?_⟩
  intro a b c d hab hcd hne p hp
  have hab' := (square_adj a b).mp hab
  have hcd' := (square_adj c d).mp hcd
  rcases hab' with h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl, rfl⟩ <;>
    rcases hcd' with h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl, rfl⟩
  all_goals
    first
    | exact (hne rfl).elim
    | exact (hne (Set.pair_comm _ _)).elim
    | obtain ⟨⟨s, hs₀, hs₁, hx, hy⟩, ⟨t, ht₀, ht₁, hx', hy'⟩⟩ := hp
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      norm_num [corner, Prod.ext_iff] at hx hy hx' hy' ⊢
      grind

private theorem square_accepted :
    hamiltonianCircuitPlanarBipartiteSubcubicDec (bitEncode square) = true := by
  classical
  rw [hamiltonianCircuitPlanarBipartiteSubcubicDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨?_, ?_, square_planar, ?_⟩, ?_⟩
  · unfold HamiltonianCycleUndirected.WellFormed square
    decide
  · refine ⟨SimpleGraph.Coloring.mk (fun i => Fin.ofNat 2 i.val) ?_⟩
    intro a b h
    rcases (square_adj a b).mp h with h | h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl, rfl⟩ <;> decide
  · intro v
    have h := (Graph square).degree_lt_card_verts v
    exact Nat.le_of_lt_succ (h.trans_eq (Fintype.card_fin 4))
  · refine ⟨by decide, ?_⟩
    refine SimpleGraph.IsHamiltonian.of_cyclic_list (V := Fin 4) (Graph square) [0, 1, 2, 3, 0]
      (by decide) (by decide) ?_ (by decide) ?_ (by decide)
    · simp [List.isChain_cons_cons, square_adj]
    · intro v
      fin_cases v <;> decide

private theorem path_rejected :
    hamiltonianCircuitPlanarBipartiteSubcubicDec (bitEncode fourPath) = false := by
  classical
  rw [hamiltonianCircuitPlanarBipartiteSubcubicDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  intro h
  have hc : (Graph fourPath).IsHamiltonian := h.2.2
  rw [isHamiltonian_iff_cycleGraph_isContained (by rw [Fintype.card_fin]; decide),
    Fintype.card_fin] at hc
  obtain ⟨c⟩ := hc
  obtain ⟨i, hi⟩ := (Finite.injective_iff_bijective.mp c.injective').surjective (0 : Fin 4)
  have lone (v : Fin 4) : (Graph fourPath).Adj 0 v → v = 1 := by
    change (0 : Fin 4) ≠ v ∧ ((0, v.val) ∈ fourPath.2 ∨ (v.val, 0) ∈ fourPath.2) → _
    fin_cases v <;> decide
  have forced {j : Fin 4} (hij : (cycleGraph 4).Adj i j) : c j = 1 := by
    apply lone
    rw [← hi]
    exact c.toHom.map_rel' hij
  have two : ∀ u : Fin 4, ∃ v w, v ≠ w ∧ (cycleGraph 4).Adj u v ∧ (cycleGraph 4).Adj u w := by
    simp only [cycleGraph_adj']
    decide
  obtain ⟨j, k, hjk, hj, hk⟩ := two i
  exact hjk (c.injective' ((forced hj).trans (forced hk).symm))

private theorem repeated_rejected :
    hamiltonianCircuitPlanarBipartiteSubcubicDec (bitEncode repeated) = false := by
  classical
  rw [hamiltonianCircuitPlanarBipartiteSubcubicDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  intro h
  have hh := h.1.1.2.2 (1, 0) (by simp [repeated])
  exact hh.2.2.2 (by simp [repeated])

example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode square).length ∧ R (bitEncode square, w)) ∧
    (∀ w, w.length ≤ p.eval (bitEncode fourPath).length → R (bitEncode fourPath, w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode repeated).length → R (bitEncode repeated, w) = false) := by
  obtain ⟨p, R, hR, spec⟩ := hamiltonianCircuitPlanarBipartiteSubcubic_mem_NP
  have reject (x : List Bool) (hx : hamiltonianCircuitPlanarBipartiteSubcubicDec x = false)
      (w : List Bool) (hlen : w.length ≤ p.eval x.length) : R (x, w) = false := by
    cases he : R (x, w) with
    | false => rfl
    | true =>
      have h := (spec x).mpr ⟨w, hlen, he⟩
      simp [hx] at h
  exact ⟨p, R, hR, (spec _).mp square_accepted, reject _ path_rejected,
    reject _ repeated_rejected⟩

end HamiltonianCircuitPlanarBipartiteSubcubicHamiltonianCircuitPlanarBipartiteSubcubicMemNP
end CSLibExtTest.Complexity.NPComplete
