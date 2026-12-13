/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.BridgeCrossing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # A weighted bridge attached to a triangle -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.BridgeCrossing MathlibExt.Probability.FiniteMarkovChain
namespace MathlibExtTest.BridgeCrossing

private def graph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i ≠ 3 ∧ j ≠ 3)
  symm := ⟨fun i j h ↦ ⟨Ne.symm h.1, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
private lemma hub (i : Fin 4) : graph.Reachable 0 i := by
  by_cases e : i = 0
  · subst i; exact .refl _
  · exact (show graph.Adj 0 i from ⟨Ne.symm e, Or.inl rfl⟩).reachable
private def net (q : ℝ) (hq : 0 < q) : Network 2 where
  graph := graph
  connected := ⟨fun i j ↦ (hub i).symm.trans (hub j)⟩
  w i j := if i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i ≠ 3 ∧ j ≠ 3) then if i = 3 ∨ j = 3 then q else 1 else 0
  nonneg i j := by split_ifs <;> positivity
  symmetric i j := by fin_cases i <;> fin_cases j <;> rfl
  positive i j := by change _ ↔ i ≠ j ∧ _; split_ifs <;> simp_all

private lemma br : graph.IsBridge s(0, 3) := by
  rw [SimpleGraph.isBridge_iff]; intro h
  let g := graph.deleteEdges {s(0, 3)}
  have closed (i j : Fin 4) (a : g.Adj i j) (hi : i ≠ 3) : j ≠ 3 := by
    rintro rfl; have h := SimpleGraph.deleteEdges_adj.mp a; obtain ⟨_, l|l|l⟩ := h.1
    · exact h.2 (by simp [l])
    · exact (by decide : (3 : Fin 4) ≠ 0) l
    · exact l.2 rfl
  have all (j : Fin 4) (h : Relation.ReflTransGen g.Adj 0 j) : j ≠ 3 := by
    induction h with
    | refl => decide
    | tail _ a ih => exact closed _ _ a ih
  exact all 3 ((g.reachable_iff_reflTransGen ..).mp h) rfl
private lemma side (q : ℝ) (hq : 0 < q) : shore (net q hq) 0 3 = ({0, 1, 2} : Finset (Fin 4)) := by
  classical
  ext i; change i ∈ univ.filter (fun x ↦ (graph.deleteEdges {s(0, 3)}).Reachable 0 x) ↔ _
  rw [mem_filter]; simp only [mem_univ, true_and]
  let g := graph.deleteEdges {s(0, 3)}
  have adj (i : Fin 4) (h1 : i ≠ 0) (h2 : i ≠ 3) : g.Adj 0 i := SimpleGraph.deleteEdges_adj.mpr
    ⟨⟨Ne.symm h1, Or.inl rfl⟩, by simp [h2]⟩
  fin_cases i
  · exact iff_of_true (.refl _) (by decide)
  · exact iff_of_true (adj 1 (by decide) (by decide)).reachable (by decide)
  · exact iff_of_true (adj 2 (by decide) (by decide)).reachable (by decide)
  · exact iff_of_false (SimpleGraph.isBridge_iff.mp br) (by decide)
private lemma passage (q : ℝ) (hq : 0 < q) :
    mean (net q hq) 0 0 = 0 ∧ mean (net q hq) 1 0 = 2 ∧ mean (net q hq) 2 0 = 2 := by
  let W := net q hq; let f (i : Fin 4) : ℝ := if i = 0 then 0 else if i = 3 then 1 else 2
  have e := (lintegral_hittingAfter_unique (chain W) {0} (fun i ↦ hits W i 0)).2.2.2 f
  have step (i : Fin 4) (out : i ∉ ({0} : Set (Fin 4))) :
      f i = 1 + ∑ j, (chain W).prob i j * f j := by
    fin_cases i <;> norm_num [f, W, chain, degree, net, Fin.sum_univ_succ, hq.ne'] at *
  have eq := e step (by rintro _ rfl; simp [f])
  exact ⟨(congrFun eq 0).symm, (congrFun eq 1).symm, (congrFun eq 2).symm⟩

-- Expected visit counts at the gateway, the two other triangle vertices and the target.
private lemma counts (i : Fin 4) :
    (∫⁻ z, visitsBefore (3 : Fin 4) {i} z ∂law (net 1 (by norm_num)) 0) =
      if i = 0 then 3 else if i = 3 then 0 else 2 := by
  rw [occupation _ br, side]
  fin_cases i <;> norm_num [net, degree, Set.indicator, Fin.sum_univ_succ] <;>
    norm_cast

-- The outward mean and variance vary with bridge conductance; the reverse mean stays one.
-- Increasing just that edge from one to two reduces the outward mean from 7 to 4, not to 7/2.
private lemma check (q : ℝ) (hq : 0 < q) :
    mean (net q hq) 0 3 = (6 + q) / q ∧ mean (net q hq) 3 0 = 1 ∧
    variance (elapsed 3) (law (net q hq) 0) = ((6 + q) / q) ^ 2 - (6 + q) / q + 16 / q := by
  let W := net q hq
  have m := crossing_means W br; have v := (crossing_variance W br).2
  change _ ∧ _ ∧ _ at m; rw [show shore W 0 3 = ({0, 1, 2} : Finset (Fin 4)) from side ..] at m v
  have c : ({0, 1, 2} : Finset (Fin 4))ᶜ = {3} := by decide
  rw [c] at m
  obtain ⟨e0, e1, e2⟩ := passage q hq
  have m0 : mean W 0 3 = (6 + q) / q := by
    rw [m.1]; norm_num [W, net, degree, Fin.sum_univ_succ]; ring
  have m3 : mean W 3 0 = 1 := by rw [m.2.1]; norm_num [W, net, degree, Fin.sum_univ_succ, hq.ne']
  refine ⟨m0, m3, ?_⟩; rw [v, m0]; simp only [W]
  norm_num [sum_insert, sum_singleton, e0, e1, e2]
  norm_num [net, degree, Fin.sum_univ_succ]

example : mean (net 1 (by norm_num)) 0 3 = 7 ∧ mean (net 1 (by norm_num)) 3 0 = 1 ∧
    variance (elapsed 3) (law (net 1 (by norm_num)) 0) = 58 := by
  convert! check 1 (by norm_num) using 1 <;> norm_num
example : mean (net 2 (by norm_num)) 0 3 = 4 ∧ mean (net 2 (by norm_num)) 3 0 = 1 ∧
    variance (elapsed 3) (law (net 2 (by norm_num)) 0) = 20 := by
  convert! check 2 (by norm_num) using 1 <;> norm_num

end MathlibExtTest.BridgeCrossing
