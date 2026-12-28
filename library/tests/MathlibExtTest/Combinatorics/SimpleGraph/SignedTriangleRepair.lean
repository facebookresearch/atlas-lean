/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.SignedTriangleRepair
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open SimpleGraph TopEdgeLabeling Finset

-- Two, three and four vertices in the three classes. Brute-force minimization
-- would involve 512 colorings; use the unequal-class certificate instead.
private def classes (i : Fin 9) : Fin 3 := if i.val < 2 then 0 else if i.val < 5 then 1 else 2
private abbrev sample := threeClassSigning classes
example : sample.frustrationIndex = 6 ∧ sample.unbalancedTriples.card = 24 := by
  have h := threeClass_frustration_exact classes
  have sz : ∀ g : Fin 3, (univ.filter (fun i => classes i = g)).card =
      (if g = 0 then 2 else if g = 1 then 3 else 4) := by decide +kernel
  dsimp only at h; simp only [sz] at h; exact ⟨h.2, h.1⟩

-- The constant cannot be reduced by taking larger graphs: this entire family
-- satisfies 3t = nf, not just a single numerical example.
example (m : ℕ) : let σ := threeClassSigning (Prod.fst : Fin 3 × Fin m → Fin 3)
    σ.frustrationIndex = m^2 ∧ σ.unbalancedTriples.card = m^3 := by
  have h := threeClass_frustration_exact (Prod.fst : Fin 3 × Fin m → Fin 3)
  have sz (g : Fin 3) : (univ.filter (fun i : Fin 3 × Fin m => i.1 = g)).card = m := by
    have same : (univ.filter (fun i : Fin 3 × Fin m => i.1 = g)) = {g} ×ˢ univ := by
      ext ⟨i, j⟩; simp [eq_comm]
    rw [same, card_product]; simp
  dsimp only at h; simp only [sz, min_self] at h; exact ⟨by simpa [pow_two] using h.2,
    by simpa [pow_succ] using h.1⟩

-- A deterministic pivot need not be optimal. All four triples are unbalanced,
-- and each pivot costs three changes; two changes suffice under an optimal cut.
private def negativeTriangle : TopEdgeLabeling (Fin 4) Bool :=
  EdgeLabeling.mk (fun i j _ => decide (i.val < 3 ∧ j.val < 3)) (fun _ _ _ => by simp [and_comm])
example : negativeTriangle.unbalancedTriples.card = 4 ∧ negativeTriangle.frustrationIndex = 2 ∧
    ∀ p, (negativeTriangle.disagreementEdges (negativeTriangle.pivotSide p)).card = 3 := by
  decide +kernel

-- A single wrong edge on five vertices is in exactly three unbalanced triples.
-- The opposite inequality is tight, and two uniform tests accept with probability 49/100.
private def oneEdge : TopEdgeLabeling (Fin 5) Bool :=
  EdgeLabeling.mk (fun i j _ => decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)))
    (fun _ _ _ => by simp [or_comm, and_comm])
example : oneEdge.frustrationIndex = 1 ∧ oneEdge.unbalancedTriples.card = 3 ∧
    let good := (univ.powersetCard 3 : Finset (Finset (Fin 5))) \ oneEdge.unbalancedTriples
    (Fintype.card (Fin 2 → good) : ℚ) / 100 = 49/100 := by
  have f : oneEdge.frustrationIndex = 1 := by decide +kernel
  have t : oneEdge.unbalancedTriples.card = 3 := by decide +kernel
  refine ⟨f, t, ?_⟩
  have eq := (oneEdge.uniform_triangle_test (by decide) 2).2.2
  rw [t] at eq; norm_num [Nat.choose] at eq ⊢; exact eq

example : (threeClassSigning (fun _ : Fin 0 => (0 : Fin 3))).frustrationIndex = 0 ∧
    (threeClassSigning (fun _ : Fin 1 => (0 : Fin 3))).unbalancedTriples.card = 0 := by
  decide +kernel

-- One negative edge attains the reverse bound at every order k+3, not just at order five.
example (k : ℕ) :
    let c : Unit ⊕ (Unit ⊕ Fin (k + 1)) → Fin 3 := Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 1) (fun _ => 2))
    (threeClassSigning c).frustrationIndex = 1 ∧
      (threeClassSigning c).unbalancedTriples.card = k + 1 := by
  intro c
  have sizes (g : Fin 3) : (univ.filter (fun i => c i = g)).card =
      (if g = 2 then k + 1 else 1) := by
    fin_cases g <;> simp [card_filter, Fintype.sum_sum_type, c]
  have h := threeClass_frustration_exact c
  dsimp only at h
  simp [sizes] at h
  exact ⟨h.2, h.1⟩
