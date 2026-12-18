/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SparseDiagonalScalingCycles
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Matrix.ScalingCycleTests

open SimpleGraph
open scoped NNReal

private abbrev I := Fin 3
private abbrev V := I ⊕ I
private def active (i j : I) : Bool := decide (i = j ∨ (i.val + 1) % 3 = j.val)
private def A : Matrix I I ℝ≥0 := of fun i j => if active i j then 1 else 0
private def B : Matrix I I ℝ≥0 := of fun i j => if i = 0 ∧ j = 0 then 2 else A i j

-- There is no rectangle on four distinct vertices with all four entries occupied.
example : ∀ i k j l : I, i ≠ k → j ≠ l → A i j ≠ 0 → A i l ≠ 0 → A k j ≠ 0 → A k l = 0 := by
  have check : ∀ i k j l : I, i ≠ k → j ≠ l → active i j → active i l → active k j →
      active k l = false := by decide
  simpa [A] using check

-- Remove the edge (row 0,column 0), leaving the path r0,c1,r1,c2,r2,c0.
private def idx : V ≃ Fin 6 where
  toFun := Sum.elim ![0, 2, 4] ![5, 1, 3]
  invFun := ![.inl 0, .inr 1, .inl 1, .inr 2, .inl 2, .inr 0]
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro k; fin_cases k <;> rfl

private def F := (pathGraph 6).comap idx
private def linked : V → V → Bool
  | .inl i, .inr j | .inr j, .inl i => active i j
  | _, _ => false

private theorem sub : F ≤ scalingSupport A := by
  have h : ∀ u v : V, (idx u).val + 1 = (idx v).val ∨ (idx v).val + 1 = (idx u).val →
      linked u v := by decide
  intro u v a; have hx := h u v (pathGraph_adj.mp a)
  cases u <;> cases v <;> simp_all [linked, scalingSupport, A]

private theorem acyc : F.IsAcyclic := (isAcyclic_pathGraph 6).of_comap idx.toEmbedding
private theorem reach : F.Reachable = (scalingSupport A).Reachable := by
  let h : pathGraph 6 →g F := ⟨idx.symm, by intro u v uv; change (pathGraph 6).Adj _ _; simpa⟩
  have conn := (preconnected_pathGraph 6).map h idx.symm.surjective
  funext u v; exact propext ⟨fun p => p.mono sub, fun _ => conn u v⟩

private theorem fe {u v : V} (h : (idx u).val + 1 = (idx v).val ∨ (idx v).val + 1 = (idx u).val) :
    F.Adj u v := pathGraph_adj.mpr h
private def walk : F.Walk (.inl 0) (.inr 0) :=
  .cons (v := .inr 1) (fe (by decide)) (.cons (v := .inl 1) (fe (by decide))
    (.cons (v := .inr 2) (fe (by decide)) (.cons (v := .inl 2) (fe (by decide))
      (.cons (v := .inr 0) (fe (by decide)) .nil))))
private def path : F.Path (.inl 0) (.inr 0) := ⟨walk, by rw [Walk.isPath_def]; decide⟩

private theorem same (i j : I) : A i j = 0 ↔ B i j = 0 := by
  by_cases h : i = 0 ∧ j = 0
  · rcases h with ⟨rfl, rfl⟩; norm_num [A, B, active]
  · simp [B, h]

private theorem cycle_value :
    (scalingWalkProduct A B walk * scalingRatio A B (.inr 0) (.inl 0)).val = 1 / 2 := by
  have fw (i j : I) (h : active i j = true) := (scalingRatio_values A B (i := i) (j := j)
    (by simp [A, h]) ((same i j).not.mp (by simp [A, h]))).1
  have bw (i j : I) (h : active i j = true) := (scalingRatio_values A B (i := i) (j := j)
    (by simp [A, h]) ((same i j).not.mp (by simp [A, h]))).2
  simp only [walk, scalingWalkProduct, Units.val_mul, Units.val_one]
  rw [fw 0 1 (by decide), bw 1 1 (by decide), fw 1 2 (by decide), bw 2 2 (by decide),
    fw 2 0 (by decide), bw 0 0 (by decide)]
  norm_num [A, B, active]

example : ¬ Nonempty (PositiveScaling A B) := by
  intro h
  have eq := (positiveScaling_iff_fundamental_cycles A B same F sub acyc reach).mp h 0 0
    (by norm_num [A, active]) (fun a => (by decide : ¬(_ ∨ _)) (pathGraph_adj.mp a)) path
  have he := congrArg Units.val eq
  change (scalingWalkProduct A B walk * scalingRatio A B (.inr 0) (.inl 0)).val = 1 at he
  rw [cycle_value] at he; norm_num at he

-- Every occupied-forest instance works, with absolutely arbitrary positive occupied values.
example {ι κ : Type*} (X Y : Matrix ι κ ℝ≥0) (hs : ∀ i j, X i j = 0 ↔ Y i j = 0)
    (hf : (scalingSupport X).IsAcyclic) : Nonempty (PositiveScaling X Y) := by
  apply (positiveScaling_iff_fundamental_cycles X Y hs _ le_rfl hf rfl).mpr
  intro i j h hn; exact (hn h).elim

-- Row 1 is isolated. Its factor can be assigned any positive value independently of row 0.
private def leaf : Matrix (Fin 2) (Fin 1) ℝ≥0 := of fun i _ => if i = 0 then 1 else 0
private def leafSolution (u : (ℝ≥0)ˣ) : PositiveScaling leaf leaf where
  row := ![1, u]
  col := fun _ => 1
  entry := by intro i j; fin_cases i <;> simp [leaf]

example (u : (ℝ≥0)ˣ) : (leafSolution u).row 1 = u ∧ (leafSolution u).row 0 = 1 ∧
    ∃! g, PositiveScaling.gauge g (leafSolution 1) = leafSolution u :=
  ⟨rfl, rfl, PositiveScaling.existsUnique_gauge ..⟩

end Matrix.ScalingCycleTests
