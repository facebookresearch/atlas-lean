/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ExpanderDecompositionExistence
import Mathlib.Tactic.NormNum

open Finset EndpointMapMultigraph EndpointMapMultigraph.FiniteMultigraph

namespace ExpanderDecompositionTest

-- Two labelled parallel edges from 0 to 1, and an isolated vertex 2.
private def parallel : FiniteMultigraph where
  Vertex := Fin 3
  Edge := Bool
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ _ := 0
  end₂ _ := 1

-- The budget is less than one, so no edge crosses. The result still partitions the entire
-- vertex set (including the isolate), rather than just the positive-volume vertices.
example : ∃ P : Finpartition (univ : Finset parallel.Vertex),
    (∀ X ∈ P.parts, 1 / 32 ≤ (parallel.induce X).conductance) ∧
    (∀ X ∈ P.parts, parallel.cutSize X = 0) ∧
    (∃ X ∈ P.parts, (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X) ∧
    ∃ X ∈ P.parts, (2 : Fin 3) ∈ X := by
  obtain ⟨P, good, budget⟩ := exists_expander_decomposition parallel (by decide)
    (φ := 1 / 32) (by norm_num) (by norm_num)
  have hm : Fintype.card parallel.Edge = 2 := by decide
  rw [hm, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)] at budget
  have natSum : (∑ X ∈ P.parts, parallel.cutSize X) = 0 := by
    by_contra! h
    have low : (1 : ℝ) ≤ ∑ X ∈ P.parts, (parallel.cutSize X : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    linarith only [budget, low]
  have zero (X : Finset parallel.Vertex) (hX : X ∈ P.parts) : parallel.cutSize X = 0 :=
    Nat.eq_zero_of_le_zero
      ((single_le_sum (f := parallel.cutSize) (fun _ _ ↦ Nat.zero_le _) hX).trans_eq natSum)
  obtain ⟨X, hX, h0⟩ := P.exists_mem (mem_univ (0 : Fin 3))
  have h1 : (1 : Fin 3) ∈ X := by
    by_contra h
    have cross : false ∈ cut parallel.end₁ parallel.end₂ X :=
      (mem_cut _ _ _ _).mpr fun eqn ↦ h (eqn ▸ h0)
    have pos : 0 < parallel.cutSize X := card_pos.mpr ⟨false, cross⟩
    rw [zero _ hX] at pos
    omega
  exact ⟨P, good, zero, ⟨X, hX, h0, h1⟩, P.exists_mem (mem_univ (2 : Fin 3))⟩

-- A sparse cut in the whole graph cannot be hidden by returning the original graph as one part.
private theorem exists_split (G : FiniteMultigraph) (hm : 2 ≤ Fintype.card G.Edge) {φ : ℝ}
    (hp : 0 < φ) (hq : φ < 1)
    (hs : (G.induce univ).conductance < φ) : ∃ P : Finpartition (univ : Finset G.Vertex),
    2 ≤ P.parts.card ∧ ∀ X ∈ P.parts, φ ≤ (G.induce X).conductance := by
  obtain ⟨P, good, _⟩ := exists_expander_decomposition G hm hp hq
  refine ⟨P, ?_, good⟩
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card G.Edge by omega)
  have pos := card_pos.mpr (P.parts_nonempty (show (univ : Finset G.Vertex) ≠ ⊥ from
    nonempty_iff_ne_empty.mp ⟨G.end₁ e, mem_univ _⟩))
  by_contra! h
  obtain ⟨X, hX⟩ := card_eq_one.mp (show P.parts.card = 1 by omega)
  have cover := P.sup_parts
  rw [hX, sup_singleton] at cover
  have hx := good X (by simp [hX])
  exact hs.not_ge (cover ▸ hx)

-- A graph with one loop at each of two vertices has a genuine zero-conductance cut:
-- both volumes are positive but neither edge crosses. The recursive split is necessary.
private def twoLoops : FiniteMultigraph where
  Vertex := Bool
  Edge := Bool
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ := id
  end₂ := id

private theorem volume_pos_at (H : FiniteMultigraph) (S : Finset H.Vertex) (e : H.Edge)
    (he : H.end₁ e ∈ S) : 0 < H.volume S := by
  let f (v : H.Vertex) (i : H.Edge) : ℝ := H.loopOnceWeight i *
    ((if H.end₁ i = v then 1 else 0) + (if H.end₂ i = v then 1 else 0))
  have hw (i : H.Edge) : 0 < H.loopOnceWeight i := by unfold loopOnceWeight; split <;> norm_num
  have hn (v : H.Vertex) (i : H.Edge) : 0 ≤ f v i := by dsimp [f]; positivity [hw i]
  have pos : 0 < f (H.end₁ e) e := by dsimp [f]; simp only [ite_true]; positivity [hw e]
  change 0 < ∑ v ∈ S, ∑ i, f v i
  exact (pos.trans_le (single_le_sum (f := f (H.end₁ e)) (fun i _ ↦ hn (H.end₁ e) i)
    (mem_univ e))).trans_le (single_le_sum (f := fun v ↦ ∑ i, f v i)
      (fun v _ ↦ sum_nonneg fun i _ ↦ hn v i) he)

example : ∃ P : Finpartition (univ : Finset twoLoops.Vertex), 2 ≤ P.parts.card ∧
    ∀ X ∈ P.parts, 1 / 2 ≤ (twoLoops.induce X).conductance := by
  classical
  apply exists_split twoLoops (by decide) (by norm_num) (by norm_num)
  let H := twoLoops.induce univ
  let a : H.Vertex := ⟨false, mem_univ _⟩
  let S : Finset H.Vertex := {a}
  have he (b : Bool) : twoLoops.end₁ b ∈ univ ∧ twoLoops.end₂ b ∈ univ := ⟨mem_univ _, mem_univ _⟩
  have had : H.IsAdmissibleCut S := ⟨volume_pos_at H S ⟨false, he false⟩ (mem_singleton_self a),
    volume_pos_at H (univ \ S) ⟨true, he true⟩ (mem_sdiff.mpr ⟨mem_univ _, fun h ↦
      (by decide : true ≠ false) (congrArg Subtype.val (mem_singleton.mp h))⟩)⟩
  have hz : H.cutSize S = 0 := by
    suffices cut H.end₁ H.end₂ S = ∅ by simp [cutSize, this]
    ext e; simp only [mem_cut, notMem_empty, iff_false, not_not]; rfl
  let U := univ.filter H.IsAdmissibleCut
  let values := U.attach.image fun s ↦ H.cutConductance s.val (mem_filter.mp s.prop).2
  have hv : H.cutConductance S had ∈ values := mem_image.mpr
    ⟨⟨S, mem_filter.mpr ⟨mem_univ _, had⟩⟩, mem_attach _ _, rfl⟩
  have hne : values.Nonempty := ⟨_, hv⟩
  change (if h : values.Nonempty then values.min' h else 1) < 1 / 2
  rw [dite_eq_left hne]
  have hcut : H.cutConductance S had = 0 := by simp [cutConductance, hz]
  exact (values.min'_le _ hv).trans_lt (by rw [hcut]; norm_num)

end ExpanderDecompositionTest
