/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.CombinatoryMaps
import MathlibExt.LinearAlgebra.Matrix.TracePowClosedWalks
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

/-!
# Tests for combinatory sequence-to-shape maps

Small cases of the combinatory maps of Jin, Qin and Reidys, checked by evaluation: adjacency in
the generalized `n`-cube, shapes of given sequences, a relation that is no pairing relation and
a non-bipartite shape for it, the source's example on six positions of a bipartite subgraph that
is not a shape, realizations of all sixteen subgraphs of the four-cycle, and preimage counts on
cycles against `2 (μ₊ⁿ + μ₋ⁿ)`, which is `6`, `14` and `36` for `n = 2, 4, 6`.
-/

open SimpleGraph Finset Domains.Biology.ComputationalBiology.CombinatoryMaps Letter

/-! ## The generalized `n`-cube -/

example : (sequenceSpace 3).Adj ![A, A, A] ![A, B, A] := by decide

example : ¬(sequenceSpace 3).Adj ![A, A, A] ![B, B, A] := by decide

example : ¬(sequenceSpace 3).Adj ![A, B, C] ![A, B, C] := by decide

/-! ## Pairing relations -/

-- `R†` relates exactly the pairs `{A, B}`, `{B, D}` and `{D, C}`.
example : pairingDagger.Adj A B ∧ pairingDagger.Adj B D ∧ pairingDagger.Adj D C ∧
    pairingDagger.Adj B A ∧ ¬pairingDagger.Adj A C ∧ ¬pairingDagger.Adj A D ∧
    ¬pairingDagger.Adj B C ∧ ¬pairingDagger.Adj A A := by
  decide

example : IsPairingRelation pairingDagger := isPairingRelation_pairingDagger

example : pairingDagger.IsBipartite :=
  (isPairingRelation_iff_isBipartite _).1 isPairingRelation_pairingDagger

-- The triangle on `A`, `B` and `C` is symmetric and irreflexive but no pairing relation.
private def triangle : SimpleGraph Letter where
  Adj x y := x ≠ y ∧ x ≠ D ∧ y ≠ D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel triangle.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ x ≠ D ∧ y ≠ D))

example : ¬IsPairingRelation triangle :=
  fun h => h (x := A) (y := B) (z := C) (by decide) (by decide) (by decide) (by decide)

example : ¬triangle.IsBipartite := fun h =>
  (isPairingRelation_iff_isBipartite triangle).2 h (x := A) (y := B) (z := C) (by decide)
    (by decide) (by decide) (by decide)

-- For the triangle relation, the shape of `(A, B, C)` on the triangle `cycleGraph 3` is the
-- whole triangle, which is not bipartite.
example : ¬(shape triangle (cycleGraph 3) ![A, B, C]).IsBipartite := by
  rintro ⟨c⟩
  have key : ∀ a b d : Fin 2, a ≠ b → b ≠ d → a ≠ d → False := by decide
  exact key (c 0) (c 1) (c 2) (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide))

/-! ## Shapes on the four-cycle -/

-- `(D, C, D, C)` has the whole cycle as its shape and `(A, A, A, A)` no edge.
example : shape pairingDagger (cycleGraph 4) ![D, C, D, C] = cycleGraph 4 := by
  ext i k
  revert i k
  decide

example : shape pairingDagger (cycleGraph 4) ![A, A, A, A] = ⊥ := by
  ext i k
  revert i k
  decide

-- `(A, B, D, C)` has the path `0 - 1 - 2 - 3`, the cycle without its edge `{3, 0}`.
example : (shape pairingDagger (cycleGraph 4) ![A, B, D, C]).Adj 0 1 ∧
    (shape pairingDagger (cycleGraph 4) ![A, B, D, C]).Adj 1 2 ∧
    (shape pairingDagger (cycleGraph 4) ![A, B, D, C]).Adj 2 3 ∧
    ¬(shape pairingDagger (cycleGraph 4) ![A, B, D, C]).Adj 3 0 := by
  decide

-- Each of the sixteen sets of edges `{p, p + 1}` of the four-cycle is the edge set of a shape.
example : ∀ b : Fin 4 → Bool, ∃ v : Fin 4 → Letter,
    ∀ p : Fin 4, pairingDagger.Adj (v p) (v (p + 1)) ↔ b p = true := by
  decide +kernel

/-! ## The source's example on six positions

The source's positions `1, …, 6` are `0, …, 5` here. The base graph `H6` is the cycle
`0 - 3 - 4 - 5 - 2 - 1 - 0` with the chord `{2, 3}`; `H0` is `H6` without `{0, 3}` and `{2, 5}`,
the path `0 - 1 - 2 - 3 - 4 - 5`. -/

private def H6 : SimpleGraph (Fin 6) := fromRel fun i j =>
  (i, j) ∈ ({(0, 3), (0, 1), (3, 4), (1, 2), (2, 3), (2, 5), (5, 4)} : Finset (Fin 6 × Fin 6))

private def H0 : SimpleGraph (Fin 6) := fromRel fun i j =>
  (i, j) ∈ ({(0, 1), (1, 2), (2, 3), (3, 4), (5, 4)} : Finset (Fin 6 × Fin 6))

private instance : DecidableRel H6.Adj := by
  unfold H6
  infer_instance

private instance : DecidableRel H0.Adj := by
  unfold H0
  infer_instance

example : H0 ≤ H6 := by
  intro i k
  revert i k
  decide

-- `H6` is the shape of `(D, C, D, C, D, C)`.
example : shape pairingDagger H6 ![D, C, D, C, D, C] = H6 := by
  ext i k
  revert i k
  decide

-- The edges of `H6` inside `M = {0, 1, 2, 3}`, a four-cycle, form the shape of
-- `(D, C, D, C, A, A)`.
example : ∀ i k, (shape pairingDagger H6 ![D, C, D, C, A, A]).Adj i k ↔
    H6.Adj i k ∧ i ∈ ({0, 1, 2, 3} : Finset (Fin 6)) ∧ k ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by
  decide

-- The path `H0` is a bipartite subgraph of `H6` that is no shape: a sequence with shape `H0`
-- would relate the letters along the path `0 - 1 - 2 - 3 - 4 - 5` but neither at `{0, 3}` nor at
-- `{2, 5}`, and no six letters do so.
example : ¬∃ v : Fin 6 → Letter, ∀ i k, (shape pairingDagger H6 v).Adj i k ↔ H0.Adj i k := by
  rintro ⟨v, hv⟩
  have key : ∀ a b c d e f : Letter, pairingDagger.Adj a b → pairingDagger.Adj b c →
      pairingDagger.Adj c d → pairingDagger.Adj d e → pairingDagger.Adj f e →
      ¬pairingDagger.Adj a d → ¬pairingDagger.Adj c f → False := by
    decide
  have h : ∀ i k, H6.Adj i k → (pairingDagger.Adj (v i) (v k) ↔ H0.Adj i k) :=
    fun i k hik => by rw [← hv i k, shape_adj]; exact ⟨fun hr => ⟨hik, hr⟩, fun hr => hr.2⟩
  exact key (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
    ((h 0 1 (by decide)).2 (by decide)) ((h 1 2 (by decide)).2 (by decide))
    ((h 2 3 (by decide)).2 (by decide)) ((h 3 4 (by decide)).2 (by decide))
    ((h 5 4 (by decide)).2 (by decide))
    (fun hr => absurd ((h 0 3 (by decide)).1 hr) (by decide))
    (fun hr => absurd ((h 2 5 (by decide)).1 hr) (by decide))

/-! ## The cycle base graph -/

-- For `n = 5`, the cycle through the positions `0, 1, 2, 3` leaves the position `4` isolated.
example : ∀ k, ¬(cycleBaseGraph (n := 5) Fin.castSuccEmb).Adj 4 k := by decide

example : (cycleBaseGraph (n := 5) Fin.castSuccEmb).Adj 3 0 := by decide

example : ∃ v : Fin 5 → Letter, shape pairingDagger (cycleBaseGraph Fin.castSuccEmb) v = ⊥ :=
  exists_shape_eq_of_le_cycleBaseGraph (n := 5) Fin.castSuccEmb bot_le

/-! ## Preimage counts

The sequences whose shape on the cycle of length `n` is the whole cycle number
`2 (μ₊ⁿ + μ₋ⁿ)`: `6`, `14` and `36` for `n = 2, 4, 6`, twice the Lucas numbers `3`, `7`, `18`. -/

example : #{v : Fin 2 → Letter |
    ∀ i k, (shape pairingDagger (cycleGraph 2) v).Adj i k ↔ (cycleGraph 2).Adj i k} = 6 := by
  decide

example : #{v : Fin 4 → Letter |
    ∀ i k, (shape pairingDagger (cycleGraph 4) v).Adj i k ↔ (cycleGraph 4).Adj i k} = 14 := by
  decide

-- For `n = 6` the count goes through the trace of the sixth power of the zero-one matrix of `R†`.
example : #{v : Fin 6 → Letter | ∀ p : Fin 6, pairingDagger.Adj (v p) (v (p + 1))} = 36 := by
  rw [Matrix.card_cyclic_rel_eq_trace_pow]
  decide

open Real in
example : 2 * (goldenRatio ^ 4 + goldenConj ^ 4) = 14 := by
  linear_combination 2 * (goldenRatio ^ 2 + goldenRatio + 2) * goldenRatio_sq +
    2 * (goldenConj ^ 2 + goldenConj + 2) * goldenConj_sq + 6 * goldenRatio_add_goldenConj

-- Of the sixteen shapes of the four-cycle, twelve have at least `14` sequences in their
-- preimage, at least `(√2)^3` of them; each of the four paths that miss one edge has two.
example : #{b : Fin 4 → Bool | 14 ≤ #{v : Fin 4 → Letter |
    ∀ p : Fin 4, pairingDagger.Adj (v p) (v (p + 1)) ↔ b p = true}} = 12 := by
  decide +kernel

example : ∀ q : Fin 4, #{v : Fin 4 → Letter |
    ∀ p : Fin 4, pairingDagger.Adj (v p) (v (p + 1)) ↔ p ≠ q} = 2 := by
  decide +kernel

open Real in
example (σ : Fin (2 * (5 / 2)) ↪ Fin 5) :
    √2 ^ 4 ≤ {S | 2 * (goldenRatio ^ 5 + goldenConj ^ 5) ≤
      ((combinatoryMap pairingDagger (cycleBaseGraph σ)) ⁻¹' {S}).ncard}.ncard :=
  sqrt_two_pow_le_ncard_shapes_large_preimage (by norm_num) σ

-- Lemma 2 needs `n ≥ 1`: for `n = 0` there is a single sequence, fewer than
-- `2 (μ₊⁰ + μ₋⁰) = 4`, so no shape has that many.
open Real in
example (σ : Fin (2 * (0 / 2)) ↪ Fin 0) :
    {S | 2 * (goldenRatio ^ 0 + goldenConj ^ 0) ≤
      ((combinatoryMap pairingDagger (cycleBaseGraph σ)) ⁻¹' {S}).ncard} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun S hS => ?_
  have h1 : ((combinatoryMap pairingDagger (cycleBaseGraph σ)) ⁻¹' {S}).ncard ≤ 1 := by
    refine (Set.ncard_le_card _).trans ?_
    simp [Nat.card_eq_fintype_card]
  have h1' : (((combinatoryMap pairingDagger (cycleBaseGraph σ)) ⁻¹' {S}).ncard : ℝ) ≤ 1 := by
    exact_mod_cast h1
  have hS' : 2 * (goldenRatio ^ 0 + goldenConj ^ 0) ≤
      (((combinatoryMap pairingDagger (cycleBaseGraph σ)) ⁻¹' {S}).ncard : ℝ) := hS
  rw [pow_zero, pow_zero] at hS'
  linarith
