/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TreeDirichletAverage
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the matrix-valued Dirichlet problem on a tree

The path `0 — 1 — 2` is a tree; with leaves `{0, 2}` its one internal node is `1`. The leaf
matrices are the symmetric `1 × 1` matrices `0` at `0` and `2` at `2`.
-/

open SimpleGraph

private abbrev L₀ : Finset (Fin 3) := {0, 2}

private noncomputable abbrev A₀ : L₀ → Matrix (Fin 1) (Fin 1) ℝ := fun l ↦ (l.1.val : ℝ) • 1

/-- The configuration of the theorem: the leaf matrices at the leaves and `X` elsewhere. -/
private noncomputable abbrev S₀ (X : {u // u ∉ L₀} → Matrix (Fin 1) (Fin 1) ℝ) :
    Fin 3 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun v ↦ if h : v ∈ L₀ then A₀ ⟨v, h⟩ else X ⟨v, h⟩

/-- The sum of squared Frobenius distances over the two edges of the path. -/
private noncomputable abbrev Φ₀ (X : {u // u ∉ L₀} → Matrix (Fin 1) (Fin 1) ℝ) : ℝ :=
  ∑ e ∈ (pathGraph 3).edgeFinset, Sym2.lift ⟨fun a b ↦ ∑ i, ∑ j, (S₀ X a i j - S₀ X b i j) ^ 2,
    fun a b ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring⟩ e

private theorem hL₀ : L₀.Nonempty := ⟨0, by decide⟩

private theorem hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2

/-- The leaf matrices `0` and `2` are symmetric, as the page asks. -/
private theorem hA₀ : ∀ l, (A₀ l).IsSymm := fun _ ↦ Matrix.isSymm_one.smul _

private theorem internal_eq_one (u : {u // u ∉ L₀}) : u.1 = 1 := by
  have : ∀ v : Fin 3, v ∉ L₀ → v = 1 := by decide
  exact this u.1 u.2

/-- Non-vacuity: the path with leaves `{0, 2}` has a unique minimizer. -/
example : ∃! X, ∀ Y, Φ₀ X ≤ Φ₀ Y :=
  (hT.existsUnique_minimizer_eq_neighbor_average hL₀ A₀ hA₀).1

/-- The matrix `1` at the internal node `1` is the average `(0 + 2) / 2` of its neighbours'
matrices, so it is the minimizer. -/
example : ∀ Y, Φ₀ (fun _ ↦ 1) ≤ Φ₀ Y := by
  refine ((hT.existsUnique_minimizer_eq_neighbor_average hL₀ A₀ hA₀).2.1 fun _ ↦ 1).2 fun u ↦ ?_
  have hu := internal_eq_one u
  have hN : (pathGraph 3).neighborFinset 1 = {0, 2} := by decide
  have hd : (pathGraph 3).degree 1 = 2 := by decide
  rw [hu, hN, hd]
  ext i j
  fin_cases i; fin_cases j
  norm_num [Finset.sum_pair]

/-- The leaf matrices are symmetric, so the minimizer's are. -/
example (X : {u // u ∉ L₀} → Matrix (Fin 1) (Fin 1) ℝ) (hX : ∀ Y, Φ₀ X ≤ Φ₀ Y)
    (u : {u // u ∉ L₀}) : (X u).IsSymm :=
  (hT.existsUnique_minimizer_eq_neighbor_average hL₀ A₀ hA₀).2.2.1 X hX u

/-- The minimizer's matrix `1` is a convex combination of the leaf matrices `0` and `2`. -/
example (X : {u // u ∉ L₀} → Matrix (Fin 1) (Fin 1) ℝ) (hX : ∀ Y, Φ₀ X ≤ Φ₀ Y)
    (u : {u // u ∉ L₀}) : X u ∈ convexHull ℝ (Set.range A₀) :=
  (hT.existsUnique_minimizer_eq_neighbor_average hL₀ A₀ hA₀).2.2.2.1 X hX u

/-- The leaf matrices `0` and `2` are positive semidefinite, so the minimizer's are. -/
example (X : {u // u ∉ L₀} → Matrix (Fin 1) (Fin 1) ℝ) (hX : ∀ Y, Φ₀ X ≤ Φ₀ Y)
    (u : {u // u ∉ L₀}) : (X u).PosSemidef :=
  (hT.existsUnique_minimizer_eq_neighbor_average hL₀ A₀ hA₀).2.2.2.2.1
    (fun l ↦ Matrix.PosSemidef.one.smul (by positivity)) X hX u

/-- With the other matrices held fixed, the minimizer over the internal node alone is again the
average of its neighbours, whatever matrix `X` puts there. -/
example (X : {u // u ∉ L₀} → Matrix (Fin 1) (Fin 1) ℝ) (u : {u // u ∉ L₀}) :
    ∀ Z, Φ₀ (Function.update X u 1) ≤ Φ₀ (Function.update X u Z) := by
  refine ((hT.existsUnique_minimizer_eq_neighbor_average hL₀ A₀ hA₀).2.2.2.2.2 X u
    1).2 ?_
  have hu := internal_eq_one u
  have hN : (pathGraph 3).neighborFinset 1 = {0, 2} := by decide
  have hd : (pathGraph 3).degree 1 = 2 := by decide
  rw [hu, hN, hd]
  ext i j
  fin_cases i; fin_cases j
  norm_num [Finset.sum_pair]

/-- A nonempty set of leaves is needed: with no leaves, every constant configuration has energy
`0`, so the minimizer is not unique. -/
example : ¬ ∃! X : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ, ∀ Y : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ,
    ∑ e ∈ (pathGraph 3).edgeFinset, Sym2.lift ⟨fun a b ↦ ∑ i, ∑ j, (X a i j - X b i j) ^ 2,
      fun a b ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring⟩ e ≤
    ∑ e ∈ (pathGraph 3).edgeFinset, Sym2.lift ⟨fun a b ↦ ∑ i, ∑ j, (Y a i j - Y b i j) ^ 2,
      fun a b ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring⟩ e := by
  rintro ⟨X, -, hX⟩
  have hmin : ∀ c : Matrix (Fin 1) (Fin 1) ℝ, ∀ Y : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ,
      ∑ e ∈ (pathGraph 3).edgeFinset, Sym2.lift ⟨fun a b ↦ ∑ i, ∑ j,
        ((fun _ ↦ c : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ) a i j -
          (fun _ ↦ c : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ) b i j) ^ 2,
        fun a b ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring⟩ e ≤
      ∑ e ∈ (pathGraph 3).edgeFinset, Sym2.lift ⟨fun a b ↦ ∑ i, ∑ j, (Y a i j - Y b i j) ^ 2,
        fun a b ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring⟩ e := by
    intro c Y
    calc _ = (0 : ℝ) := Finset.sum_eq_zero fun e _ ↦ by
          induction e using Sym2.ind
          simp
      _ ≤ _ := Finset.sum_nonneg fun e _ ↦ by
          induction e using Sym2.ind with
          | _ a b =>
            rw [Sym2.lift_mk]
            change (0 : ℝ) ≤ ∑ i, ∑ j, (Y a i j - Y b i j) ^ 2
            exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h0 := hX _ (hmin 0)
  have h1 := hX _ (hmin 1)
  have := congr_fun (h0.trans h1.symm) 0
  simpa using congr_fun₂ this 0 0
