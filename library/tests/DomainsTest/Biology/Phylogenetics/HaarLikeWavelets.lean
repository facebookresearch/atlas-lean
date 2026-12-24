/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.HaarLikeWavelets

open Finset Matrix
open Domains.Biology.Phylogenetics.LastOneOutGenes
open Domains.Biology.Phylogenetics.HaarLikeWavelets

namespace HaarLikeWaveletsTest

/-! ### A star tree: a stem above three leaf edges -/

private def star : PlantedTree Unit := .node () 3 fun _ => .leaf ()

-- The leaves, the stem and the top internal vertex of the star tree.
private def leaf₀ : star.Leaf := ⟨0, ()⟩
private def leaf₁ : star.Leaf := ⟨1, ()⟩
private def leaf₂ : star.Leaf := ⟨2, ()⟩
private def stem : star.Edge := none
private def edgeTo (i : Fin 3) : star.Edge := some ⟨i, ()⟩
private def leafAt (i : Fin 3) : star.Leaf := ⟨i, ()⟩
private def top : InternalVertex star := none

private theorem star_isRegular : IsRegular 3 star := ⟨rfl, fun _ => trivial⟩

-- Three leaves, two internal vertices (the root and the top of the stem), three wavelets.
example : Fintype.card star.Leaf = 3 := rfl
example : Fintype.card (Option (InternalVertex star)) = 2 := rfl
example : Fintype.card (HaarIndex star) = 3 := by decide

-- The stem is the only edge above two distinct leaves, and a leaf edge lies above its leaf only.
private theorem filter_leaf₀_leaf₁ :
    ({e | leaf₀ ∈ leavesBelow star e ∧ leaf₁ ∈ leavesBelow star e} : Finset star.Edge) =
      {stem} := by decide

private theorem filter_leaf₀_leaf₀ :
    ({e | leaf₀ ∈ leavesBelow star e ∧ leaf₀ ∈ leavesBelow star e} : Finset star.Edge) =
      {stem, edgeTo 0} := by decide

-- With a stem of length `s` and leaf edges of lengths `a i`, two distinct leaves share only the
-- stem, and a leaf's variance adds its own edge.
example (s : ℝ) (a : Fin 3 → ℝ) :
    phylogeneticCovariance star (fun e => match e with | none => s | some ⟨i, _⟩ => a i)
      leaf₀ leaf₁ = s := by
  rw [phylogeneticCovariance, filter_leaf₀_leaf₁, sum_singleton]
  rfl

example (s : ℝ) (a : Fin 3 → ℝ) :
    phylogeneticCovariance star (fun e => match e with | none => s | some ⟨i, _⟩ => a i)
      leaf₀ leaf₀ = s + a 0 := by
  rw [phylogeneticCovariance, filter_leaf₀_leaf₀, sum_pair (by decide)]
  rfl

-- The path from a leaf to the top of the stem is its leaf edge, below which lies one leaf, so
-- with leaf edges of a common length `h` every trace length from a leaf to the top is `h`.
private theorem filter_path (i : Fin 3) :
    ({e | ¬(IsAbove star e (some (leafEdge star (leafAt i))) ↔
      IsAbove star e (some (vertexEdge star top)))} : Finset star.Edge) = {edgeTo i} := by
  fin_cases i <;> decide

private theorem card_leavesBelow_edgeTo (i : Fin 3) : (leavesBelow star (edgeTo i)).card = 1 := by
  fin_cases i <;> decide

private theorem pathTraceLength_star (s h : ℝ) (x : star.Leaf) :
    pathTraceLength star (fun e => match e with | none => s | some _ => h)
      (some (leafEdge star x)) (some (vertexEdge star top)) = h := by
  obtain ⟨i, ⟨⟩⟩ := x
  change pathTraceLength star _ (some (leafEdge star (leafAt i))) _ = h
  rw [pathTraceLength, filter_path, sum_singleton, edgeTraceLength, card_leavesBelow_edgeTo]
  simp [edgeTo]

-- Hence, when every leaf edge has the length `h`, the multiplier is `h` at every leaf, and the
-- covariance matrix maps each wavelet at the top of the stem to `h` times itself.
example (s h : ℝ) (n : Finset.Ico 1 (arity star top)) :
    phylogeneticCovariance star (fun e => match e with | none => s | some _ => h) *ᵥ
      haarWavelet star (some ⟨top, n⟩) = h • haarWavelet star (some ⟨top, n⟩) := by
  rw [phylogeneticCovariance_mulVec_haarWavelet]
  ext x
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  exact congrArg (· * _) (pathTraceLength_star s h x)

-- The first wavelet at the top of the stem takes the values `1/√2`, `-1/√2` and `0`.
example : haarWavelet star (some ⟨top, ⟨1, by decide⟩⟩) leaf₀ = √(1 / 2) ∧
    haarWavelet star (some ⟨top, ⟨1, by decide⟩⟩) leaf₁ = -√(1 / 2) ∧
    haarWavelet star (some ⟨top, ⟨1, by decide⟩⟩) leaf₂ = 0 := by
  have hA : (range 1).biUnion (childLeaves star top) = {leaf₀} := by decide
  have hB : childLeaves star top 1 = {leaf₁} := by decide
  have hU : ({leaf₀} ∪ {leaf₁} : Finset star.Leaf).card = 2 := by decide
  have h₀₁ : leaf₀ ∉ ({leaf₁} : Finset star.Leaf) := by decide
  have h₁₀ : leaf₁ ∉ ({leaf₀} : Finset star.Leaf) := by decide
  have h₂₀ : leaf₂ ∉ ({leaf₀} : Finset star.Leaf) := by decide
  have h₂₁ : leaf₂ ∉ ({leaf₁} : Finset star.Leaf) := by decide
  simp only [haarWavelet_some_apply, hA, hB, hU, card_singleton, mem_singleton_self,
    h₀₁, h₁₀, h₂₀, h₂₁, ↓reduceIte]
  norm_num

-- The wavelets of the star tree form an orthonormal basis of the functions on its leaves.
example : ∃ b : OrthonormalBasis (HaarIndex star) ℝ (EuclideanSpace ℝ star.Leaf),
    ∀ a, b a = WithLp.toLp 2 (haarWavelet star a) :=
  exists_orthonormalBasis_haarWavelet (by decide) star_isRegular

/-! ### The binary tree of depth two -/

private def binary : PlantedTree Unit := .node () 2 fun _ => .node () 2 fun _ => .leaf ()

private theorem binary_isRegular : IsRegular 2 binary :=
  ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩

-- Four leaves and four internal vertices, as `|L| = 1 + (k - 1)(|I| - 1)` predicts for `k = 2`.
example : Fintype.card binary.Leaf = 4 := rfl
example : Fintype.card (Option (InternalVertex binary)) = 4 := rfl
example : Fintype.card binary.Leaf =
    1 + (2 - 1) * (Fintype.card (Option (InternalVertex binary)) - 1) :=
  card_leaf_of_isRegular (by decide) binary_isRegular

-- The internal vertices lie at depths `0`, `1`, `2` and `2`.
example : internalPathLength binary = 5 := by decide

-- So, whatever the edge lengths, at most `7/8` of the entries of `Φᵀ C Φ` are nonzero.
example (ℓ : binary.Edge → ℝ) : 1 - vanishingFraction binary ℓ ≤ 7 / 8 := by
  have h := one_sub_vanishingFraction_le le_rfl binary_isRegular ℓ
  rw [show Fintype.card (Option (InternalVertex binary)) = 4 from rfl,
    show internalPathLength binary = 5 by decide] at h
  norm_num at h
  linarith

/-! ### Shapes are plane trees -/

-- The two binary shapes with three internal vertices (the root counted): the third internal
-- vertex lies below the first or below the second child of the top vertex.
private def shapeLeft : PlantedTree Unit := .node () 2 ![.node () 2 fun _ => .leaf (), .leaf ()]
private def shapeRight : PlantedTree Unit := .node () 2 ![.leaf (), .node () 2 fun _ => .leaf ()]

-- Both are binary shapes with three internal vertices, and they differ only in the order of the
-- children of the top vertex: the uniform model of the random-tree statements counts them twice.
example : shapeLeft ∈ regularShapeFinset 2 3 ∧ shapeRight ∈ regularShapeFinset 2 3 ∧
    shapeLeft ≠ shapeRight := by
  refine ⟨mem_regularShapeFinset.mpr ⟨⟨rfl, fun i => ?_⟩, rfl⟩,
    mem_regularShapeFinset.mpr ⟨⟨rfl, fun i => ?_⟩, rfl⟩, ?_⟩
  · fin_cases i
    exacts [⟨rfl, fun _ => trivial⟩, trivial]
  · fin_cases i
    exacts [trivial, ⟨rfl, fun _ => trivial⟩]
  · simp [shapeLeft, shapeRight, funext_iff, Fin.forall_fin_two]

end HaarLikeWaveletsTest
