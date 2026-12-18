/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.SpectralExpansionCutRank
import MathlibExt.Combinatorics.RotationMapExpansion
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

open SimpleGraph Finset MathlibExt.Combinatorics.SpectralExpander

private abbrev clique := (⊤ : SimpleGraph (Fin 8))

private theorem spectral : IsSpectralExpander clique 7 (1 / 7) := by
  convert isSpectralExpander_top (V := Fin 8) (by decide) using 1 <;> norm_num

-- Tanner's estimate is sharp on a single vertex of the eight-vertex clique.
example (v : Fin 8) :
    7 ≤ (({v} : Finset (Fin 8)).biUnion (fun x ↦ clique.neighborFinset x)).card := by
  have h := (spectral_expansion_cut_rank clique ℚ spectral (by decide) {v}).1
  norm_num only [Finset.card_singleton, Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat] at h
  exact_mod_cast h

-- The general inequality also applies to unbalanced cuts, not just to the five-versus-three case.
example (S : Finset (Fin 8)) (hs : S.card = 2) :
    0 < ((clique.adjMatrix ℚ).submatrix (fun x : S ↦ x.val)
      (fun y : (Sᶜ : Finset (Fin 8)) ↦ y.val)).rank := by
  have h := (spectral_expansion_cut_rank clique ℚ spectral (by decide) S).2.1
  by_contra! hz
  have hzero := Nat.eq_zero_of_le_zero hz
  rw [hzero, hs, Fintype.card_fin] at h
  norm_num at h

-- A five-versus-three cut forces positive rank, including over the field of two elements.
example (S : Finset (Fin 8)) (hs : S.card = 5) :
    0 < ((clique.adjMatrix (ZMod 2)).submatrix (fun x : S ↦ x.val)
      (fun y : (Sᶜ : Finset (Fin 8)) ↦ y.val)).rank := by
  have h := (spectral_expansion_cut_rank clique (ZMod 2) spectral (by decide) S).2.2 rfl
    (by norm_num) (by norm_num [hs]) (by norm_num [hs])
  rw [Fintype.card_fin] at h
  exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < (8 : ℕ) / 41) h)

/-! ### Why the degree must be positive

On two vertices with no edges, the normalized walk is zero and has spectral expansion zero.
For a singleton, Tanner's inequality would demand two neighbours although there are none;
the general cut-rank inequality would demand $1\le 0$.
-/

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

private def noDarts : RotationMap (Fin 2) Empty := ⟨id, fun _ ↦ rfl⟩
private abbrev edgeless := (⊥ : SimpleGraph (Fin 2))
private abbrev side : Finset (Fin 2) := {0}

example : noDarts.adjMatrix = edgeless.adjMatrix ℝ := by
  ext i j
  simp [RotationMap.adjMatrix, SimpleGraph.adjMatrix_apply]

private theorem noDarts_lambda : noDarts.walkLambda = 0 := by
  have h : noDarts.IsWalkBound 0 := by simp [IsWalkBound, normalizedWalk]
  exact le_antisymm (noDarts.walkLambda_le_of_bound h) (le_csInf ⟨0, h⟩ fun _ hc ↦ hc.1)

/-- The edgeless graph satisfies the spectral hypothesis for $d=\mu=0$, but both proposed
inequalities fail for a singleton. -/
example :
    let n := (Fintype.card (Fin 2) : ℝ)
    let s := (side.card : ℝ)
    let μ := noDarts.walkLambda
    let r : ℝ := ((edgeless.adjMatrix ℚ).submatrix (fun x : side ↦ x.val)
      (fun y : (sideᶜ : Finset (Fin 2)) ↦ y.val)).rank
    IsSpectralExpander edgeless 0 μ ∧
    ¬(s * n / (s + μ ^ 2 * (n - s)) ≤ (side.biUnion (fun x ↦ edgeless.neighborFinset x)).card) ∧
    ¬((1 - μ ^ 2) * s * (n - s) ≤ 0 * r * (s + μ ^ 2 * (n - s))) := by
  dsimp only
  rw [noDarts_lambda]
  refine ⟨⟨fun v ↦ by simp, le_rfl, fun x _ ↦ by simp⟩, ?_, ?_⟩ <;> norm_num [side]
