/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.LinearAlgebra.GeneralPosition
import MathlibExt.Combinatorics.ConvexPosition3D.CenterCut
import MathlibExt.Combinatorics.ConvexPosition3D.GeneralPositionBoundary
import MathlibExt.Geometry.Convex.RadoCenterpoint

/-!
# Strict half-space selection using centerpoints

Combining a simultaneous center cut with the general-position boundary bound retains a fixed
fraction of each of $d+1$ finite sets on its assigned side of a single hyperplane.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
open scoped InnerProductSpace

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem card_on_boundary {d n : ℕ} {p : Fin n → Space d}
    (hgp : IsGeneralPosition ℝ d p) {v : Space d} (hv : v ≠ 0) (b : ℝ) :
    Fintype.card {j // ⟪v, p j⟫_ℝ = b} ≤ d := by
  classical
  let f : Space d →ᵃ[ℝ] ℝ := ((innerₛₗ ℝ) v).toAffineMap
  let H := (affineSpan ℝ ({b} : Set ℝ)).comap f
  have memH (w : Space d) : w ∈ H ↔ ⟪v, w⟫_ℝ = b := by
    change f w ∈ ((affineSpan ℝ ({b} : Set ℝ) : AffineSubspace ℝ ℝ) : Set ℝ) ↔ _
    rw [AffineSubspace.affineSpan_singleton]
    rfl
  have hH : H ≠ ⊤ := by
    intro ht
    have hall (w : Space d) : ⟪v, w⟫_ℝ = b := (memH w).mp (by simp [ht])
    exact (inner_self_ne_zero.mpr hv) ((hall v).trans (by simpa using (hall 0).symm))
  rw [Fintype.card_subtype]
  have h := card_le_of_mem_proper_affineSubspace (K := ℝ) (H := H) (p := p)
    (by simpa using hgp) hH (Finset.univ.filter fun j ↦ ⟪v, p j⟫_ℝ = b)
    (fun j hj ↦ (memH _).mpr (Finset.mem_filter.mp hj).2)
  simpa using h

private theorem le_count_lt_add_boundary {n : ℕ} (f : Fin n → ℝ) (b : ℝ) :
    Fintype.card {j // f j ≤ b} ≤ Fintype.card {j // f j < b} + Fintype.card {j // f j = b} := by
  classical
  simp only [Fintype.card_subtype]
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro i hi
  rcases (Finset.mem_filter.mp hi).2.lt_or_eq with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- **Prescribed strict sides for large point sets.** In $\mathbb R^d$, $d>0$, consider $d+1$
point families, each in general position and each of size at least $2d(d+1)$. Mark each family
lower or upper. There is an oriented hyperplane whose open lower or upper side, as prescribed,
contains at least $1/(2(d+1))$ of the members of each family. -/
public theorem exists_fraction_cut {d : ℕ} (hd : 0 < d) (n : Fin (d + 1) → ℕ)
    (p : ∀ i, Fin (n i) → EuclideanSpace ℝ (Fin d)) (hn : ∀ i, 2 * d * (d + 1) ≤ n i)
    (hgp : ∀ i, IsGeneralPosition ℝ d (p i)) (lower : Fin (d + 1) → Bool) :
    ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ ∃ b : ℝ, ∀ i, if lower i then
      n i ≤ 2 * (d + 1) * Fintype.card {j // ⟪v, p i j⟫_ℝ < b} else
      n i ≤ 2 * (d + 1) * Fintype.card {j // b < ⟪v, p i j⟫_ℝ} := by
  have hpos (i) : 0 < n i := (show 0 < 2 * d * (d + 1) by positivity).trans_le (hn i)
  choose q _ hdepth using fun i ↦
    MathlibExt.Geometry.Convex.RadoCenterpointWanted.rado_centerpoint (hpos i) (p i)
  obtain ⟨v, hv, b, hb⟩ := exists_oriented_center_cut hd q lower
  refine ⟨v, hv, b, ?_⟩
  intro i
  have cut (w : Space d) (hw : w ≠ 0) (t : ℝ) (hc : ⟪w, q i⟫_ℝ ≤ t) :
      n i ≤ 2 * (d + 1) * Fintype.card {j // ⟪w, p i j⟫_ℝ < t} := by
    have hbound := card_on_boundary (hgp i) hw t
    have hcount := le_count_lt_add_boundary (fun j ↦ ⟪w, p i j⟫_ℝ) t
    have h := (hdepth i w t hc).trans (Nat.mul_le_mul_left _
      (hcount.trans (Nat.add_le_add_left hbound _)))
    nlinarith only [h, hn i]
  cases hside : lower i with
  | true => simpa using cut v hv b (by simpa [hside] using hb i)
  | false =>
    simpa only [Bool.false_eq_true, ite_false, inner_neg_left, neg_lt_neg_iff] using
      cut (-v) (neg_ne_zero.mpr hv) (-b) (by simpa [hside, inner_neg_left] using hb i)

end MathlibExt.Combinatorics.ConvexPosition3D
