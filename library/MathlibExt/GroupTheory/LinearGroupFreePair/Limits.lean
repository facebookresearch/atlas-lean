/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-!
# Joint limits for an element and its inverse

Take limits of rescaled matrices together with limits of independently
rescaled inverses, along the same sequence of group elements. Among
pairs with both entries nonzero and both products zero, minimize the
rank of the first entry. Conjugating a fixed element along a realizing
sequence then gives a new pair of minimal rank in both coordinates,
provided both resulting limits are nonzero.
-/

open Filter Topology Matrix

namespace MathlibExt.GroupTheory.LinearGroupFreePair

/-- Square matrices in the given dimension. -/
public abbrev Mat (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K

variable {G K : Type*} [Group G] [NormedField K] {n : ℕ}
    {ρ : G →* Mat n K} {A B C D : Mat n K}

/-- The two matrices arise from one sequence in the group and its
termwise inverse, allowing a separate nonzero scalar at each index
for each of the two sequences. -/
@[expose] public def JointLimit (ρ : G →* Mat n K) (A B : Mat n K) : Prop :=
  ∃ (g : ℕ → G) (a b : ℕ → K), (∀ k, a k ≠ 0) ∧ (∀ k, b k ≠ 0) ∧
    Tendsto (fun k ↦ a k • ρ (g k)) atTop (𝓝 A) ∧
    Tendsto (fun k ↦ b k • ρ (g k)⁻¹) atTop (𝓝 B)

/-- A constant sequence gives a joint limit. -/
public theorem JointLimit.const (ρ : G →* Mat n K) (g : G) :
    JointLimit ρ (ρ g) (ρ g⁻¹) :=
  ⟨fun _ ↦ g, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ one_ne_zero, fun _ ↦ one_ne_zero,
    by simp, by simp⟩

/-- Inverting the realizing sequence swaps the two limits. -/
public theorem JointLimit.symm (h : JointLimit ρ A B) : JointLimit ρ B A := by
  obtain ⟨g, a, b, ha, hb, h₁, h₂⟩ := h
  exact ⟨fun k ↦ (g k)⁻¹, b, a, hb, ha, h₂, by simpa only [inv_inv] using h₁⟩

/-- Joint limits multiply with the second pair of factors in reverse order. -/
public theorem JointLimit.mul (h : JointLimit ρ A B) (h' : JointLimit ρ C D) :
    JointLimit ρ (A * C) (D * B) := by
  obtain ⟨g, a, b, ha, hb, h₁, h₂⟩ := h
  obtain ⟨g', a', b', ha', hb', h₃, h₄⟩ := h'
  refine ⟨fun k ↦ g k * g' k, fun k ↦ a k * a' k, fun k ↦ b' k * b k,
    fun k ↦ mul_ne_zero (ha k) (ha' k), fun k ↦ mul_ne_zero (hb' k) (hb k), ?_, ?_⟩
  · simpa only [smul_mul_smul_comm, map_mul] using h₁.mul h₃
  · simpa only [_root_.mul_inv_rev, smul_mul_smul_comm, map_mul] using h₄.mul h₂

/-- A joint limit of two nonzero matrices that annihilate one another
in both orders. -/
public structure AnnihilatingPair (ρ : G →* Mat n K) (A B : Mat n K) : Prop where
  joint : JointLimit ρ A B
  left : A ≠ 0
  right : B ≠ 0
  forward : A * B = 0
  backward : B * A = 0

/-- Swapping the matrices preserves the two annihilation conditions
and the joint limit. -/
public theorem AnnihilatingPair.symm (h : AnnihilatingPair ρ A B) : AnnihilatingPair ρ B A :=
  ⟨h.joint.symm, h.right, h.left, h.backward, h.forward⟩

/-- If two such pairs have nonzero products in the prescribed orders,
the products form another pair of nonzero mutually annihilating limits. -/
public theorem AnnihilatingPair.mul (h : AnnihilatingPair ρ A B) (h' : AnnihilatingPair ρ C D)
    (h₁ : A * C ≠ 0) (h₂ : D * B ≠ 0) : AnnihilatingPair ρ (A * C) (D * B) := by
  refine ⟨h.joint.mul h'.joint, h₁, h₂, ?_, ?_⟩
  · rw [← mul_assoc, mul_assoc A C, h'.forward, mul_zero, zero_mul]
  · rw [← mul_assoc, mul_assoc D B, h.backward, mul_zero, zero_mul]

/-- Translating the first matrix of a nonzero mutually annihilating pair
on the left and right by group matrices, and the second by their inverses
in reverse order, preserves the joint limit and both annihilations. -/
public theorem AnnihilatingPair.translate (h : AnnihilatingPair ρ A B) (g k : G) :
    AnnihilatingPair ρ (ρ g * A * ρ k) (ρ k⁻¹ * B * ρ g⁻¹) := by
  have unit_image (x : G) := (Group.isUnit x).map ρ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_assoc] using
      ((JointLimit.const ρ g).mul h.joint).mul (JointLimit.const ρ k)
  · rw [ne_eq, (unit_image k).mul_left_eq_zero, (unit_image g).mul_right_eq_zero]
    exact h.left
  · rw [ne_eq, (unit_image g⁻¹).mul_left_eq_zero, (unit_image k⁻¹).mul_right_eq_zero]
    exact h.right
  · rw [mul_assoc, mul_assoc, ← mul_assoc (ρ k) (ρ k⁻¹ * B), ← mul_assoc (ρ k),
      ← map_mul, mul_inv_cancel, map_one, one_mul, ← mul_assoc A B, h.forward,
      zero_mul, mul_zero]
  · rw [mul_assoc, mul_assoc, ← mul_assoc (ρ g⁻¹) (ρ g * A), ← mul_assoc (ρ g⁻¹),
      ← map_mul, inv_mul_cancel, map_one, one_mul, ← mul_assoc B A, h.backward,
      zero_mul, mul_zero]

/-- If a nonzero mutually annihilating pair exists, a least rank of
the first component is attained. -/
public theorem exists_minimal_pair (h : ∃ A B, AnnihilatingPair ρ A B) :
    ∃ A B, AnnihilatingPair ρ A B ∧ ∀ X Y, AnnihilatingPair ρ X Y → A.rank ≤ X.rank := by
  classical
  have hr : ∃ r, ∃ A B, AnnihilatingPair ρ A B ∧ A.rank = r := by
    obtain ⟨A, B, h⟩ := h
    exact ⟨_, A, B, h, rfl⟩
  obtain ⟨A, B, hab, he⟩ := Nat.find_spec hr
  exact ⟨A, B, hab, fun X Y hxy ↦ he.le.trans (Nat.find_min' hr ⟨X, Y, hxy, rfl⟩)⟩

/-- Starting from mutually annihilating nonzero joint limits with
minimal first rank, insert the images of `g` and `g⁻¹` between them.
If both products are nonzero, they form such a pair and both have
the minimal rank. -/
public theorem AnnihilatingPair.compress (h : AnnihilatingPair ρ A B)
    (hr : ∀ X Y, AnnihilatingPair ρ X Y → A.rank ≤ X.rank)
    (g : G) (hf : A * ρ g * B ≠ 0) (hb : A * ρ g⁻¹ * B ≠ 0) :
    AnnihilatingPair ρ (A * ρ g * B) (A * ρ g⁻¹ * B) ∧
      (A * ρ g * B).rank = A.rank ∧ (A * ρ g⁻¹ * B).rank = A.rank := by
  have he : AnnihilatingPair ρ (A * ρ g) (ρ g⁻¹ * B) := by
    simpa using h.translate 1 g
  have ht : AnnihilatingPair ρ (A * ρ g * B) (A * ρ g⁻¹ * B) := by
    rw [mul_assoc A (ρ g⁻¹)] at hb ⊢
    exact he.mul h.symm hf hb
  exact ⟨ht, le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_left _ _))
    (hr _ _ ht), le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_left _ _))
    (hr _ _ ht.symm)⟩

end MathlibExt.GroupTheory.LinearGroupFreePair
