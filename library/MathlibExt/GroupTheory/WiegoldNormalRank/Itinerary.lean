/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import MathlibExt.GroupTheory.WiegoldNormalRank.Catenation
import Mathlib.Tactic.Linarith

/-!
# Realizing a finite itinerary with a free product action

Slot `j` is the open interval `(j, j + 2)`. The even slots belong to the left factor and the
odd slots to the right. Interior overlaps only occur between slots of different factors.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Monoid.Coprod Set

variable {A : Type*} [Group A]

/-- Place the letter from slot `t` in the corresponding factor. -/
@[expose] public def atSlot (t : ℤ) (a : A) : A ∗ A :=
  if t % 2 = 0 then inl a else inr a

/-- Inverting a syllable does not change its slot. -/
@[simp] public theorem atSlot_inv (t : ℤ) (a : A) : atSlot t a⁻¹ = (atSlot t a)⁻¹ := by
  unfold atSlot
  split <;> exact map_inv _ _

private theorem disjoint_slots {J : Type*} (t : J → ℤ) (ht : Function.Injective t) (b : ℤ) :
    Pairwise fun i j : {j // t j % 2 = b} ↦
      Disjoint (cell ((t i : ℝ) + 1)) (cell ((t j : ℝ) + 1)) := by
  intro i j h
  have hne : t i ≠ t j := fun e ↦ h (Subtype.ext (ht e))
  have hi := i.property
  have hj := j.property
  apply disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hgap : (t i : ℝ) + 2 ≤ t j := by exact_mod_cast (show t i + 2 ≤ t j by omega)
    linarith [hx.2, hy.1]
  · have hgap : (t j : ℝ) + 2 ≤ t i := by exact_mod_cast (show t j + 2 ≤ t i by omega)
    linarith [hy.2, hx.1]

/-- On slots of the appropriate parity, the left or right free factor can perform a whole
prescribed local action, not just a single motion. -/
public theorem assemble_slots {J : Type*} (t : J → ℤ) (ht : Function.Injective t)
    (τ : ∀ j, A →* cell ((t j : ℝ) + 1) ≃o cell ((t j : ℝ) + 1)) :
    ∃ σ : A ∗ A →* ℝ ≃o ℝ, ∀ j g (x : cell ((t j : ℝ) + 1)),
      σ (atSlot (t j) g) x.val = (τ j g x : ℝ) := by
  let side (b : ℤ) : A →* ℝ ≃o ℝ := glueActions (disjoint_slots t ht b) (fun _ ↦ inferInstance)
    (fun i : {j // t j % 2 = b} ↦ τ i.val)
  have eval (b : ℤ) (j : J) (h : t j % 2 = b) (g : A) (x : cell ((t j : ℝ) + 1)) :
      side b g x.val = (τ j g x : ℝ) :=
    glueActions_inside (disjoint_slots t ht b) _ _ g (i := ⟨j, h⟩) x.property
  refine ⟨lift (side 0) (side 1), fun j g x ↦ ?_⟩
  by_cases hz : t j % 2 = 0
  · simpa [atSlot, hz] using eval 0 j hz g x
  · simpa [atSlot, hz] using eval 1 j (by omega) g x

/-- One nonidentity letter can perform any prescribed step in each occupied slot. All steps
occur in a single free-product action; inverse evaluation implements the right-action convention. -/
public theorem realize_slots {J : Type*} (ρ : A →* ℝ ≃o ℝ) (t : J → ℤ) (ht : Function.Injective t)
    (a : J → A) (ha : ∀ j, ρ (a j) ≠ 1) (x y : J → ℝ)
    (hx : ∀ j, x j ∈ cell ((t j : ℝ) + 1)) (hy : ∀ j, y j ∈ cell ((t j : ℝ) + 1)) :
    ∃ σ : A ∗ A →* ℝ ≃o ℝ, ∀ j, σ (atSlot (t j) (a j))⁻¹ (x j) = y j := by
  have side (c : ℤ) : ∃ τ : A →* ℝ ≃o ℝ, ∀ j, t j % 2 = c → τ (a j)⁻¹ (x j) = y j := by
    obtain ⟨τ, hs, _⟩ := prescribe_cells ρ (fun j : {j // t j % 2 = c} ↦ (a j.val)⁻¹)
      (fun j ↦ by simpa using ha j.val) (fun j ↦ (t j.val : ℝ) + 1) _ _ (disjoint_slots t ht c)
      (fun j ↦ hx j.val) (fun j ↦ hy j.val)
    exact ⟨τ, fun j h ↦ hs ⟨j, h⟩⟩
  obtain ⟨σ, hs⟩ := side 0
  obtain ⟨τ, ht'⟩ := side 1
  refine ⟨lift σ τ, fun j ↦ ?_⟩
  by_cases hz : t j % 2 = 0
  · simpa [atSlot, hz] using hs j hz
  · simpa [atSlot, hz] using ht' j (by omega)

/-- A reserved slot may use a specified action instead of a single prescribed step. -/
public theorem realize_slots_except {J : Type*} (ρ : A →* ℝ ≃o ℝ) (t : J → ℤ)
    (ht : Function.Injective t) (a : J → A) (ha : ∀ j, ρ (a j) ≠ 1) (x y : J → ℝ)
    (hx : ∀ j, x j ∈ cell ((t j : ℝ) + 1)) (hy : ∀ j, y j ∈ cell ((t j : ℝ) + 1))
    (k : J) (v : A →* cell ((t k : ℝ) + 1) ≃o cell ((t k : ℝ) + 1)) :
    ∃ σ : A ∗ A →* ℝ ≃o ℝ, (∀ j ≠ k, σ (atSlot (t j) (a j))⁻¹ (x j) = y j) ∧
      ∀ g (u : cell ((t k : ℝ) + 1)), σ (atSlot (t k) g) u.val = (v g u : ℝ) := by
  classical
  have loc (j : J) := step_on_cell ρ (a j)⁻¹ (by simpa using ha j) ((t j : ℝ) + 1)
    ⟨x j, hx j⟩ ⟨y j, hy j⟩
  choose τ hτ using loc
  obtain ⟨σ, hs⟩ := assemble_slots t ht (Function.update τ k v)
  refine ⟨σ, ?_, fun g u ↦ by simpa using hs k g u⟩
  intro j hj
  rw [← atSlot_inv]
  have e := hs j (a j)⁻¹ ⟨_, hx j⟩
  rw [Function.update_of_ne hj] at e
  exact e.trans (congrArg Subtype.val (hτ j))

/-- The first `k` syllables of an alternating word, beginning in the left factor. -/
@[expose] public def alternatingPrefix (g : ℕ → A) (k : ℕ) : A ∗ A :=
  ((List.range k).map fun i : ℕ ↦ atSlot i (g i)).prod

/-- Prescribed one-letter motions determine the location of the endpoint of a prefix. -/
public theorem trace_prefix (σ : A ∗ A →* ℝ ≃o ℝ) (g : ℕ → A) (x : ℕ → ℝ) (k : ℕ)
    (h : ∀ i < k, σ (atSlot i (g i))⁻¹ (x i) = x (i + 1)) :
    σ (alternatingPrefix g k)⁻¹ (x 0) = x k := by
  induction k with
  | zero => simp [alternatingPrefix, RelIso.one_apply]
  | succ k ih =>
    have hp : alternatingPrefix g (k + 1) = alternatingPrefix g k * atSlot k (g k) :=
      List.prod_range_succ _ _
    rw [hp, mul_inv_rev, map_mul, RelIso.mul_apply, ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))]
    exact h k (Nat.lt_succ_self k)

end MathlibExt.GroupTheory.WiegoldNormalRank
