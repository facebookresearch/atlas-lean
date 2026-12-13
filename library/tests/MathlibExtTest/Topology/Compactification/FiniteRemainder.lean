/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Compactification.FiniteRemainder
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic

open FiniteRemainder Set Topology

namespace FiniteRemainderTest

-- Partition ℕ into even and odd, then move just zero from one class to the other.
private def color (n : ℕ) : Bool := decide (n % 2 = 0)
private def moveZero (n : ℕ) : Bool := if n = 0 then !(color n) else color n

private lemma fibers_infinite (i : Bool) : (color ⁻¹' {i}).Infinite := by
  cases i
  · let u (n : ℕ) := 2 * n + 1
    have hi : Function.Injective u := by intro a b e; dsimp [u] at e; omega
    apply (infinite_range_of_injective hi).mono
    rintro _ ⟨n, rfl⟩; simp [u, color, Nat.add_mod]
  · let u (n : ℕ) := 2 * n
    have hi : Function.Injective u := by intro a b e; dsimp [u] at e; omega
    apply (infinite_range_of_injective hi).mono
    rintro _ ⟨n, rfl⟩; simp [u, color]

example : letI := partitionTopology color
    DenseRange (Sum.inl : ℕ → ℕ ⊕ Bool) :=
  (model_properties color).2.2.2.mpr fibers_infinite

example : color ≠ moveZero ∧ partitionTopology color = partitionTopology moveZero := by
  constructor
  · intro e; have := congrFun e 0; simp [moveZero, color] at this
  · apply (marked_eq_iff ..).mpr
    apply (finite_singleton 0).subset
    intro d h; by_contra ne
    exact h (by simp [moveZero, show d ≠ 0 from ne])

-- Exchanging *all* labels fails the identity-marked test but works if the boundary is exchanged.
example : partitionTopology color ≠ partitionTopology (fun n ↦ !(color n)) ∧
    Continuous[partitionTopology color, partitionTopology (fun n ↦ !(color n))]
      (Sum.map (id : ℕ → ℕ) Bool.not) := by
  constructor
  · intro h
    have small := (marked_eq_iff ..).mp h
    apply (infinite_univ : (univ : Set ℕ).Infinite) (small.subset ?_)
    intro n _; change color n ≠ !(color n); cases color n <;> decide
  · apply (FiniteRemainder.continuous_iff ..).mpr; simp

-- The labels can instead be merged. This extension is continuous but not injective.
example : Continuous[partitionTopology color, partitionTopology (fun _ : ℕ ↦ ())]
    (Sum.map id (fun _ : Bool ↦ ())) ∧
    ¬ Function.Injective (Sum.map (id : ℕ → ℕ) (fun _ : Bool ↦ ())) := by
  refine ⟨(FiniteRemainder.continuous_iff ..).mpr (by simp), fun h ↦ ?_⟩
  exact Bool.false_ne_true (Sum.inr.inj (h (a₁ := Sum.inr false) (a₂ := Sum.inr true) rfl))

-- A finite class gives a non-dense core, even though the total space remains compact Hausdorff.
example : let p : ℕ → Bool := fun n ↦ decide (n = 0)
    letI := partitionTopology p
    CompactSpace (ℕ ⊕ Bool) ∧ T2Space (ℕ ⊕ Bool) ∧ ¬ DenseRange (Sum.inl : ℕ → ℕ ⊕ Bool) := by
  dsimp only
  let p : ℕ → Bool := fun n ↦ decide (n = 0)
  have h := model_properties p
  exact ⟨h.1, h.2.1, fun hd ↦ h.2.2.2.mp hd true ((finite_singleton 0).subset (by simp [p]))⟩

-- Even after relabeling the two ends, transverse partitions can be incompatible:
-- infinitely many points realize every pair of colors.
example (g : Bool → Bool) :
    ¬ Continuous[partitionTopology (fun x : Bool × Bool × ℕ ↦ x.1),
      partitionTopology (fun x : Bool × Bool × ℕ ↦ x.2.1)]
        (Sum.map id g) := by
  intro h
  have small := (FiniteRemainder.continuous_iff _ _ g).mp h
  let u (n : ℕ) := (true, !(g true), n)
  have inj : Function.Injective u := fun _ _ e ↦ congrArg (fun z ↦ z.2.2) e
  apply (infinite_range_of_injective inj).not_finite (small.subset ?_)
  rintro _ ⟨n, rfl⟩; change (!(g true)) ≠ g true; cases g true <;> decide

end FiniteRemainderTest
