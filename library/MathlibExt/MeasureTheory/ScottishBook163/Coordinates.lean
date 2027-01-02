/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Constructions

/-!
# Coordinate ranks on Talagrand's product space

The factor of rank `n` has `2 ^ n` points. Including rank zero adds a singleton factor.
Freezing a prefix is the retraction onto the atom sharing that prefix.

## References

* [M. Talagrand, *Maharam's problem* (§2, (2.1), (2.3); §3, Definition 3.4)][talagrand2006maharam]
-/

@[expose] public section

open TopologicalSpace

namespace MathlibExt.MeasureTheory.Talagrand

/-- The compact product on which the submeasures are constructed. -/
abbrev Point := (n : ℕ) → Fin (2 ^ n)

/-- The Boolean algebra of clopen sets in the product. -/
abbrev Event := Clopens Point

/-- A cell fixing one coordinate. -/
def cell (n : ℕ) (j : Fin (2 ^ n)) : Event :=
  ⟨{x | x n = j}, (isClopen_discrete {j}).preimage (continuous_apply n)⟩

/-- Cells at one coordinate are pairwise disjoint. -/
theorem disjoint_cell (n : ℕ) : Pairwise (fun j k ↦ Disjoint (cell n j) (cell n k)) := by
  intro j k hjk
  refine Clopens.coe_disjoint.mp (Set.disjoint_left.mpr fun x hx hy ↦ ?_)
  exact hjk ((show x n = j from hx).symm.trans hy)

/-- The clopen event avoiding one prescribed value at each of finitely many coordinates. -/
def avoid (I : Finset ℕ) (z : Point) : Event := (I.sup fun n ↦ cell n (z n))ᶜ

/-- A point is in the avoidance event precisely when all of its specified values differ. -/
theorem mem_avoid {I : Finset ℕ} {z x : Point} : x ∈ avoid I z ↔ ∀ n ∈ I, x n ≠ z n := by
  change x ∈ ((↑(I.sup fun n ↦ cell n (z n)) : Set Point)ᶜ) ↔ _
  simp only [Clopens.coe_finset_sup, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  rfl

/-- Agreement through rank `m`. -/
def Agree (m : ℕ) (x y : Point) : Prop := ∀ i ≤ m, x i = y i

/-- Replace the first `m` coordinates by the prefix of `z`. -/
def pin (m : ℕ) (z x : Point) : Point := fun i ↦ if i ≤ m then z i else x i

/-- Replacing the rank-zero prefix is the identity because that factor is a singleton. -/
theorem pin_zero_eq (u a : Point) : pin 0 u a = a := by
  funext i
  cases i with
  | zero => exact Subsingleton.elim (α := Fin 1) _ _
  | succ i => simp [pin]

/-- Pull a clopen event back under prefix replacement. -/
def pinPreimage (m : ℕ) (z : Point) (c : Event) : Event :=
  ⟨pin m z ⁻¹' c, c.isClopen.preimage (continuous_pi fun i ↦ by
    by_cases hi : i ≤ m
    · simpa only [pin, ite_eq_left hi] using
        (continuous_const (y := z i) : Continuous fun _ : Point ↦ z i)
    · simpa only [pin, ite_eq_right hi] using
        (continuous_apply i : Continuous fun x : Point ↦ x i))⟩

/-- Membership in an event of rank at most `n` depends only on the prefix through `n`. -/
def AtRank (n : ℕ) (c : Event) : Prop := ∀ x y, Agree n x y → (x ∈ c ↔ y ∈ c)

/-- Every rank-`m` atom admits a rank-`n` hole disjoint from `X` with large pulled-back mass. -/
def ThinAt (ν : Event → ENNReal) (m n : ℕ) (X : Event) : Prop :=
  ∀ z : Point, ∃ c : Event, AtRank n c ∧ (∀ x ∈ c, Agree m x z) ∧ Disjoint c X ∧
    1 ≤ ν (pinPreimage m z c)

/-- Thinness relative to a submeasure at each ordered pair of distinct marked ranks. -/
def Thin (ν : Event → ENNReal) (I : Finset ℕ) (X : Event) : Prop :=
  ∀ m ∈ I, ∀ n ∈ I, m < n → ThinAt ν m n X

end MathlibExt.MeasureTheory.Talagrand
