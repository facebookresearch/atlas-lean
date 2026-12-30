/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Union
public import MathlibExt.Combinatorics.ConvexPosition3D.CapWitness
import MathlibExt.Combinatorics.ConvexPosition3D.CapUnion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The finite protecting sets and the size of a cap union

A red protecting set takes the first and third intervals around a triple; blue takes the
remaining groups except the middle group. Disjoint mutually protected caps contribute their
full cardinalities to the union.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set

/-- **Protecting groups for a triple.** For ordered indices $a<b<c$, the red union consists of
the groups with $r<a$ or $b<r\le c$. The blue union takes the other groups except group $b$.
The formula is defined for any three indices. -/
@[expose] public noncomputable def sideUnion {N : ℕ} {E : Type*} (X : Fin N → Finset E)
    (a b c : Fin N) (red : Bool) : Finset E := by
  classical
  exact (Finset.univ.filter fun r ↦ if red then r < a ∨ b < r ∧ r ≤ c
    else r ≠ b ∧ ¬ (r < a ∨ b < r ∧ r ≤ c)).biUnion X

/-- **Membership in a protecting union.** A point belongs exactly when it is in one of the
groups selected by the red or blue index condition. -/
public theorem mem_sideUnion {N : ℕ} {E : Type*} {X : Fin N → Finset E} {a b c : Fin N} {col : Bool}
    {z : E} : z ∈ sideUnion X a b c col ↔ ∃ r, (if col then r < a ∨ b < r ∧ r ≤ c else
      r ≠ b ∧ ¬ (r < a ∨ b < r ∧ r ≤ c)) ∧ z ∈ X r := by
  classical
  simp [sideUnion]

/-- **Counting equally sized mutually protected caps.** Suppose $L$ pairwise disjoint point
groups each contain an $a$-point cap protected by all the other groups together. Their union
contains $La$ points in convex position. -/
public theorem convex_of_protected_groups {E : Type*} [AddCommGroup E] [Module ℝ E] {L : ℕ}
    (X : Fin L → Finset E) (hdis : Pairwise fun i j ↦ Disjoint (X i) (X j)) (a : ℕ)
    (hcap : ∀ l, HasCap (X l) (⋃ j : {j : Fin L // j ≠ l}, (X j : Set E)) a) :
    HasConvex (⋃ l, (X l : Set E)) (L * a) := by
  classical
  choose S hS hc hf using hcap
  let U := Finset.univ.biUnion S
  have hU : (U : Set E) = ⋃ i, (S i : Set E) := by ext; simp [U]
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [hU]; exact iUnion_mono hS
  · have hd : ((Finset.univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint S := by
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun z hz hz' ↦ Finset.disjoint_left.mp (hdis hij) (hS i hz)
        (hS j hz')
    simp [U, Finset.card_biUnion hd, hc]
  · change ConvexIndependent ℝ (fun z : ↥(U : Set E) ↦ z.val)
    rw [hU]
    apply convexIndependent_iUnion_of_caps (fun i ↦ (S i : Set E)) _ hf
    intro i j hij z hz
    exact mem_iUnion.mpr ⟨⟨j, hij.symm⟩, hS j hz⟩

end MathlibExt.Combinatorics.ConvexPosition3D
