/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.ValuationDemandType
import Mathlib.Tactic

/-!
# Tests for demand types

* One good and the bundles `0` and `1`, the bundle `1` worth `1`: at the price `1` both bundles
  are demanded, so it is an indifference price, and at the price `0` only the bundle `1` is
  demanded; the single price `1` is a facet of the locus, ruling out the empty set of normals.
* The demand type `±{1}` contains exactly the one-good valuations with nonempty domain, as
  the only primitive integer vectors of `ℤ¹` are `1` and `-1`.
-/

namespace DomainsTest.Economics.DemandTypes

open Finset Domains.Economics.DemandTypes

/-! ### One good and two bundles -/

-- The bundles `0` and `1` of one good.
private def bundles : Finset (Fin 1 → ℤ) := {0, 1}

private def zero : bundles := ⟨0, by simp [bundles]⟩

private def one : bundles := ⟨1, by simp [bundles]⟩

-- The bundle `1` is worth `1`, the bundle `0` nothing.
private noncomputable def val : bundles → ℝ := fun x => ((x : Fin 1 → ℤ) 0 : ℝ)

private theorem zero_ne_one' : zero ≠ one := by
  intro h
  have := congrArg (fun x : bundles => (x : Fin 1 → ℤ) 0) h
  simp [zero, one] at this

-- At a price `p`, the bundle `x` gives `x (1 - p)`.
private theorem surplus_val (p : Fin 1 → ℝ) (x : bundles) :
    surplus val p x = ((x : Fin 1 → ℤ) 0 : ℝ) * (1 - p 0) := by
  simp [surplus, val, dotProduct]
  ring

-- At the price `1` both bundles are demanded.
example : (fun _ => 1) ∈ indifferenceLocus val := by
  have hall : ∀ x : bundles, x ∈ demandSet val (fun _ => 1) := fun x =>
    mem_demandSet.2 fun z => by simp [surplus_val]
  exact one_lt_card.2 ⟨zero, hall zero, one, hall one, zero_ne_one'⟩

-- At the price `0` only the bundle `1` is demanded.
example : (fun _ => 0) ∈ uniqueDemandRegion val one := by
  rw [uniqueDemandRegion_eq]
  intro z hz
  simp only [surplus_val, sub_zero, mul_one]
  -- The bundle `z` is `0`.
  have hz0 : (z : Fin 1 → ℤ) = 0 := by
    have hz' := z.2
    simp only [bundles, mem_insert, mem_singleton] at hz'
    rcases hz' with h | h
    · exact h
    · exact absurd (Subtype.ext h) hz
  simp [hz0, one]

-- The prices at which both bundles are demanded form the facet `{1}`.
private theorem isFacet_val : IsFacet val {fun _ => 1} := by
  have hP : pairDemandSet val one zero = {fun _ => 1} := by
    ext p
    simp only [pairDemandSet, Set.mem_ofPred_eq, surplus_val, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, -⟩
      have h0 : p 0 = 1 := by
        have h' : 1 - p 0 = 0 := by simpa [one, zero] using h
        linarith
      funext i
      rw [Subsingleton.elim i 0, h0]
    · rintro rfl
      exact ⟨by simp [one, zero], fun z => by simp⟩
  rw [isFacet_iff]
  refine ⟨one, zero, zero_ne_one'.symm, hP.symm, Set.singleton_nonempty _, ?_⟩
  simp [vectorSpan_singleton]

-- The facet at price `1` needs a normal, so the empty direction set does not suffice.
example : ⟨bundles, val⟩ ∉ demandType (n := 1) ⟨∅, by simp [IsDemandTypeVectors]⟩ := by
  intro h
  obtain ⟨v, hv, -⟩ := (mem_demandType_iff.mp h).2 _ isFacet_val
  exact hv

/-! ### Every valuation of one good -/

-- The vectors `1` and `-1` of `ℤ¹`.
private def pmOne : Set (Fin 1 → ℤ) := {1, -1}

-- A primitive vector of `ℤ¹` is `1` or `-1`.
private theorem eq_one_or_eq_neg_one {v : Fin 1 → ℤ} (hv : univ.gcd v = 1) : v = 1 ∨ v = -1 := by
  rw [univ_unique, gcd_singleton, normalize_eq_one, Int.isUnit_iff] at hv
  rcases hv with h | h
  · left
    funext i
    rw [Subsingleton.elim i default, h]
    rfl
  · right
    funext i
    rw [Subsingleton.elim i default, h]
    rfl

theorem isDemandTypeVectors_pmOne : IsDemandTypeVectors pmOne := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rcases hv with rfl | rfl
    · refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
      rw [univ_unique, gcd_singleton]
      rfl
    · refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
      rw [univ_unique, gcd_singleton]
      rfl
  · rcases hv with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)

-- Every valuation of one good passes the facet-normal test for `±{1}`.
private theorem isOfDemandType_pmOne {A : Finset (Fin 1 → ℤ)} (u : A → ℝ) :
    IsOfDemandType pmOne u := by
  rw [isOfDemandType_iff isDemandTypeVectors_pmOne]
  intro F _ v hv _
  rcases eq_one_or_eq_neg_one hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

-- The facet-normal test alone does not exclude the empty domain, but membership does.
example {A : Finset (Fin 1 → ℤ)} (u : A → ℝ) :
    ⟨A, u⟩ ∈ demandType ⟨pmOne, isDemandTypeVectors_pmOne⟩ ↔ A.Nonempty :=
  mem_demandType_iff.trans (and_iff_left (isOfDemandType_pmOne u))

end DomainsTest.Economics.DemandTypes
