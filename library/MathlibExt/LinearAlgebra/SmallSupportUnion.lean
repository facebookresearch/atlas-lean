/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The support union of the small-support vectors of a subspace

For finite `ι` and a subspace `V` of `ι → K`, the vectors with at most `s` nonzero coordinates
have all their supports inside a set of at most `s * finrank V` coordinates
(`Submodule.ncard_smallSupportUnion_le`): a basis of their span may be chosen among them, and the
support of a combination lies in the union of the supports of the vectors combined.
-/

@[expose] public section

namespace Submodule

open Module

variable {K : Type*} [Field K] {ι : Type*}

namespace Internal

/-- The support of a vector of the span of a set lies in the union of the supports of the set. -/
private theorem support_subset_of_mem_span {S : Set (ι → K)} {v : ι → K}
    (hv : v ∈ Submodule.span K S) : Function.support v ⊆ ⋃ w ∈ S, Function.support w := by
  induction hv using Submodule.span_induction with
  | mem w hw => exact fun i hi => Set.mem_biUnion hw hi
  | zero => simp
  | add u w _ _ hu hw =>
      refine fun i hi => ?_
      by_cases h : u i = 0
      · exact hw (by simpa [Function.mem_support, h] using hi)
      · exact hu h
  | smul c u _ hu =>
      refine fun i hi => hu ?_
      simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul, ne_eq] at hi ⊢
      exact fun h => hi (by simp [h])

end Internal

/-- The coordinates in the support of some vector of `V` with at most `s` nonzero coordinates. -/
def smallSupportUnion (V : Submodule K (ι → K)) (s : ℕ) : Set ι :=
  {i | ∃ v ∈ V, (Function.support v).encard ≤ s ∧ i ∈ Function.support v}

/-- For finite `ι`, `smallSupportUnion V s` has at most `s * finrank K V` elements. -/
theorem ncard_smallSupportUnion_le [Finite ι] (V : Submodule K (ι → K)) (s : ℕ) :
    (smallSupportUnion V s).ncard ≤ s * finrank K V := by
  classical
  have := Fintype.ofFinite ι
  set S : Set (ι → K) := {v | v ∈ V ∧ (Function.support v).encard ≤ s} with hS
  obtain ⟨F, hFS, hFspan, hFindep⟩ := exists_linearIndependent K S
  have hFfin : F.Finite := hFindep.setFinite
  have hFfintype : Fintype F := hFfin.fintype
  have hFcard : F.toFinset.card ≤ finrank K V := by
    have hspan_le : Submodule.span K F ≤ V := Submodule.span_le.mpr fun w hw => (hFS hw).1
    have hrk : finrank K (Submodule.span K F) = F.toFinset.card := finrank_span_set_eq_card hFindep
    have := Submodule.finrank_mono (R := K) (M := ι → K) hspan_le
    omega
  have hcov : smallSupportUnion V s
      ⊆ ↑(F.toFinset.biUnion fun w => (Function.support w).toFinset) := by
    rintro i ⟨v, hvV, hvs, hiv⟩
    have hvS : v ∈ Submodule.span K S := Submodule.subset_span ⟨hvV, hvs⟩
    rw [← hFspan] at hvS
    have := Internal.support_subset_of_mem_span hvS hiv
    simp only [Set.mem_iUnion, exists_prop] at this
    obtain ⟨w, hw, hiw⟩ := this
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.mem_toFinset, exists_prop]
    exact ⟨w, hw, hiw⟩
  have hcard : ∀ w ∈ F.toFinset, (Function.support w).toFinset.card ≤ s := by
    intro w hw
    rw [← Set.ncard_eq_toFinset_card']
    exact (Set.encard_le_coe_iff_finite_ncard_le.1 (hFS (Set.mem_toFinset.mp hw)).2).2
  calc (smallSupportUnion V s).ncard
      ≤ (F.toFinset.biUnion fun w => (Function.support w).toFinset).card :=
        (Set.ncard_le_ncard hcov (Finset.finite_toSet _)).trans (Set.ncard_coe_finset _).le
    _ ≤ ∑ w ∈ F.toFinset, (Function.support w).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ F.toFinset, s := Finset.sum_le_sum hcard
    _ = s * F.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ s * finrank K V := Nat.mul_le_mul_left _ hFcard

end Submodule
