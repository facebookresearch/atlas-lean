/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CATZeroPowerAlternativeAMR10Problem0207
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

namespace MathlibExtTest.GroupTheory.CATZeroPowerAlternativeAMR10Problem0207

open MathlibExt.GroupTheory.CATZeroPowerAlternativeAMR10Problem0207Wanted
open MathlibExt.Geometry.CATZeroSpaceShared

-- Even choosing the two exponents independently does not suffice. Passing to their
-- product preserves commutation and gives a subgroup in the free case.
example : ¬ (∀ (G : Type) [Group G] (X : Type) [MetricSpace X] [ProperSpace X] [MulAction G X],
    IsCATZero X → IsIsometricSMul G X → ProperlyDiscontinuousSMul G X →
      (∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, x ∈ (fun y => g • y) '' K) →
      ∀ a b : G, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
        (IsFreeGroup (Subgroup.closure ({a ^ m, b ^ n} : Set G)) ∨ Commute (a ^ m) (b ^ n))) := by
  intro h
  apply catZeroPowerAlternative_refuted
  intro G _ X _ _ _ hc hi hp hk a b
  obtain ⟨m, n, hm, hn, hpair⟩ := h G X hc hi hp hk a b
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [pow_mul, Nat.mul_comm m n, pow_mul]
  rcases hpair with hf | hab
  · left
    let H := Subgroup.closure ({a ^ m, b ^ n} : Set G)
    have hle : Subgroup.closure ({(a ^ m) ^ n, (b ^ n) ^ m} : Set G) ≤ H := by
      rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨H.pow_mem (Subgroup.subset_closure (by simp)) _,
        H.pow_mem (Subgroup.subset_closure (by simp)) _⟩
    exact IsFreeGroup.ofMulEquiv (Subgroup.subgroupOfEquivOfLe hle)
  · right
    have hcomm := (hab.pow_left n).pow_right m
    have hset : ({(a ^ m) ^ n, (b ^ n) ^ m} : Set G).Pairwise Commute := by
      simp only [Set.Pairwise, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro _ (rfl | rfl) _ (rfl | rfl) hne
      · exact (hne rfl).elim
      · exact hcomm
      · exact hcomm.symm
      · exact (hne rfl).elim
    have hclosure := Subgroup.isMulCommutative_closure hset
    exact fun _ hx _ hy => setLike_mul_comm hx hy

end MathlibExtTest.GroupTheory.CATZeroPowerAlternativeAMR10Problem0207
