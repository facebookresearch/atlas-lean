/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SumFreeAbelianGroupsLeMaxDistinctSumFreeCountSharp

/-! # Tests for the sharp lower bound on maximal distinct sum-free sets -/

namespace MathlibExtTest.Combinatorics.Additive.SumFreeAbelianGroupsLeMaxDistinctSumFreeCountSharp

open MetaMathlibExt

example :
    ∃ C n₀ : ℕ, ∀ (K : Type) [AddCommGroup K] [Fintype K],
      Odd (Fintype.card K) →
      n₀ ≤ Fintype.card ((Fin 1 → ZMod 4) × (Fin 1 → ZMod 2) × K) →
      (C : ℝ) ≤ (Fintype.card ((Fin 1 → ZMod 4) × (Fin 1 → ZMod 2) × K) : ℝ) / 4 →
      6 * (2 : ℝ) ^ ((Fintype.card ((Fin 1 → ZMod 4) × (Fin 1 → ZMod 2) × K) : ℝ) / 4) +
          (2 : ℝ) ^ ((Fintype.card ((Fin 1 → ZMod 4) × (Fin 1 → ZMod 2) × K) : ℝ) / 4 - 1)
        ≤ maxDistinctSumFreeCount ((Fin 1 → ZMod 4) × (Fin 1 → ZMod 2) × K) := by
  obtain ⟨C, hC⟩ := le_maxDistinctSumFreeCount_sharp
  obtain ⟨n₀, hn₀⟩ := hC 1 (by norm_num)
  refine ⟨C, n₀, fun K _ _ hodd hn hratio => ?_⟩
  have h := hn₀ 1 1 (fun _ => 2) K (by decide) (fun _ => by decide) hodd hn
    (by norm_num at hratio ⊢; exact hratio)
  norm_num at h ⊢
  exact h

end MathlibExtTest.Combinatorics.Additive.SumFreeAbelianGroupsLeMaxDistinctSumFreeCountSharp
