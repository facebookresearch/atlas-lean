/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RandomErasureCodeAchievability

open InformationTheory Finset

-- With two messages and two fair-erasure uses, the bound is 9/32.
example : ∃ (K : Fin 2 → Fin 2 → Bool) (D : (s : Finset (Fin 2)) → (s → Bool) → Fin 2),
    (∑ s : Finset (Fin 2), (1 - (1 / 2 : ℝ)) ^ s.card * (1 / 2 : ℝ) ^ (2 - s.card) *
      ((∑ i : Fin 2, if D s (fun t => K t i) = i then (0 : ℝ) else 1) / 2)) ≤ 9 / 32 := by
  obtain ⟨K,D,ub⟩ := random_erasure_code_achievability 2 2 (by decide) (1/2)
    (by constructor <;> norm_num)
  refine ⟨K,D,?_⟩
  convert ub using 1; norm_num [sum_range_succ,Nat.choose]
