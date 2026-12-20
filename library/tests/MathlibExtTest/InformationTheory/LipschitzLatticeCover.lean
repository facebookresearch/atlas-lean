/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.LipschitzLatticeCover

open InformationTheory Set

-- Both mesh endpoints and every intermediate point are covered for the rising line f(x)=x.
example : ∃ path : (Unit × (Fin 2 → Bool)) → ℕ → ℝ → ℝ, ∃ c,
    ∀ i : Fin 2, ∀ h ∈ Set.Icc (0 : ℝ) 1, |(i.val : ℝ) + h - path c i h| ≤ 1 := by
  obtain ⟨path, _, _, _, _, cover⟩ := lipschitz_lattice_cover 2 1 (by norm_num) (fun _ : Unit => 0)
  obtain ⟨c, _, close⟩ := cover id (fun _ _ _ _ => le_rfl) ⟨(), by norm_num⟩
  exact ⟨path, c, by simpa using close⟩
