/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.DenseProperSubspace

open Submodule

-- Real `ℓ²`: a proper subspace whose orthogonal complement is trivial.
example : ∃ M : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2), M ≠ ⊤ ∧ Mᗮ = ⊥ :=
  DenseProperSubspace.exists_ne_top_orthogonal_eq_bot ℝ

-- Complex `ℓ²`: such a subspace is not closed, since its double complement is everything.
example : ∃ M : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2), Mᗮᗮ = ⊤ ∧ M ≠ ⊤ := by
  obtain ⟨M, hM, hperp⟩ := DenseProperSubspace.exists_ne_top_orthogonal_eq_bot ℂ
  exact ⟨M, by rw [hperp, bot_orthogonal_eq_top], hM⟩

-- The double complement identity fails over both fields.
example : (∃ M : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2), Mᗮᗮ ≠ M) ∧
    ∃ M : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2), Mᗮᗮ ≠ M :=
  ⟨DenseProperSubspace.exists_orthogonal_orthogonal_ne ℝ,
    DenseProperSubspace.exists_orthogonal_orthogonal_ne ℂ⟩
