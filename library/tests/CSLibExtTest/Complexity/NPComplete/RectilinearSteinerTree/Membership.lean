/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Membership

open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree

-- A single polynomial-time verifier rejects every bounded certificate for every no input.
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    IsPolyTime v ∧ ∀ x : List Bool, rectilinearSteinerTreeDec x = false →
      ∀ w : List Bool, w.length ≤ p.eval x.length → v (x, w) = false := by
  obtain ⟨p, v, hv, h⟩ := rectilinearSteinerTree_mem_NP
  refine ⟨p, v, hv, fun x hx w hw ↦ ?_⟩
  cases he : v (x, w) with
  | false => rfl
  | true =>
    have := (h x).mpr ⟨w, hw, he⟩
    simp [hx] at this
