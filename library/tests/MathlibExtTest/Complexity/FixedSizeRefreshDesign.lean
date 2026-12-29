/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FixedSizeRefreshDesign
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n r : ℕ} (hr : r ≤ n) (p : Finset (Fin n) → ℝ) :
    let B := (univ : Finset (Fin n)).powersetCard r
    let loss := fun (w : Finset (Fin n) → ℝ) =>
      𝔼 x : BoolCube n,((∑ U∈B,w U*∏ i∈U,(1+cubeVal (x i)))-1)^2
    (∀ U∈B,0≤p U) → (∑ U∈B,p U)=1 → (∃ U∈B,p U≠((B.card:ℝ))⁻¹) →
      loss (fun _ => ((B.card:ℝ))⁻¹)<loss p := by
  intro B loss pos one bad; obtain ⟨_,gap,_,crit⟩ := fixed_size_refresh_design hr p pos one
  obtain ⟨U,h,ne⟩ := bad
  apply lt_of_le_of_ne _ (fun e => ne (crit.mp e.symm U h)); rw [gap]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
