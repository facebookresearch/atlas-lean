/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.LiouvilleArnoldLiouvilleArnold

/-! # Consequences of the Liouville–Arnold theorem -/

open MathlibExt.Geometry.LiouvilleArnoldWanted.Geometry.LiouvilleArnold
open Set

example (F : Fin 1 → E 1 → ℝ) (U : Set (E 1)) (hU : IsOpen U)
    (hF : IsLiouvilleIntegrable F U) (c : Fin 1 → ℝ) (hsub : levelSet F c ⊆ U)
    (hc : IsCompact (levelSet F c)) (hconn : IsConnected (levelSet F c)) :
    Nonempty (levelSet F c ≃ₜ AddCircle (1 : ℝ)) := by
  obtain ⟨e⟩ := liouville_arnold F U hU hF c hsub hc hconn
  exact ⟨e.trans (Homeomorph.piUnique fun _ ↦ AddCircle (1 : ℝ))⟩

example {n : ℕ} (F : Fin n → E n → ℝ) (U : Set (E n)) (hU : IsOpen U)
    (hF : IsLiouvilleIntegrable F U) (c : Fin n → ℝ) (hsub : levelSet F c ⊆ U)
    (hc : IsCompact (levelSet F c)) (hconn : IsConnected (levelSet F c)) :
    IsPathConnected (levelSet F c) := by
  obtain ⟨e⟩ := liouville_arnold F U hU hF c hsub hc hconn
  exact isPathConnected_iff_pathConnectedSpace.mpr e.symm.pathConnectedSpace
