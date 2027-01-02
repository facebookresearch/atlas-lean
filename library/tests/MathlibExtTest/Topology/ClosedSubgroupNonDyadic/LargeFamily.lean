/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ClosedSubgroupNonDyadic.LargeFamily

/-! # Testing the common target and simultaneous interpolation -/

open Set Cardinal TopologicalSpace ClosedSubgroupNonDyadic

/-- Two coordinates can distinguish elements even after one value is fixed to the identity. -/
example {G F : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group F]
    [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
    (hw : ∀ B : Set (Set G), IsTopologicalBasis B → ℵ₀ < #B)
    (hsep : ∀ x : G, x ≠ 1 → ∃ f : G →ₜ* F, f x ≠ 1)
    (hcnt : {D : Subgroup F | IsClosed (D : Set F) ∧ D ≠ ⊤}.Countable)
    (hfin : ∀ D : Subgroup F, IsClosed (D : Set F) → D ≠ ⊤ → (D : Set F).Finite) :
    ∃ f g : G →ₜ* F, ∃ x, f x = 1 ∧ g x ≠ 1 := by
  obtain ⟨_, D, hD, π, hπ⟩ := exists_interpolating_family (I := ℕ) (fun _ => F)
    le_rfl mk_le_aleph0 hw (fun x hx => ⟨0, hsep x hx⟩) (fun _ => hcnt) (fun _ => hfin)
  obtain ⟨d, hd⟩ := exists_ne (1 : D)
  obtain ⟨x, hx⟩ := hπ fun i => if i = 0 then 1 else d
  refine ⟨π 0, π 1, x, by simpa using hx 0, ?_⟩
  rw [hx 1, ite_eq_right one_ne_zero]
  exact fun h => hd (Subtype.ext h)
