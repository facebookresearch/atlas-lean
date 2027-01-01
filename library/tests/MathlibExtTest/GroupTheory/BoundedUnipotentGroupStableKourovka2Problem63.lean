/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BoundedUnipotentGroupStableKourovka2Problem63
import Mathlib.GroupTheory.Finiteness

open MathlibExt.GroupTheory.BoundedUnipotentGroupStableKourovka2Problem63Wanted
open MathlibExt.GroupTheory.StableSeriesShared

variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

-- Use a finitely generated subgroup without specifying a generating set.
example {G H : Subgroup (V ≃ₗ[K] V)} (m : ℕ) (hG : ∀ g ∈ G, ((g : V →ₗ[K] V) - 1) ^ m = 0)
    (hH : H.FG) (hle : H ≤ G) : HasStableSeries (H : Set (V ≃ₗ[K] V)) := by
  obtain ⟨s, rfl, hs⟩ := (Subgroup.fg_iff H).mp hH
  have h : (hs.toFinset : Set (V ≃ₗ[K] V)) ⊆ G := by
    rw [hs.coe_toFinset]
    exact (Subgroup.closure_le G).mp hle
  simpa only [hs.coe_toFinset] using
    boundedUnipotentGroupLocallyFinitelyStable_holds K V G m hG hs.toFinset h

-- The empty generating set gives the identity subgroup, with uniform bound one.
example : HasStableSeries ((⊥ : Subgroup (V ≃ₗ[K] V)) : Set (V ≃ₗ[K] V)) := by
  simpa only [Finset.coe_empty, Subgroup.closure_empty] using
    boundedUnipotentGroupLocallyFinitelyStable_holds K V ⊥ 1 (by simp [Module.End.one_eq_id]) ∅
      (by simp)
