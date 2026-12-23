/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Rearrangement.BreakpointSeries

/-! # Tests for circular genome profiles and the breakpoint coefficient equation -/

open Cslib.Bioinformatics.Rearrangement.BreakpointSeries

example : (profile (reference 0)).sum = 0 := profile_sum _

example : (profile (reference 1)).sum = 1 := profile_sum _

example (n : ℕ) (v : Fin n × Bool) : ∃! w, (reference n).val.Adj v w := by
  obtain ⟨w, hw⟩ := (reference n).property.2 v
  exact ⟨w, hw, fun u hu => (reference n).property.1 v u w hu hw⟩

example (co : Bool) : Set.Subsingleton {f : ℕ → Coeff | Solves co f} :=
  fun _ hf _ hg => Solves.unique hf hg
