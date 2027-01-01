/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.RegularSequenceBase
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Passing to a smaller base

For the integer sequence `n ↦ n`, all the sequences in the base-four kernel are affine, and the
constant one is the difference of two of them. The base-four kernel itself is not finite.
-/

namespace MetaMathlibExt

example {k : ℕ} (hk : 2 ≤ k) (c : ℤ) : IsKRegularSequence k (fun _ => c) :=
  IsKRegularSequenceOver.of_pow (k := k) (r := 1) (isKRegularSequence_const (by simpa) c)

example : IsKRegularSequence 2 (fun n => (n : ℤ)) := by
  let f : ℕ → ℤ := fun n => n
  let u : ℕ → ℤ := fun _ => 1
  have he : Submodule.span ℤ (kKernel 4 f) = Submodule.span ℤ ({f, u} : Set (ℕ → ℤ)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨e, j, _, rfl⟩
      have h : (fun n => f (4 ^ e * n + j)) = (4 ^ e : ℤ) • f + (j : ℤ) • u := by
        ext n
        simp [f, u]
      rw [h]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · apply Submodule.span_le.mpr
      rintro _ (rfl | h)
      · exact Submodule.subset_span (chr_self_mem_kernel _)
      · obtain rfl := Set.mem_singleton_iff.mp h
        have he : u = (fun n => f (4 ^ 1 * n + 1)) - (fun n => f (4 ^ 1 * n + 0)) := by
          ext n
          simp [f, u]
        rw [he]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨1, 1, by decide, rfl⟩)
          (Submodule.subset_span ⟨1, 0, by decide, rfl⟩)
  apply IsKRegularSequenceOver.of_pow (k := 2) (r := 2)
  refine ⟨by decide, ?_⟩
  change (Submodule.span ℤ (kKernel 4 f)).FG
  rw [he]
  exact Submodule.fg_span ((Set.finite_singleton u).insert f)

end MetaMathlibExt
