/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.OriginSymmetric
import Mathlib.Tactic.NormNum

open MetaMathlibExt
open scoped Pointwise

/-! Smoke tests for the shared origin-symmetry predicate and its negation API. -/

example : IsOriginSymmetric ({0} : Set ℤ) := by
  intro x
  simp

example : IsOriginSymmetric ({-1, 1} : Set ℤ) := by
  intro x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

example : ¬ IsOriginSymmetric ({1} : Set ℤ) := by
  intro h
  have hx := (h (1 : ℤ)).mp (by simp)
  norm_num at hx

example {E : Type*} [InvolutiveNeg E] (K : Set E) (h : IsOriginSymmetric K) :
    -K = K :=
  isOriginSymmetric_iff_neg_eq.mp h

example {E : Type*} [Neg E] (K : Set E) (h : IsOriginSymmetric K) (x : E) :
    -x ∈ K ↔ x ∈ K :=
  h.neg_mem_iff
