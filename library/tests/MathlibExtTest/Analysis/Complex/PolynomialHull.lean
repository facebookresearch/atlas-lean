/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.PolynomialHull

open WantedExt.Analysis.PolynomialHullWanted

example : (polynomialHull ∅ isCompact_empty).val = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  have h := ((polynomialHull ∅ isCompact_empty).property z).mp hz 1
  simp at h

example (z : ℂ) : z ∈ (polynomialHull {z} isCompact_singleton).val := by
  apply ((polynomialHull {z} isCompact_singleton).property z).mpr
  intro P
  simp
