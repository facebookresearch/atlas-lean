/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SixthMomentContractionCriterion
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (x w : Fin 3 → ℝ) (h : ∑ i, w i=1) (z : ∑ i,w i*x i=0) (v : ∑ i,w i*x i^2=1)
    (bound : ∀ a b : ℝ,(∑ i,w i*(a+b*x i)^6)≤(a^2+5*b^2)^3) : ∑ i,w i*x i^3=0 :=
  ((sixth_moment_contraction_criterion w x h z v).mp bound).1
