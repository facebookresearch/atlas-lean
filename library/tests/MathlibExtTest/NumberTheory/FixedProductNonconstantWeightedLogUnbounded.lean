/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FixedProductNonconstantWeightedLogUnbounded

import Mathlib.Tactic.NormNum

open MetaMathlibExt Real

example (w : Fin 2 → ℝ) (hw : w 0 ≠ w 1) : ∃ d : Fin 2 → ℝ, (∏ k, d k) = 1 ∧
    10 < |∑ k, w k * log (d k)| := by
  obtain ⟨d,_,p,s,_⟩ := fixed_product_nonconstant_weighted_log_unbounded w 0 1 hw 1 10
    (by norm_num) (by norm_num)
  exact ⟨d,p,s⟩
