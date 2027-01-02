/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CausalDriftTaperSupport
import Mathlib.Tactic

open Finset InformationTheory

-- With drift penalty one half, the unique optimum ignores every observation
-- beyond lags 0, 1, 2, even when six readings are available.
example (w : ℕ → ℝ) (hw : ∀ i<6, 0≤w i) (norm : (∑ i ∈ range 6, w i)=1) :
    let W := fun i : ℕ => if i<3 then (7/12:ℝ)-(i:ℝ)/4 else 0
    let R := fun v : ℕ → ℝ => (∑ i ∈ range 6,(v i)^2)+(1/2)*(∑ i ∈ range 6,(i:ℝ)*v i)^2
    R w=R W → w 5=0 := by
  intro W R e
  have h := (causal_drift_taper_support 3 6 (by decide) (by decide) (1/2)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2 w hw norm
  have same := h.2.mp (by convert e using 1; norm_num [W,R]; ring_nf)
  simpa using same 5 (by decide)
