/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CountVarianceMemoryMixture
import Mathlib.Tactic

open Finset InformationTheory

-- When v=1/4, count variances 3/4 and 17/12 imply correlation 1/2 and
-- common-effect probability 1/3, independently of longer panels.
example (r w : ℝ) (hr : r∈Set.Ioo (0:ℝ) 1) (hw : w∈Set.Icc (0:ℝ) 1) :
    let c := fun j : ℕ => if j=0 then (1/4:ℝ) else (1/4)*(w*r+(1-w)*r^j)
    let V := fun n : ℕ => ∑ i ∈ range n,∑ j ∈ range n,c (Nat.dist i j)
    V 2=3/4 → V 3=17/12 → r=1/2 ∧ w=1/3 := by
  intro c V a b
  have h := ((count_variance_memory_mixture (1/4) (by norm_num) (3/4) (17/12)).2.1
    r hr w hw).mp ⟨a,b⟩
  norm_num at h; exact h
