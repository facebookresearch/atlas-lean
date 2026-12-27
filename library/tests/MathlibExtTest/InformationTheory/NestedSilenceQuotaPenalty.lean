/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NestedSilenceQuotaPenalty
import Mathlib.Tactic

open InformationTheory Set

-- At masses (3/10,3/10,2/5) and values (0,1,4), nesting costs at least eight times as much.
example : let loss:=fun u v c : ℝ=>(u*v+u*c*4^2+v*c*(4-1)^2)/(u+v+c)
    loss (3/10) (3/10) 0=3/20 ∧ ∀ u v : ℝ,u∈Icc (0:ℝ) (3/10) →
      v∈Icc (0:ℝ) (3/10) → u+v+2/5=3/5 → 8*loss (3/10) (3/10) 0≤loss u v (2/5) := by
  intro loss; have law:=nested_silence_quota_penalty (3/10) 4 (by constructor <;> norm_num)
    (by norm_num)
  have base : loss (3/10) (3/10) 0=3/20 := by convert law.2.2.1 using 1; norm_num
  refine ⟨base,?_⟩; intro u v hu hv s
  have opt:=law.2.2.2.2.2 u v (2/5) ⟨hu,hv,by norm_num,by linarith⟩
  have le:=(opt.2.2 (by norm_num)).1; rw [base]; convert le using 1; norm_num
