/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeNoiseSupportEndpoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (p q : BoolCube n → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (mp : (𝔼 x,p x)=1) (mq : (𝔼 x,q x)=1) (ph : ∃ z,p z=0) (qh : ∃ z,q z=0)
    (r s : ℝ) (hr : r∈Set.Ioc (0:ℝ) 1) (hs : s∈Set.Ioc (0:ℝ) 1)
    (same : boolNoiseOp s q=boolNoiseOp r p) : s=r ∧ q=p := by
  obtain ⟨_,ident,unique⟩ := cube_noise_support_endpoint p hp mp ph r hr s hs
  have fit := And.intro hq (And.intro mq same)
  have e := unique.mp ⟨q,fit,qh⟩
  exact ⟨e,by simpa [e,hr.1.ne'] using (ident q fit).1⟩
