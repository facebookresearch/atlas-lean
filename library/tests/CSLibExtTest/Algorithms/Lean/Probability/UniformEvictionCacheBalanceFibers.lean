/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.UniformEvictionCacheBalanceFibers
public meta import CSLibExt.Algorithms.Lean.Probability.UniformEvictionCacheBalanceFibers

open EvictBalance Finset
example (p : Bool → ℝ) (hp : ∀ i,0 < p i) : Balances 0 p (fun S => Finset.prod S p) := by
  apply (identify 0 (by decide) p hp (fun S => Finset.prod S p)).1.2; exact ⟨1,by simp⟩
