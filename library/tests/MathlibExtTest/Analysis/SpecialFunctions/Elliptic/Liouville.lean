/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.Elliptic.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Regression checks for pole-free elliptic functions

The zero function and the nonzero constant $2$ both have no poles, with
respective meromorphic orders $\top$ and $0$. A separate punctured-germ
calculation distinguishes the conclusion from pointwise equality.
-/

open Filter
open scoped Topology

namespace MathlibExtTest.Analysis.SpecialFunctions.Elliptic.Liouville

open MathlibExt.Analysis.SpecialFunctions.Elliptic.Liouville

example (L : PeriodPair) (z : ℂ) :
    L.IsEllipticFunction (fun _ ↦ (2 : ℂ)) ∧
      meromorphicOrderAt (fun _ ↦ (2 : ℂ)) z = 0 ∧
      toMeromorphicNFOn (fun _ : ℂ ↦ (2 : ℂ)) Set.univ = (fun _ ↦ 2) := by
  refine ⟨PeriodPair.IsEllipticFunction.const L 2, ?_, ?_⟩
  · rw [meromorphicOrderAt_const]
    norm_num
  · exact toMeromorphicNFOn_eq_self.mpr analyticOnNhd_const.meromorphicNFOn

example (z : ℂ) : meromorphicOrderAt (fun _ ↦ (0 : ℂ)) z = ⊤ := by
  rw [meromorphicOrderAt_const]
  simp

-- Changing the centre value does not change the punctured germ there.
example :
    let f := fun z : ℂ ↦ if z = 0 then (1 : ℂ) else 2
    (f =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ (2 : ℂ)) ∧ f 0 ≠ 2 := by
  classical
  dsimp only
  constructor
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)] with z hz
    have hz' : z ≠ 0 := hz
    simp [hz']
  · norm_num

example (L : PeriodPair) : ∃ c : ℂ, ∀ z : ℂ, (fun _ ↦ (2 : ℂ)) =ᶠ[𝓝[≠] z] fun _ ↦ c := by
  apply exists_eventuallyEq_const_of_nonneg_order L _ (PeriodPair.IsEllipticFunction.const L 2)
  intro z
  rw [meromorphicOrderAt_const]
  norm_num

end MathlibExtTest.Analysis.SpecialFunctions.Elliptic.Liouville
