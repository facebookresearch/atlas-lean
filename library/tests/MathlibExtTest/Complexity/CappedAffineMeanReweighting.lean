/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CappedAffineMeanReweighting
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (z p : I → ℝ) (m : ℝ) (pp : ∀ i,0<p i)
    (unit : ∑ i,p i=1) (rise : (∑ i,p i*z i)<m) (above : ∃ i,m<z i) :
    ∃ q : I → ℝ, (∑ i,q i*z i)=m ∧ ∀ b : I → ℝ,
      (∀ i,0≤b i) → (∑ i,b i)=1 → (∑ i,b i*z i)=m → b≠q →
      (∑ i,(q i)^2/p i)<∑ i,(b i)^2/p i := by
  obtain ⟨t,_,fit,_,best⟩ := capped_affine_mean_reweighting z p m pp unit rise above
  refine ⟨_,fit.2.2,?_⟩; intro b nn one mean ne
  have h := (best b ⟨nn,one,mean⟩).2; exact h.1.lt_of_ne (fun eq => ne (h.2.mp eq))
