/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CyclicOffsetBlockVariance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (N : ℕ) (hn : 0 < N) (C : ℕ → ℕ) (mono : Monotone C) (step : ∀ i,C (i+1)-C i≤N)
    (l r k : ℕ) (le : l≤r) (exactBlock : C r-C l=k*N) :
    let X := fun i z => (C (i+1)+z)/N-(C i+z)/N
    (∑ z∈range N,(((∑ i∈Ico l r,X i z : ℕ):ℝ)-k)^2)/(N:ℝ)=0 := by
  intro X; obtain ⟨_,variance,_⟩ := (cyclic_offset_block_variance N hn C mono step).2 l r le
  have natEq : (C r-C l)/N=k := by rw [exactBlock,Nat.mul_div_cancel _ hn]
  have realEq : ((C r-C l:ℕ):ℝ)/N=k := by
    rw [exactBlock,Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn : 0<(N:ℝ)).ne']
  simpa only [realEq,natEq,sub_self,zero_mul] using variance
