/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GeometricCounterReadout
import Mathlib.Tactic

open Finset InformationTheory

-- With two register states and geometric tail 1/2, saturation has minimum risk one;
-- no residue decoder can beat 16/9, despite both registers having the same size.
example : let G := fun s x d : ℝ => ∑' n : ℕ,(1-s)*s^n*(x+d*n)^2
    let M := fun f : ℕ → ℝ => ∑ i ∈ range 2,
      ((1-1/2)*(1/2)^i/(1-(1/2:ℝ)^2))*G ((1/2)^2) (i-f i) 2
    let S := fun f : ℕ → ℝ => (∑ i ∈ range 1,(1-1/2)*(1/2)^i*((i:ℝ)-f i)^2)+
      (1/2:ℝ)^1*G (1/2) ((1:ℕ)-f 1) 1
    IsLeast (Set.range S) 1 ∧ IsLeast (Set.range M) (16/9) := by
  intro G M S
  have h := geometric_counter_readout (1/2) (by norm_num) (by norm_num) 0
  have a := h.2.2.2.1; have b := h.2.2.1
  change IsLeast (Set.range S) ((1/2)^2/(1-1/2)^2) at a
  change IsLeast (Set.range M) ((2:ℕ)^2*(1/2:ℝ)^2/(1-(1/2)^2)^2) at b
  norm_num at a b; exact ⟨a,b⟩
