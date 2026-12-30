/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RingImbalanceCongestion
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (b : ℕ → ℝ) (bal : (∑ j ∈ range 2, b j) = 0) (pos : 0 < b 0) :
    ¬∃ f : ℕ → ℝ, f 2=f 0 ∧ (∀ j≤1,f (j+1)-f j=b j) ∧
      ∀ i : Fin 2,-(0:ℝ)*1≤f i.val ∧ f i.val≤(0:ℝ)*1 := by
  intro ok
  obtain ⟨_,feas,_⟩ := ring_imbalance_congestion 1 b bal (fun _ => 1) (fun _ => 1)
    (by simp) (by simp)
  have z := (feas 0).mp ok
  let P := fun t => ∑ j∈range t,b j
  let price := fun ij : Fin 2 × Fin 2 => (P ij.1.val-P ij.2.val)/(1+1:ℝ)
  have le := le_sup' price (mem_univ ((1:Fin 2),(0:Fin 2)))
  change univ.sup' univ_nonempty price≤0 at z
  have neg := le.trans z; norm_num [price,P] at neg; linarith only [pos,neg]
