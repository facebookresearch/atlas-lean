/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityConstrainedHammingMedian
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (hn : 0 < n) (p : BoolCube n → ℝ) (hp : ∀ x,0≤p x) (unit : (∑ x,p x)=1)
    (w : Fin n → ℝ) (cost : ∀ i,0≤w i) (e : Bool) (j : Fin n) (free : w j=0) :
    let z := fun i => decide (0≤∑ x,p x*cubeVal (x i))
    let R := fun y : BoolCube n => ∑ x,p x*(∑ i,if y i=x i then 0 else w i)
    ∃ y : BoolCube n, cubeChi n univ y=cubeVal e ∧ R y=R z := by
  intro z R; obtain ⟨_,_,i,mi,opt⟩ := parity_constrained_hamming_median hn p hp unit w cost e
  obtain ⟨y,parity,val⟩ := opt.1; refine ⟨y,parity,?_⟩
  have bound := mi j; dsimp only at bound; rw [free,zero_mul] at bound
  have zero := le_antisymm bound (mul_nonneg (cost i) (abs_nonneg _))
  simpa only [zero,ite_self,add_zero] using val
