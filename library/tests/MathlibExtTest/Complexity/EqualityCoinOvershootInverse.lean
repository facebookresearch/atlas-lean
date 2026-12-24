/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EqualityCoinOvershootInverse
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate independent ticket jumps of sizes one and two, stopping
-- strictly above the cap. Complementary one-jump masses yield the
-- same entire cap-one law and the same next zero bin but differ at one.
example :
    let weight := fun (p : ℕ) (b : Bool) => if b then p else 4-p
    let jump := fun b : Bool => if b then 1 else (2:ℕ)
    let read := fun p cap d => ∑ i,∑ j,∑ k,weight p i*weight p j*weight p k*
      (let a := jump i; let b := a+jump j; let c := b+jump k
       if (if cap<a then a else if cap<b then b else c)=cap+d then 1 else 0)
    (∀ d : Fin 3,read 1 1 d.val=read 3 1 d.val) ∧ read 1 2 0=read 3 2 0 ∧
      read 1 2 1≠read 3 2 1 := by
  intro weight jump read; refine ⟨?_,by decide⟩; intro d; fin_cases d <;> decide
