/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AllowedDictatorTest

open BooleanCube Finset
open scoped BigOperators

-- A singleton allowed set forces the recovered coordinate to be the specified one.
example {n : ℕ} (i : Fin n) (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    let z := fun j : Fin n => decide (j ∉ ({i} : Finset (Fin n)))
    let pickFail := 𝔼 r : Fin n → Bool × Bool × Bool,
      let x := fun j => (r j).1
      let y := fun j => (r j).2.1
      if f (fun j => if (r j).2.2 then x j else y j) ≠ f x ∧
        f (fun j => if (r j).2.2 then x j else y j) ≠ f y then (1:ℝ) else 0
    let mask := 𝔼 x, if f x*f (cubeMul x z) ≠ -1 then (1:ℝ) else 0
    (1-blrAcceptProb f+pickFail+mask)/3 ≤ 0 → boolDist f (fun x => cubeVal (x i)) ≤ 0 := by
  intro z pickFail mask ok
  obtain ⟨j,h,le⟩ := (allowed_dictator_test {i} f hf).2 0 (by simp) (by change (1-blrAcceptProb f+pickFail+mask)/3 ≤ 0/100; simpa only [zero_div] using ok)
  simpa [mem_singleton.mp h] using le
