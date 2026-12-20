/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.SmoothFoldLocalTest

open LocalTestWanted Finset
open scoped BigOperators

open BooleanCube

example {n q : ℕ} {R : Type*} (T : LocalTest (BoolCube n) Bool R (Fin q)) (r : R) (j : Fin n)
    (h : T.decision r (fun i => T.query (r,i) j) = true) :
    1 ≤ 𝔼 s : Fin q → Bool × Unit, if T.decision r (fun i =>
      cubeMul (fun t => T.query (r,i) t == (s i).1) (fun _ => true) j == (s i).1)
      then (1:ℝ) else 0 := by
  simpa using (smooth_fold_local_test T (fun (_ : Unit) (_ : Fin n) => true) r).2 j h
