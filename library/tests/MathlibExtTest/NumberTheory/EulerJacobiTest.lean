/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.EulerJacobiTest

open Finset NumberTheory.EulerJacobi

#guard ((Ico 1 17).filter (fun a ↦ accepts 17 a)).card = 16
#guard !(accepts 15 5) && !(accepts 15 2) && accepts 15 14
#guard ((Ico 1 9).filter (fun a ↦ accepts 9 a)) = {1, 8}
#guard ((Ico 1 45).filter (fun a ↦ accepts 45 a)) = {1, 19, 26, 44}
-- A Fermat pseudoprime to base two can nevertheless fail the Jacobi comparison.
#guard (2 : ZMod 341) ^ 340 = 1 && !(accepts 341 2)
-- One base can miss the Carmichael number 561, but most units detect it.
#guard accepts 561 2
#guard ((Ico 1 561).filter (fun a ↦ accepts 561 a)).card = 80

example (a : ℕ) (h : 0 < a) (h' : a < 17) : accepts 17 a :=
  accepts_prime (by decide) h h'

example (k : ℕ) : let good := (Ico 1 45).filter (fun a ↦ accepts 45 a)
    2 ^ k * Fintype.card (Fin k → ↥good) ≤ 44 ^ k :=
  repeated_bound (n := 45) (by decide) (by decide) (by decide) k
