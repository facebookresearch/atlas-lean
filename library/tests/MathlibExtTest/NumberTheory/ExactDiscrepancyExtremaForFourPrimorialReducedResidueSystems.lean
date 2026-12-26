/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ExactDiscrepancyExtremaForFourPrimorialReducedResidueSystems

import Mathlib

open Finset MetaMathlibExt

example (t : ℕ) :
    let w : ℕ := 30030
    let c (s : ℕ) := ((range s).filter (fun j ↦ Nat.gcd (j + 1) w = 1)).card
    let e (s : ℕ) : ℤ := (w : ℤ) * c s - (w.totient : ℤ) * s
    e (w + t) = e t :=
  (exact_discrepancy_extrema_for_four_primorial_reduced_residue_systems 3).1 t
