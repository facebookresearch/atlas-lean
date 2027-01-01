/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.ProgressionMass

open Finset Filter MathlibExt.NumberTheory.PrimeClosure
open scoped Topology

example : Tendsto (fun N : ℕ => (∑ n ∈ range N, primeWeight 2 1 n) / N)
    atTop (𝓝 1) :=
  (show Reduced 2 1 from ⟨by decide, by decide, by decide⟩).mass

example : Tendsto (fun N : ℕ =>
    (∑ n ∈ range N with ((n : ℕ) : ZMod 3) = 1, primeWeight 2 1 n) / N)
    atTop (𝓝 0) := by
  have h : ¬IsUnit ((↑(2 : ℕ) : ZMod 3) * 1 + ↑(1 : ℕ)) := by
    rw [show (↑(2 : ℕ) : ZMod 3) * 1 + ↑(1 : ℕ) = 0 by decide]
    exact not_isUnit_zero
  simpa only [residueMass, ite_eq_right h] using
    (show Reduced 2 1 from ⟨by decide, by decide, by decide⟩).mass_class (1 : ZMod 3)
