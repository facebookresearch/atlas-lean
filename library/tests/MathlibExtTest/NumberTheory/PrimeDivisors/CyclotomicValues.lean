/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeDivisors.CyclotomicValues

example :
    ((Finset.range 7).filter (fun a : ℕ ↦ (7 : ℤ) ∣ (Polynomial.cyclotomic 21 ℤ).eval a)).card = 2 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (Polynomial.card_residues_dvd_cyclotomic (p := 7) (d := 3) (by decide) 1).1
