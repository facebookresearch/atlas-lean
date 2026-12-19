/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosMoserFirstCongruence

open MetaMathlibExt Finset

example : ∀ p : ℕ, p.Prime → p ∣ 6 → p - 1 ∣ 2 ∧ p ∣ 6 / p + 1 :=
  (erdos_moser_first_reduction (k := 6) (n := 2) (by decide) (by decide)).mp (by decide)

example : (∑ j ∈ range 2, (j+1)^1) = 3^1 :=
  (erdos_moser_odd_exponent_iff (m := 3) (n := 1) (by decide) (by decide)).mpr ⟨rfl,rfl⟩

-- Rule out a proposed even-exponent endpoint without evaluating the power sum.
example {n : ℕ} (hn : 0 < n) (he : Even n) : (∑ j ∈ range 8, (j+1)^n) ≠ 9^n := by
  intro h
  have H := erdos_moser_even_endpoint_mod_four (m := 9) (by decide) hn he h
  exact (by decide : ¬ ((9 : ℕ) % 4 = 3)) H
