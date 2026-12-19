/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.CoprimeRepresentationCount

/-!
# The coprime representation numbers of a positive definite form: API checks
-/

@[expose] public section

open MetaMathlibExt

example : binaryFormValue (1, 1, 2) 1 1 = 4 := by decide

/-- For `x² + y²` at `s = 2`. -/
example : LSeriesSummable (fun n => ((Nat.card {p : ℤ × ℤ //
    0 < p.2 ∧ IsCoprime p.1 p.2 ∧ binaryFormValue (1, 0, 1) p.1 p.2 = n} : ℝ) : ℂ)) 2 :=
  (zeta_mul_LSeries_coprimeRepresentationCount (q := (1, 0, 1)) (by norm_num) (by norm_num)
    (by norm_num)).1

#check @zeta_mul_LSeries_coprimeRepresentationCount
