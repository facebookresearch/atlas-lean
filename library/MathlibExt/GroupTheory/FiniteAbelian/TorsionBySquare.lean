/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_AddCommGroup_nonempty_zmod_prod_addEquiv_torsionBy_of_card_torsionBy_eq_sq.lean`
and
`P2M/Sol/S_AddCommGroup_nonempty_zmod_prod_addEquiv_torsionBy_of_card_torsionBy_eq_sq.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; only the statement is retained here, with its name restated in Mathlib style.
-/

module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.GroupTheory.FiniteAbelian.TorsionByPow

@[expose] public section

namespace AddCommGroup

/-- If every divisor torsion subgroup of an abelian group `A` has square
cardinality `d ^ 2`, then the `n`-torsion subgroup is a square of `ZMod n`. -/
public theorem nonempty_zmod_prod_addEquiv_torsionBy_of_card_torsionBy_eq_sq
    {A : Type*} [AddCommGroup A] {n : ℕ} (hn : n ≠ 0)
    (hcard : ∀ d : ℕ, d ∣ n → Nat.card (Submodule.torsionBy ℤ A d) = d ^ 2) :
    Nonempty (ZMod n × ZMod n ≃+ Submodule.torsionBy ℤ A n) := by
  -- Apply the finite group theorem to A[n], since A itself need not be finite.
  let T := Submodule.torsionBy ℤ A n
  have : Finite T := Nat.finite_of_card_ne_zero ((hcard n dvd_rfl).trans_ne (pow_ne_zero 2 hn))
  -- For each divisor d of n, inclusion identifies A[n][d] with A[d].
  let e (d : ℕ) (hd : d ∣ n) : Submodule.torsionBy ℤ T d ≃+ Submodule.torsionBy ℤ A d := by
    have hle : Submodule.torsionBy ℤ A d ≤ T :=
      Submodule.torsionBy_le_torsionBy_of_dvd _ _ (Nat.cast_dvd_cast hd)
    have heq : Submodule.torsionBy ℤ T d = (Submodule.torsionBy ℤ A d).comap T.subtype := by
      ext x
      exact (Submodule.coe_eq_zero (x := (d : ℤ) • x)).symm
    exact ((LinearEquiv.ofEq _ _ heq).trans (Submodule.comapSubtypeEquivOfLe hle)).toAddEquiv
  obtain ⟨φ⟩ := nonempty_pi_zmod_addEquiv_torsionBy_of_card_torsionBy_eq_pow
    (H := T) (r := 2) (Nat.pos_of_ne_zero hn) fun d _ hd =>
      (Nat.card_congr (e d hd).toEquiv).trans (hcard d hd)
  exact ⟨((LinearEquiv.finTwoArrow (R := ℤ) (M := ZMod n)).symm.toAddEquiv.trans φ).trans
    (e n dvd_rfl)⟩

end AddCommGroup
