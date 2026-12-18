/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerTransport

@[expose] public section

open ModularForm

/-- `f ∣ diag(N, 1)⁻¹`, transported to `Γ(N)` and back to level `N`, is `f`. -/
example {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    ⇑(CuspForm.ofGammaNUpper (NeZero.ne N) (CuspForm.toGammaN f) fun _ hγ =>
      CuspForm.coe_toGammaN f ▸ CuspForm.slash_heckeDiagMatrix_inv_slash_of_dvd f hγ) = ⇑f := by
  rw [CuspForm.coe_ofGammaNUpper, CuspForm.coe_toGammaN, ← SlashAction.slash_mul,
    inv_mul_cancel, SlashAction.slash_one]

/-- For `N = 12` and `p = 3`, `CuspForm.upperUnipotentZMod N p` is the matrix `!![1, 4; 0, 1]`. -/
example : (CuspForm.upperUnipotentZMod 12 3 : Matrix (Fin 2) (Fin 2) (ZMod 12)) =
    !![1, 4; 0, 1] := by
  rw [CuspForm.coe_upperUnipotentZMod, show ((12 / 3 : ℕ) : ZMod 12) = 4 from rfl]

/-- `!![1, 6; 0, 1]` has order `2` in `SL(2, ZMod 12)`. -/
example : orderOf (CuspForm.upperUnipotentZMod 12 2) = 2 :=
  CuspForm.orderOf_upperUnipotentZMod Nat.prime_two ⟨6, rfl⟩

/-- `!![1, 4; 0, 1]` has order `3` in `SL(2, ZMod 12)`. -/
example : orderOf (CuspForm.upperUnipotentZMod 12 3) = 3 :=
  CuspForm.orderOf_upperUnipotentZMod Nat.prime_three ⟨4, rfl⟩
