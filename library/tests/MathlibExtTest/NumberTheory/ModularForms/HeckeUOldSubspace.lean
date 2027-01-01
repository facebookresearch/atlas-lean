/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.HeckeUOldSubspace

/-! Tests for `MathlibExt.NumberTheory.ModularForms.HeckeUOldSubspace`. -/

open CongruenceSubgroup

namespace MathlibExtTest.HeckeUOldSubspace

-- `U_p`, `p ∣ N` prime, keeps an old form old.
example {N p : ℕ} [NeZero N] {k : ℤ} (hp : p.Prime) (hpN : p ∣ N)
    {f : CuspForm (Gamma0 N) k} (hf : f ∈ CuspForm.oldSubmoduleGamma0 N k) :
    CuspForm.heckeULin k hpN f ∈ CuspForm.oldSubmoduleGamma0 N k :=
  CuspForm.heckeULin_mem_oldSubmoduleGamma0 hp hpN hf

-- In particular `U_p` maps the forms `p ^ (k - 1) g(pz)`, `g` of level `N / p`, into the old
-- subspace.
example {N p : ℕ} [NeZero N] {k : ℤ} (hp : p.Prime) (hpN : p ∣ N)
    (g : CuspForm (Gamma0 (N / p)) k) :
    CuspForm.heckeULin k hpN (CuspForm.rescaleLin (dvd_of_eq (Nat.mul_div_cancel' hpN)) k g) ∈
      CuspForm.oldSubmoduleGamma0 N k :=
  CuspForm.heckeULin_mem_oldSubmoduleGamma0 hp hpN
    (CuspForm.rescaleLin_mem_oldSubmoduleGamma0 _
      (Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne N)) hp.one_lt).ne g)

end MathlibExtTest.HeckeUOldSubspace
