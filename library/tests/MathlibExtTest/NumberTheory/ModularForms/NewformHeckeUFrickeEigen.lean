/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.NewformHeckeUFrickeEigen

/-! Tests for `MathlibExt.NumberTheory.ModularForms.NewformHeckeUFrickeEigen`. -/

open CongruenceSubgroup ModularFormClass

namespace MathlibExtTest.NewformHeckeUFrickeEigen

-- `U_p f = a_p f` for a normalized newform `f` and a prime `p ∣ N`.
example {N p : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : f.IsGamma0Newform)
    (hp : p.Prime) (hpN : p ∣ N) : CuspForm.heckeULin 2 hpN f = qCoeff ⇑f p • f :=
  hf.heckeULin_eq_smul hp hpN

-- A normalized newform is a normalized eigenform.
example {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : f.IsGamma0Newform) :
    f.IsNormalizedEigenform :=
  hf.isNormalizedEigenform

-- The `U_p`-eigenvalue, from the documented statement.
example {N p : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : f.IsGamma0Newform)
    (hp : p.Prime) (hpN : p ∣ N) : CuspForm.heckeULin 2 hpN f = qCoeff ⇑f p • f :=
  hf.heckeULin_eq_and_isNormalizedEigenform.1 p hp hpN

-- The normalized eigenform, from the documented statement.
example {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : f.IsGamma0Newform) :
    f.IsNormalizedEigenform :=
  hf.heckeULin_eq_and_isNormalizedEigenform.2

end MathlibExtTest.NewformHeckeUFrickeEigen
