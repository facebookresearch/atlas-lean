/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.TraceFrickeHeckeU

/-! Tests for `MathlibExt.NumberTheory.ModularForms.TraceFrickeHeckeU`. -/

open CongruenceSubgroup ModularForm Matrix

namespace MathlibExtTest.TraceFrickeHeckeU

-- For a prime `p`, `M > 0` with `p ∣ M` and `N = pM`: the Fricke-conjugated trace is `U_p`.
example {p M N : ℕ} [NeZero N] [NeZero M] (hp : p.Prime) (hNM : N = p * M) (hpM : p ∣ M)
    (f : CuspForm (Gamma0 N) 2) :
    ⇑(CuspForm.trace (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 M))
        (CuspForm.fricke N 2 f)) ∣[(2 : ℤ)] frickeGL M =
      ⇑(CuspForm.heckeULin 2 (Dvd.intro M hNM.symm) f) :=
  CuspForm.trace_fricke_slash_frickeGL_of_sq_dvd hp hNM hpM f

-- For a prime `p`, `M > 0` with `p ∤ M` and `N = pM`, with an Atkin–Lehner datum: it is `U_p` plus
-- the Atkin–Lehner slash.
example {p N : ℕ} [NeZero N] (hp : p.Prime) (W : AtkinLehnerDatum N p) [NeZero W.R]
    (f : CuspForm (Gamma0 N) 2) :
    ⇑(CuspForm.trace (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 W.R))
        (CuspForm.fricke N 2 f)) ∣[(2 : ℤ)] frickeGL W.R =
      ⇑(CuspForm.heckeULin 2 (Dvd.intro W.R W.hM.symm) f) + alSlash W 2 ⇑f :=
  CuspForm.trace_fricke_slash_frickeGL_of_atkinLehnerDatum hp W f

end MathlibExtTest.TraceFrickeHeckeU
