/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.FrickeNewSubspace

/-! Tests for `MathlibExt.NumberTheory.ModularForms.FrickeNewSubspace`. -/

open CongruenceSubgroup

namespace MathlibExtTest.FrickeNewSubspace

-- `W_N` commutes with `T_ℓ`, `ℓ ∤ N`, in every weight `k`.
example {N ℓ : ℕ} [NeZero N] {k : ℤ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N)
    (f : CuspForm (Gamma0 N) k) :
    CuspForm.fricke N k (CuspForm.heckeTLin k hℓ hℓN f) =
      CuspForm.heckeTLin k hℓ hℓN (CuspForm.fricke N k f) :=
  CuspForm.fricke_heckeTLin_any_weight k hℓ hℓN f

-- In weight two, `W_N` preserves the Petersson norm.
example {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    CuspForm.petersson (CuspForm.fricke N 2 f) (CuspForm.fricke N 2 f) = CuspForm.petersson f f :=
  CuspForm.petersson_fricke_fricke f f

-- `W_N` and `T_ℓ` keep a new form new.
example {N ℓ : ℕ} [NeZero N] (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) {f : CuspForm (Gamma0 N) 2}
    (hf : f ∈ CuspForm.newSubmoduleGamma0 N 2) :
    CuspForm.heckeTLin 2 hℓ hℓN (CuspForm.fricke N 2 f) ∈ CuspForm.newSubmoduleGamma0 N 2 :=
  CuspForm.heckeTLin_mem_newSubmoduleGamma0 hℓ hℓN (CuspForm.fricke_mem_newSubmoduleGamma0 hf)

-- `W_N` keeps an old form old, in every weight.
example {N : ℕ} [NeZero N] {k : ℤ} {f : CuspForm (Gamma0 N) k}
    (hf : f ∈ CuspForm.oldSubmoduleGamma0 N k) :
    CuspForm.fricke N k f ∈ CuspForm.oldSubmoduleGamma0 N k :=
  CuspForm.fricke_mem_oldSubmoduleGamma0 hf

end MathlibExtTest.FrickeNewSubspace
