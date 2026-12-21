/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.MultiplicityOneGamma0

/-! Tests for `MathlibExt.NumberTheory.ModularForms.MultiplicityOneGamma0`. -/

open CongruenceSubgroup ModularFormClass

namespace MathlibExtTest.MultiplicityOneGamma0

-- A new form with the Hecke eigenvalues of a normalized newform is a multiple of it.
example {N : ℕ} [NeZero N] {f g : CuspForm (Gamma0 N) 2} (hf : CuspForm.IsGamma0Newform f)
    (hg : g ∈ CuspForm.newSubmoduleGamma0 N 2)
    (hT : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
      CuspForm.heckeTLin 2 hℓ hℓN g = qCoeff f ℓ • g) :
    g = qCoeff g 1 • f :=
  hf.eq_smul_of_mem_newSubmoduleGamma0_of_heckeTLin_eq hg hT

-- Two normalized newforms with the same eigenvalues away from `N` are equal.
example {N : ℕ} [NeZero N] {f g : CuspForm (Gamma0 N) 2} (hf : CuspForm.IsGamma0Newform f)
    (hg : CuspForm.IsGamma0Newform g) (h : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N → qCoeff g ℓ = qCoeff f ℓ) :
    g = f := by
  have := hf.eq_smul_of_mem_newSubmoduleGamma0_of_heckeTLin_eq hg.1 fun ℓ hℓ hℓN => by
    rw [hg.2.2 ℓ hℓ hℓN, h ℓ hℓ hℓN]
  rwa [hg.2.1, one_smul] at this

end MathlibExtTest.MultiplicityOneGamma0
