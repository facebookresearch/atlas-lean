/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerMainLemma

@[expose] public section

open CongruenceSubgroup

/-- Consumer with the original binders. -/
private theorem exactSource {N : ℕ} [NeZero N] {k : ℤ}
    {f : CuspForm (CongruenceSubgroup.Gamma0 N) k}
    (hf : ∀ n : ℕ, n.Coprime N → ModularFormClass.qCoeff f n = 0) :
    f ∈ ⨆ (p : ℕ) (_ : p.Prime) (hpN : p ∣ N),
      LinearMap.range (CuspForm.rescaleLin (dvd_of_eq (Nat.mul_div_cancel' hpN)) k) :=
  CuspForm.mem_iSup_range_rescaleLin_of_qCoeff_eq_zero hf

/-- Boundary case `N = 1`: every `n` is coprime to `1`, there is no prime divisor, and `f = 0`. -/
example {k : ℤ} {f : CuspForm (CongruenceSubgroup.Gamma0 1) k}
    (hf : ∀ n : ℕ, n.Coprime 1 → ModularFormClass.qCoeff f n = 0) : f = 0 := by
  have h := CuspForm.mem_iSup_range_rescaleLin_of_qCoeff_eq_zero hf
  have hbot : (⨆ (p : ℕ) (_ : p.Prime) (hpN : p ∣ 1),
      LinearMap.range (CuspForm.rescaleLin (dvd_of_eq (Nat.mul_div_cancel' hpN)) k)) = ⊥ := by
    refine le_bot_iff.mp (iSup₂_le fun p hp => iSup_le fun hpN => ?_)
    exact absurd (Nat.eq_one_of_dvd_one hpN) hp.ne_one
  rwa [hbot, Submodule.mem_bot] at h
