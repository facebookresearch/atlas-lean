/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.AdmixtureAssociation

/-!
# Tests for SNP association conditioned on local ancestry

`L RR RV VV R pA pE` below writes out the likelihood of `snp1Stat`, which the first test checks.
On a small count table, one `AA` control with two reference alleles, one `AE` control with one,
and one `EE` case with none, the likelihood at `R = 1` and `p_A = p_E = 1 / 2` is
`(1 / 2) ^ 2 · ((1 / 2) ^ 4) ^ (1 / 2) · (1 / 2) ^ 2 = 1 / 64`; at `R = 3` the case frequency is
the tilted `3 / 4`, so the likelihood becomes `(1 / 4) · (1 / 4) · (1 / 4) ^ 2 = 1 / 256`. With no
individuals the statistic is `0`, and for every table it is nonnegative.
-/

open Domains.Biology.StatisticalGenetics.AdmixtureAssociation

namespace DomainsTest.Biology.StatisticalGenetics.AdmixtureAssociation

section Likelihood

variable (L : (Fin 3 → Bool → ℕ) → (Fin 3 → Bool → ℕ) → (Fin 3 → Bool → ℕ) → ℝ → ℝ → ℝ → ℝ)
  (hL : L = fun RR RV VV R pA pE => ∏ y : Bool,
    ((if y then R * pA / (1 - pA + R * pA) else pA) ^ ((2 * RR 0 y + RV 0 y : ℕ) : ℝ) *
        (1 - if y then R * pA / (1 - pA + R * pA) else pA) ^ ((2 * VV 0 y + RV 0 y : ℕ) : ℝ)) *
      ((if y then R * pA / (1 - pA + R * pA) else pA) ^ ((RR 1 y : ℝ) + RV 1 y / 2) *
          (1 - if y then R * pA / (1 - pA + R * pA) else pA) ^ ((VV 1 y : ℝ) + RV 1 y / 2) *
        ((if y then R * pE / (1 - pE + R * pE) else pE) ^ ((RR 1 y : ℝ) + RV 1 y / 2) *
          (1 - if y then R * pE / (1 - pE + R * pE) else pE) ^ ((VV 1 y : ℝ) + RV 1 y / 2))) *
      ((if y then R * pE / (1 - pE + R * pE) else pE) ^ ((2 * RR 2 y + RV 2 y : ℕ) : ℝ) *
        (1 - if y then R * pE / (1 - pE + R * pE) else pE) ^ ((2 * VV 2 y + RV 2 y : ℕ) : ℝ)))

include hL

-- The statistic is twice the logarithm of the ratio of the two suprema of `L`.
example (RR RV VV : Fin 3 → Bool → ℕ) :
    snp1Stat RR RV VV = 2 * Real.log
      (sSup {x | ∃ R pA pE : ℝ, 0 < R ∧ pA ∈ Set.Icc 0 1 ∧ pE ∈ Set.Icc 0 1 ∧
          L RR RV VV R pA pE = x} /
        sSup {x | ∃ pA pE : ℝ, pA ∈ Set.Icc 0 1 ∧ pE ∈ Set.Icc 0 1 ∧
          L RR RV VV 1 pA pE = x}) := by
  subst hL
  rfl

section Table

variable (RR RV VV : Fin 3 → Bool → ℕ)
  (hRR : RR = fun x y => if x = 0 ∧ y = false then 1 else 0)
  (hRV : RV = fun x y => if x = 1 ∧ y = false then 1 else 0)
  (hVV : VV = fun x y => if x = 2 ∧ y = true then 1 else 0)

include hRR hRV hVV

-- At `R = 1` the case frequencies are the control frequencies.
example : L RR RV VV 1 (1 / 2) (1 / 2) = 1 / 64 := by
  subst hL hRR hRV hVV
  simp only [Fintype.prod_bool]
  norm_num
  rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  norm_num

-- At `R = 3` the case frequency on `E` chromosomes is `3 · (1 / 2) / (1 / 2 + 3 / 2) = 3 / 4`.
example : L RR RV VV 3 (1 / 2) (1 / 2) = 1 / 256 := by
  subst hL hRR hRV hVV
  simp only [Fintype.prod_bool]
  norm_num
  rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  norm_num

end Table

-- For every count table the statistic is nonnegative: on the parameter ranges the likelihood
-- lies in `[0, 1]`, the suprema are over nested sets, and the smaller one is positive.
example (RR RV VV : Fin 3 → Bool → ℕ) : 0 ≤ snp1Stat RR RV VV := by
  have hdef : snp1Stat RR RV VV = 2 * Real.log
      (sSup {x | ∃ R pA pE : ℝ, 0 < R ∧ pA ∈ Set.Icc 0 1 ∧ pE ∈ Set.Icc 0 1 ∧
          L RR RV VV R pA pE = x} /
        sSup {x | ∃ pA pE : ℝ, pA ∈ Set.Icc 0 1 ∧ pE ∈ Set.Icc 0 1 ∧
          L RR RV VV 1 pA pE = x}) := by
    subst hL
    rfl
  have htilt : ∀ {R p : ℝ}, 0 < R → p ∈ Set.Icc (0 : ℝ) 1 →
      R * p / (1 - p + R * p) ∈ Set.Icc (0 : ℝ) 1 := by
    intro R p hR hp
    have hden : 0 < 1 - p + R * p := by
      rcases eq_or_lt_of_le hp.2 with h | h
      · subst h; simpa using hR
      · nlinarith [hp.1]
    exact ⟨div_nonneg (mul_nonneg hR.le hp.1) hden.le,
      (div_le_one hden).mpr (by linarith [hp.2])⟩
  have hpow : ∀ {x e : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ e → x ^ e ∈ Set.Icc (0 : ℝ) 1 :=
    fun hx he => ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 he⟩
  have hcompl : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → 1 - x ∈ Set.Icc (0 : ℝ) 1 :=
    fun hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hmul : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      a * b ∈ Set.Icc (0 : ℝ) 1 :=
    fun ha hb => ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩
  have hfactor : ∀ {qA qE : ℝ}, qA ∈ Set.Icc (0 : ℝ) 1 → qE ∈ Set.Icc (0 : ℝ) 1 → ∀ y : Bool,
      (qA ^ ((2 * RR 0 y + RV 0 y : ℕ) : ℝ) * (1 - qA) ^ ((2 * VV 0 y + RV 0 y : ℕ) : ℝ)) *
          (qA ^ ((RR 1 y : ℝ) + RV 1 y / 2) * (1 - qA) ^ ((VV 1 y : ℝ) + RV 1 y / 2) *
            (qE ^ ((RR 1 y : ℝ) + RV 1 y / 2) * (1 - qE) ^ ((VV 1 y : ℝ) + RV 1 y / 2))) *
          (qE ^ ((2 * RR 2 y + RV 2 y : ℕ) : ℝ) * (1 - qE) ^ ((2 * VV 2 y + RV 2 y : ℕ) : ℝ)) ∈
        Set.Icc (0 : ℝ) 1 := by
    intro qA qE hqA hqE y
    exact hmul (hmul (hmul (hpow hqA (by positivity)) (hpow (hcompl hqA) (by positivity)))
      (hmul (hmul (hpow hqA (by positivity)) (hpow (hcompl hqA) (by positivity)))
        (hmul (hpow hqE (by positivity)) (hpow (hcompl hqE) (by positivity)))))
      (hmul (hpow hqE (by positivity)) (hpow (hcompl hqE) (by positivity)))
  have hbound : ∀ {R pA pE : ℝ}, 0 < R → pA ∈ Set.Icc (0 : ℝ) 1 → pE ∈ Set.Icc (0 : ℝ) 1 →
      L RR RV VV R pA pE ∈ Set.Icc (0 : ℝ) 1 := by
    intro R pA pE hR hA hE
    subst hL
    simp only [Fintype.prod_bool, ↓reduceIte, Bool.false_eq_true]
    exact hmul (hfactor (htilt hR hA) (htilt hR hE) true) (hfactor hA hE false)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : L RR RV VV 1 (1 / 2) (1 / 2) ∈
      {x | ∃ pA pE : ℝ, pA ∈ Set.Icc 0 1 ∧ pE ∈ Set.Icc 0 1 ∧ L RR RV VV 1 pA pE = x} :=
    ⟨1 / 2, 1 / 2, hhalf, hhalf, rfl⟩
  have hgt : 0 < L RR RV VV 1 (1 / 2) (1 / 2) := by
    subst hL
    simp only [Fintype.prod_bool]
    norm_num
    positivity
  have hsub : {x | ∃ pA pE : ℝ, pA ∈ Set.Icc 0 1 ∧ pE ∈ Set.Icc 0 1 ∧ L RR RV VV 1 pA pE = x} ⊆
      {x | ∃ R pA pE : ℝ, 0 < R ∧ pA ∈ Set.Icc 0 1 ∧ pE ∈ Set.Icc 0 1 ∧
        L RR RV VV R pA pE = x} :=
    fun x ⟨pA, pE, hA, hE, hx⟩ => ⟨1, pA, pE, one_pos, hA, hE, hx⟩
  have hbdd : BddAbove {x | ∃ R pA pE : ℝ, 0 < R ∧ pA ∈ Set.Icc 0 1 ∧ pE ∈ Set.Icc 0 1 ∧
      L RR RV VV R pA pE = x} :=
    ⟨1, fun x ⟨R, pA, pE, hR, hA, hE, hx⟩ => hx ▸ (hbound hR hA hE).2⟩
  have hpos := hgt.trans_le (le_csSup (hbdd.mono hsub) hmem)
  have hle := csSup_le_csSup hbdd ⟨_, hmem⟩ hsub
  rw [hdef]
  exact mul_nonneg two_pos.le (Real.log_nonneg ((one_le_div hpos).mpr hle))

end Likelihood

-- With no individuals every factor has exponent `0`, so both suprema are `1` and the statistic
-- is `0`.
example : snp1Stat (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) = 0 := by
  have hA : {x : ℝ | ∃ R pA pE : ℝ, 0 < R ∧ pA ∈ Set.Icc 0 1 ∧ pE ∈ Set.Icc 0 1 ∧ 1 = x} =
      {1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, _, _, _, _, hx⟩ => hx.symm,
      fun hx => ⟨1, 0, 0, one_pos, by simp, by simp, hx.symm⟩⟩
  have hN : {x : ℝ | ∃ pA pE : ℝ, pA ∈ Set.Icc 0 1 ∧ pE ∈ Set.Icc 0 1 ∧ 1 = x} = {1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, _, _, hx⟩ => hx.symm, fun hx => ⟨0, 0, by simp, by simp, hx.symm⟩⟩
  simp only [snp1Stat, Fintype.prod_bool, mul_zero, add_zero, Nat.cast_zero, zero_div,
    Real.rpow_zero, mul_one]
  rw [hA, hN, csSup_singleton, div_one, Real.log_one, mul_zero]

end DomainsTest.Biology.StatisticalGenetics.AdmixtureAssociation
