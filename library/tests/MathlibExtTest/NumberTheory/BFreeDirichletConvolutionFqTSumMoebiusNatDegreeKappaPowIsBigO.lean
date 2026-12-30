/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTSumMoebiusNatDegreeKappaPowIsBigO

/-!
# Tests for the degree-weighted polynomial Möbius sum

For constant exponent two and modulus `X`, the sum over ordinary squares converges to the
negative Euler-product term. Cutoffs below degree two contribute nothing.
-/

open Polynomial UniqueFactorizationMonoid Filter MetaMathlibExt
open scoped Topology

namespace MathlibExtTest

variable {F : Type*} [Field F] [Fintype F]

private noncomputable def squareTerm (r z : F[X]) : ℝ :=
  (moebius r : ℝ) * z.natDegree / fqNorm z *
    ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f ∣ z},
      ∑ᶠ g ∈ {g : F[X] | g.Monic ∧ g ∣ f}, (moebius g : ℝ) / fqNorm g

private noncomputable def squareSum (F : Type*) [Field F] [Fintype F] (N : ℕ) : ℝ :=
  ∑ᶠ r ∈ {r : F[X] | r.Monic ∧ (r ^ 2).natDegree ≤ N ∧ IsCoprime r X}, squareTerm r (r ^ 2)

example : squareSum F 1 = 0 := by
  unfold squareSum
  apply finsum_mem_eq_zero_of_forall_eq_zero
  intro r hr
  have hd := hr.2.1
  rw [natDegree_pow] at hd
  have h : r = 1 := eq_one_of_monic_natDegree_zero hr.1 (by omega)
  simp [h, squareTerm]

private lemma squareSum_eq (N : ℕ) : squareSum F N =
    ∑ᶠ r ∈ {r : F[X] | r.Monic ∧ (kappaPow (fun _ => 2) r).natDegree ≤ N ∧ IsCoprime r X},
      squareTerm r (kappaPow (fun _ => 2) r) := by
  classical
  have he (r : F[X]) (hr : r.Monic) : kappaPow (fun _ => 2) r = r ^ 2 := by
    simpa [kappaPow, prod_normalizedFactors_eq hr.ne_zero, hr.normalize_eq_self] using
      (Multiset.prod_map_pow (m := normalizedFactors r) (f := id) (n := 2))
  apply finsum_mem_congr
  · ext r
    exact and_congr_right fun hr => by rw [he r hr]
  · intro r hr
    rw [he r hr.1]

private abbrev AwayX (F : Type*) [Field F] := {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ X}

example : Tendsto (squareSum F) atTop (𝓝 (-((∏' P : AwayX F,
    (1 - 3 / fqNorm P.val ^ 2 + 2 / fqNorm P.val ^ 3)) * ∑' P : AwayX F,
      2 * (P.val.natDegree : ℝ) * (fqNorm P.val * 3 - 2) /
        (fqNorm P.val ^ 3 - fqNorm P.val * 3 + 2)))) := by
  let _nonemptyPrimes : Nonempty {p : F[X] // p.Monic ∧ Irreducible p} :=
    ⟨⟨X, monic_X, irreducible_X⟩⟩
  have hk : kappaMin (fun _ : F[X] => 2) = 2 := ciInf_const
  have h := sum_moebius_natDegree_kappaPow_isBigO (fun _ : F[X] => 2) (fun _ _ _ => le_rfl)
    (monic_X (R := F)) (ε := 1 / 4) (by norm_num)
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hN := tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun N : ℕ => (Fintype.card F : ℝ) ^ ((-(1 / 4 : ℝ)) * (N + 1))) atTop
      (𝓝 0) := (tendsto_rpow_atBot_of_base_gt_one _ hq).comp
    (hN.const_mul_atTop_of_neg (by norm_num))
  apply tendsto_sub_nhds_zero_iff.mp
  simp only [sub_neg_eq_add, squareSum_eq]
  norm_num [hk] at h
  exact h.trans_tendsto (by simpa only [neg_mul] using hlim)

end MathlibExtTest
