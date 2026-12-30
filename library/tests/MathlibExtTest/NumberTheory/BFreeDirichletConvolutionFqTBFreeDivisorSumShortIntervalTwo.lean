/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumShortIntervalTwo

/-!
# Tests for the divisor sum over B-free polynomials in short intervals

These tests specialize the estimate to squarefree polynomials over the binary field at the
largest allowed width, and to cubefree polynomials over the field with three elements.
-/

open Polynomial Filter MetaMathlibExt

namespace MathlibExtTest.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumShortIntervalTwo

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

-- Squarefree polynomials over the binary field at the width `Δ = N - 2`, with `c = 4/5` and
-- `ε = 1/4`.
example :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ A : (ZMod 2)[X], A.Monic → A.natDegree = N →
      |(∑ᶠ f ∈ {f : (ZMod 2)[X] | (f - A).degree ≤ ↑(N - 2) ∧ IsBFree (fun _ => 2) f},
          (monicDivisorCount 2 f : ℝ)) - (2 : ℝ) ^ (N - 2 + 1) *
            (∏' P : {P : (ZMod 2)[X] // P.Monic ∧ Irreducible P},
              (1 - 3 / fqNorm P.val ^ 2 + 2 / fqNorm P.val ^ 3)) *
            ((N : ℝ) + 1 + ∑' P : {P : (ZMod 2)[X] // P.Monic ∧ Irreducible P},
              6 * P.val.natDegree * (fqNorm P.val - 1) /
                (fqNorm P.val ^ 3 - fqNorm P.val * 3 + 2))| ≤
        C * (2 : ℝ) ^ (2 + (3 / 4 : ℝ) * N) := by
  let : Nonempty {P : (ZMod 2)[X] // P.Monic ∧ Irreducible P} := ⟨⟨X, monic_X, irreducible_X⟩⟩
  have hk : kappaMin (fun _ : (ZMod 2)[X] => 2) = 2 := by simp [kappaMin]
  obtain ⟨C, h⟩ := bFreeDivisorSum_shortInterval_two (fun _ : (ZMod 2)[X] => 2)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (c := 4 / 5) (by rw [hk]; norm_num)
    (ε := 1 / 4) (by norm_num)
  refine ⟨C, ?_⟩
  filter_upwards [h, eventually_ge_atTop 10] with N hN h10
  intro A hm hd
  have h2 : 2 ≤ N := by omega
  have hw : (4 / 5 : ℝ) * N ≤ ↑(N - 2) := by
    rw [Nat.cast_sub h2]
    have : (10 : ℝ) ≤ N := by exact_mod_cast h10
    push_cast
    linarith
  have hb := hN A hm hd (N - 2) hw (by omega)
  rw [hk, ZMod.card, Nat.cast_sub h2] at hb
  convert hb using 4
  · norm_num
  · congr 1
    exact tsum_congr fun P => by push_cast; ring
  · ring
  · norm_num

-- Cubefree polynomials over the field with three elements at the width `Δ = N - 3`, with
-- `c = 3/4` and `ε = 1/6`.
example :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ A : (ZMod 3)[X], A.Monic → A.natDegree = N →
      |(∑ᶠ f ∈ {f : (ZMod 3)[X] | (f - A).degree ≤ ↑(N - 3) ∧ IsBFree (fun _ => 3) f},
          (monicDivisorCount 2 f : ℝ)) - (3 : ℝ) ^ (N - 3 + 1) *
            (∏' P : {P : (ZMod 3)[X] // P.Monic ∧ Irreducible P},
              (1 - 4 / fqNorm P.val ^ 3 + 3 / fqNorm P.val ^ 4)) *
            ((N : ℝ) + 1 + ∑' P : {P : (ZMod 3)[X] // P.Monic ∧ Irreducible P},
              12 * P.val.natDegree * (fqNorm P.val - 1) /
                (fqNorm P.val ^ 4 - fqNorm P.val * 4 + 3))| ≤
        C * (3 : ℝ) ^ (3 + (1 / 2 : ℝ) * N) := by
  let : Nonempty {P : (ZMod 3)[X] // P.Monic ∧ Irreducible P} := ⟨⟨X, monic_X, irreducible_X⟩⟩
  have hk : kappaMin (fun _ : (ZMod 3)[X] => 3) = 3 := by simp [kappaMin]
  obtain ⟨C, h⟩ := bFreeDivisorSum_shortInterval_two (fun _ : (ZMod 3)[X] => 3)
    (fun _ _ _ => by norm_num) (fun _ _ _ _ => rfl) (c := 3 / 4) (by rw [hk]; norm_num)
    (ε := 1 / 6) (by norm_num)
  refine ⟨C, ?_⟩
  filter_upwards [h, eventually_ge_atTop 12] with N hN h12
  intro A hm hd
  have h3 : 3 ≤ N := by omega
  have hw : (3 / 4 : ℝ) * N ≤ ↑(N - 3) := by
    rw [Nat.cast_sub h3]
    have : (12 : ℝ) ≤ N := by exact_mod_cast h12
    push_cast
    linarith
  have hb := hN A hm hd (N - 3) hw (by omega)
  rw [hk, ZMod.card, Nat.cast_sub h3] at hb
  convert hb using 4
  · norm_num
  · congr 1
    exact tsum_congr fun P => by push_cast; ring
  · ring
  · norm_num

end MathlibExtTest.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumShortIntervalTwo
