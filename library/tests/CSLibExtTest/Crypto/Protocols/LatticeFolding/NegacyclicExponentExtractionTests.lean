/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.LatticeFolding.NegacyclicExponentExtraction
import MathlibExt.RingTheory.Polynomial.Negacyclic
import Mathlib.Tactic.IntervalCases

/-!
# Constant-term extraction tests

In `(ZMod 17)[X]/(X^8 + 1)` (`j = 3`, so `d = 8` and `d' = 4`), `exp(3) = X^3` and
`exp(-3) = X^5`, and the constant terms of `X^3 ψ` and `X^5 ψ` are `3` and `-3`. Since
`d - 1 = 7 ≤ 17`, the converse applied to `X^5` can only return `t = -3`.

Over `ZMod 3`, where `d - 1 ≤ q` fails, the general theorem still applies: `X^3` encodes `3`,
so the constant term of `X^3 ψ` is `3 = 0`, yet `X^3` is not in `EXP(0) = {0, 1, X^4}`.
-/

open Polynomial Cslib.Crypto.Protocols.LatticeFolding

namespace CSLibExtTest.Crypto.Protocols.LatticeFolding.NegacyclicExponentExtraction

/-- The class of `X` in `(ZMod q)[X]/(X^8 + 1)`. -/
private noncomputable abbrev x (q : ℕ) : AdjoinRoot (X ^ (2 ^ 3) + 1 : (ZMod q)[X]) :=
  AdjoinRoot.root _

private lemma exp_three : negacyclicExp 17 3 3 = x 17 ^ 3 := by
  simp [negacyclicExp, x]

private lemma exp_neg_three : negacyclicExp 17 3 (-3) = x 17 ^ 5 := by
  simp [negacyclicExp, x]

example :
    negacyclicConstantTerm 17 3 (x 17 ^ 3 * negacyclicExtractionElement 17 3) = 3 := by
  have h := (constantTerm_exp_and_converse 17 3 (by norm_num)).1 3 (x 17 ^ 3) (by norm_num)
    (by norm_num) (by simp [negacyclicExpSet, exp_three])
  simpa using h

private lemma constantTerm_neg_three :
    negacyclicConstantTerm 17 3 (x 17 ^ 5 * negacyclicExtractionElement 17 3) = -3 := by
  have h := (constantTerm_exp_and_converse 17 3 (by norm_num)).1 (-3) (x 17 ^ 5) (by norm_num)
    (by norm_num) (by simp [negacyclicExpSet, exp_neg_three])
  simpa using h

example : negacyclicConstantTerm 17 3 (x 17 ^ 5 * negacyclicExtractionElement 17 3) = 14 := by
  rw [constantTerm_neg_three]
  decide

/-- The converse, applied to `X^5 ∈ M` over `ZMod 17`, returns `t = -3`. -/
example : ∃ t : ℤ, t = -3 ∧ x 17 ^ 5 ∈ negacyclicExpSet 17 3 t := by
  obtain ⟨t, h₁, h₂, h₃, h₄⟩ := (constantTerm_exp_and_converse 17 3 (by norm_num)).2
    (by norm_num) _ (x 17 ^ 5) (Or.inr ⟨5, by norm_num, rfl⟩) rfl
  rw [constantTerm_neg_three] at h₃
  refine ⟨t, ?_, h₄⟩
  norm_num at h₁ h₂
  interval_cases t <;> first | rfl | (revert h₃; decide)

/-- The coefficient of `X^3` tells `X^3` apart from `0`, `1` and `X^4` over `ZMod 3`. -/
private lemma x_cube_not_mem_expSet_zero : x 3 ^ 3 ∉ negacyclicExpSet 3 3 0 := by
  have hc (m : ℕ) (hm : m < 2 ^ 3) :
      NegacyclicRing.coeffEquiv (ZMod 3) (2 ^ 3) (x 3 ^ m) ⟨3, by norm_num⟩ =
        if m = 3 then 1 else 0 := by
    rw [NegacyclicRing.coeffEquiv_root_pow_of_lt (ZMod 3) hm, Pi.single_apply]
    exact if_congr (by simp [Fin.ext_iff, eq_comm]) rfl rfl
  have h₃ := hc 3 (by norm_num)
  simp only [negacyclicExpSet, ite_eq_left, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, map_zero] at h₃
    exact absurd h₃ (by decide)
  · rw [h, ← pow_zero (x 3), hc 0 (by norm_num)] at h₃
    exact absurd h₃ (by decide)
  · rw [h, hc _ (by norm_num)] at h₃
    exact absurd h₃ (by decide)

/-- Over `ZMod 3`, the general theorem gives `ct(X^3 ψ) = 3 = 0`; `X^3` encodes `3`, whose
residue is that of `0`, but `X^3 ∉ EXP(0)`. -/
example : negacyclicConstantTerm 3 3 (x 3 ^ 3 * negacyclicExtractionElement 3 3) = 0 ∧
    x 3 ^ 3 ∈ negacyclicExpSet 3 3 3 ∧ x 3 ^ 3 ∉ negacyclicExpSet 3 3 0 := by
  have hmem : x 3 ^ 3 ∈ negacyclicExpSet 3 3 3 := by simp [negacyclicExpSet, negacyclicExp, x]
  refine ⟨?_, hmem, x_cube_not_mem_expSet_zero⟩
  have h := (constantTerm_exp_and_exists_mem_negacyclicExpSet 3 3 (by norm_num)).1 3 (x 3 ^ 3)
    (by norm_num) (by norm_num) hmem
  rw [h]
  decide

end CSLibExtTest.Crypto.Protocols.LatticeFolding.NegacyclicExponentExtraction
