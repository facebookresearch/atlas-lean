/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticGaussianIntExistsPrimeNormBetween

namespace MetaMathlibExt

example : ∃ ρ : GaussianInt, Prime ρ ∧ 5 < ρ.norm ∧ ρ.norm ≤ 10 := by
  let z : GaussianInt := ⟨2, 1⟩
  have hz : z.norm = 5 := by norm_num [z, Zsqrtd.norm_def]
  have hn : Nat.Prime z.norm.natAbs := by rw [hz]; decide
  have hp : Prime z := by
    apply irreducible_iff_prime.mp
    refine ⟨fun hu => hn.one_lt.ne' (Zsqrtd.norm_eq_one_iff.mpr hu), ?_⟩
    intro a b hab
    have h : Nat.Prime (a.norm.natAbs * b.norm.natAbs) := by
      simpa only [hab, Zsqrtd.norm_mul, Int.natAbs_mul] using hn
    rcases Nat.prime_mul_iff.mp h with ⟨_, hb⟩ | ⟨_, ha⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
  simpa [hz] using gaussianInt_exists_prime_norm_between hp (by omega)

example : ∃ ρ : GaussianInt, Prime ρ ∧ 9 < ρ.norm ∧ ρ.norm ≤ 18 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : Prime (3 : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)
  have hn : (3 : GaussianInt).norm = 9 := by
    change (↑(3 : ℕ) : GaussianInt).norm = 9
    norm_num [Zsqrtd.norm_def]
  obtain ⟨ρ, hρ, hlo, hhi⟩ := gaussianInt_exists_prime_norm_between hp (by omega)
  exact ⟨ρ, hρ, by omega, by omega⟩

example : ∃ ρ : GaussianInt, Prime ρ ∧ 16024009 < ρ.norm ∧ ρ.norm ≤ 32048018 := by
  have : Fact (Nat.Prime 4003) := ⟨by norm_num⟩
  have hp : Prime (4003 : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 4003 (by decide)
  have hn : (4003 : GaussianInt).norm = 16024009 := by
    change (↑(4003 : ℕ) : GaussianInt).norm = 16024009
    norm_num [Zsqrtd.norm_def]
  obtain ⟨ρ, hρ, hlo, hhi⟩ := gaussianInt_exists_prime_norm_between hp (by omega)
  exact ⟨ρ, hρ, by omega, by omega⟩

end MetaMathlibExt
