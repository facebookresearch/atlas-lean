/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import MathlibExt.NumberTheory.PrimePairExponentialDiophantineTeraiPythagoreanOfPrimeOfModEight
import Mathlib.Tactic

/-!
# Powers of two and three summing to a power of five

## References

* M. Le, R. Scott and R. Styer, [*A Survey on the Ternary Purely Exponential Diophantine Equation*](http://www41.homepage.villanova.edu/robert.styer/ReeseScott/MaoHuaLeSurveyAug2018/MaohuaLeMonograph20August2018_ArXiv.pdf),
  August 2018, §1, last paragraph before §2.
-/

namespace Nat

private theorem small {b c : ℕ} (hb : 2 ≤ b) : 2 + 3 ^ b ≠ 5 ^ c := by
  intro h
  let M := ZMod 504
  have h₃ : ∀ t : ℕ, (3 : M) ^ (2 + t) = 3 ^ (2 + t % 6) := by
    intro t
    have step : ∀ k : ℕ, (3 : M) ^ (2 + 6 * k) = 3 ^ 2 := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, pow_add, ih]; decide +kernel
    calc _ = (3 : M) ^ ((2 + 6 * (t / 6)) + t % 6) := by congr 1; omega
         _ = _ := by rw [pow_add, step, ← pow_add]
  have h₅ : (5 : M) ^ c = (5 : M) ^ (c % 6) := by
    conv_lhs =>
      rw [← Nat.div_add_mod c 6, pow_add, pow_mul, show (5 : M) ^ 6 = 1 by decide +kernel]; simp
  have E := congrArg (Nat.cast : ℕ → M) h
  push_cast at E
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact (show ∀ i j : Fin 6, (2 : M) + 3 ^ (2 + i.val) ≠ 5 ^ j.val by decide +kernel)
    ⟨t % 6, Nat.mod_lt _ (by decide)⟩ ⟨c % 6, Nat.mod_lt _ (by decide)⟩ (by rwa [← h₃, ← h₅])

/-- **Powers of two and three summing to a power of five.** For positive integer exponents,
$2^a+3^b=5^c$ holds precisely for $(a,b,c)=(1,1,1)$ and $(4,2,2)$.

Source: M. Le, R. Scott and R. Styer, [*A Survey on the Ternary Purely Exponential Diophantine
Equation*](http://www41.homepage.villanova.edu/robert.styer/ReeseScott/MaoHuaLeSurveyAug2018/MaohuaLeMonograph20August2018_ArXiv.pdf),
§1, last paragraph before §2, taking $k=2$ in the double-solution family, for the two solutions;
that there are no others is derived here. -/
public theorem two_pow_add_three_pow_eq_five_pow {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2 ^ a + 3 ^ b = 5 ^ c ↔ (a, b, c) = (1, 1, 1) ∨ (a, b, c) = (4, 2, 2) := by
  constructor
  · intro he
    rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h : (2 ^ k) ^ 2 + 3 ^ b = 5 ^ c := by rwa [← pow_mul, Nat.mul_two, ← hk]
      have E := (MetaMathlibExt.terai_pythagorean_of_prime_of_mod_eight
        (a := 4) (b := 3) (c := 5) (by decide) (by decide) (by decide) (by decide)
        (x := 2 ^ k) (by positivity) hb hc).mp h
      simp only [Prod.mk.injEq] at E
      have K := Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ k = 2 ^ 2 from E.1)
      right; simp [hk, K, E.2.1, E.2.2]
    · by_cases h₁ : a = 1
      · rw [h₁] at he ⊢
        by_cases hb₁ : b = 1
        · subst b
          have H : 5 ^ c = 5 ^ 1 := by simpa using he.symm
          rw [Nat.pow_right_injective (by decide : 2 ≤ 5) H]; simp
        · exact (small (b := b) (c := c) (by omega) (by simpa using he)).elim
      · have H : (2 : ZMod 24) ^ a + 3 ^ b = 5 ^ c := by
          exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 24) he
        have h₂ (t : ℕ) : (2 : ZMod 24) ^ (2 * t + 3) = 8 := by
          induction t with
          | zero => decide
          | succ t ih => rw [show 2 * (t + 1) + 3 = (2 * t + 3) + 2 by omega, pow_add, ih]; decide
        have h₃ (t : ℕ) : (3 : ZMod 24) ^ (t + 1) = 3 ∨ (3 : ZMod 24) ^ (t + 1) = 9 := by
          induction t with
          | zero => decide
          | succ t ih => rw [pow_succ _ (t + 1)]; rcases ih with E | E <;> rw [E] <;> decide
        have h₅ (t : ℕ) : (5 : ZMod 24) ^ t = 1 ∨ (5 : ZMod 24) ^ t = 5 := by
          induction t with
          | zero => decide
          | succ t ih => rw [pow_succ]; rcases ih with E | E <;> rw [E] <;> decide
        rw [show a = 2 * (k - 1) + 3 by omega, h₂] at H
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
        rcases h₃ j with E | E <;> rcases h₅ c with F | F <;>
          rw [E, F] at H <;> exfalso <;> revert H <;> decide
  · rintro (H|H) <;> simp only [Prod.mk.injEq] at H <;> obtain ⟨rfl, rfl, rfl⟩ := H <;> decide

end Nat
