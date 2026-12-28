/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.EnhancedTargetCollisionResistance
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Tests for enhanced target collision resistance

The implication from enhanced to ordinary target collision resistance, applied to keys whose
lengths no polynomial bounds, which the stated theorem excludes.

* **Long keys.** `longKeys n` holds one key, of length `2 ^ n`. No polynomial bounds these
  lengths (`not_polyBounded_longKeys`), since a polynomial with natural coefficients takes a value
  below `2 ^ n` at some `n`.
* **An enhanced target collision resistant family.** `messageHash` ignores the key and returns
  the message. With a single key, an enhanced collision would be a different message with the
  same value, so there is none (`not_isEnhancedCollision_messageHash`), every enhanced adversary
  has advantage `0` (`etcrAdvantage_messageHash`), and the family is enhanced target collision
  resistant. The general implication then makes it target collision resistant for every fair-bit
  budget (`targetCollisionResistant_messageHash`).
-/

@[expose] public section

namespace Cslib.Crypto.HashTests.EnhancedTargetCollisionResistance

open Cslib.Crypto.Framework Cslib.EnhancedTargetCollisionResistanceWanted

/-- One key, of length `2 ^ n`, at the security parameter `n`. -/
def longKeys (n : ℕ) : Finset Bits := {List.replicate (2 ^ n) false}

instance instNonemptyKeyLongKeys (n : ℕ) : Nonempty (Key (longKeys n)) :=
  ⟨⟨_, Finset.mem_singleton_self _⟩⟩

/-- The hash that ignores the key and returns the message. -/
def messageHash (n : ℕ) (_ : Key (longKeys n)) (m : Bits) : Bits := m

-- Adapted from the private `exists_parameter` of `Complexity/Smolensky.lean`.
private theorem exists_eval_lt_two_pow (q : Polynomial ℕ) : ∃ n, q.eval n < 2 ^ n := by
  have hP (P : Polynomial ℕ) :
      Filter.Tendsto (fun k : ℕ => ((P.eval k : ℕ) : ℝ) / 2 ^ k) Filter.atTop (nhds 0) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa [add_div] using hp.add hq
    | monomial e a =>
      simpa [Polynomial.eval_monomial, Nat.cast_mul, Nat.cast_pow, mul_div_assoc] using
        (tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : 1 < (2 : ℝ))).const_mul (a : ℝ)
  obtain ⟨k, hk⟩ := ((hP q).eventually_lt_const (by norm_num : (0 : ℝ) < 1)).exists
  have hh := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mp hk
  exact ⟨k, by exact_mod_cast (show ((q.eval k : ℕ) : ℝ) < 2 ^ k by simpa using hh)⟩

/-- No polynomial bounds the key lengths of `longKeys`. -/
theorem not_polyBounded_longKeys :
    ¬ ∃ q : Polynomial ℕ, ∀ n (k : Key (longKeys n)), k.val.length ≤ q.eval n := by
  rintro ⟨q, hq⟩
  obtain ⟨n, hn⟩ := exists_eval_lt_two_pow q
  have h := hq n ⟨_, Finset.mem_singleton_self _⟩
  rw [List.length_replicate] at h
  omega

/-- With a single key, no pair is an enhanced collision of `messageHash`. -/
theorem not_isEnhancedCollision_messageHash (n : ℕ) (k : Key (longKeys n)) (m₀ : Bits)
    (p : Key (longKeys n) × Bits) : ¬ IsEnhancedCollision (messageHash n) k m₀ p := by
  rintro ⟨hne, heq⟩
  exact hne (Prod.ext
    (Subtype.ext ((Finset.mem_singleton.1 p.1.2).trans (Finset.mem_singleton.1 k.2).symm)) heq)

/-- Every enhanced adversary against `messageHash` with uniform keys in `longKeys n` has
advantage `0`. -/
theorem etcrAdvantage_messageHash (n : ℕ) {R : Type*}
    (A : ETCRAdversary (Key (longKeys n)) Bits R) :
    etcrAdvantage (uniformHashFamily (longKeys n) (messageHash n)) A = 0 := by
  refine le_antisymm ?_ (winProb_nonneg _)
  calc etcrAdvantage (uniformHashFamily (longKeys n) (messageHash n)) A
      ≤ winProb ((uniformHashFamily (longKeys n) (messageHash n)).gen.bind
          fun _ => A.coins.map (Function.const R false)) := by
        refine winProb_bind_map_mono _ _ fun k _ r h => ?_
        split at h
        · exact absurd h Bool.false_ne_true
        · exact absurd (of_decide_eq_true (inst := Classical.propDecidable _) h)
            (not_isEnhancedCollision_messageHash n k _ _)
    _ = 0 := by
        rw [PMF.map_const, PMF.bind_const, winProb_pure]
        rfl

/-- `messageHash` with uniform keys in `longKeys` is enhanced target collision resistant. -/
theorem enhancedTargetCollisionResistant_messageHash :
    EnhancedTargetCollisionResistant longKeys messageHash :=
  fun _ A _ => negligibleAdv_zero.mono fun n => (etcrAdvantage_messageHash n (A n)).le

/-- Through the general implication, `messageHash` with uniform keys in `longKeys` is target
collision resistant for every fair-bit budget, although no polynomial bounds its key lengths. -/
theorem targetCollisionResistant_messageHash (p : Polynomial ℕ) :
    TargetCollisionResistant (fun n => uniformHashFamily (longKeys n) (messageHash n))
      (fun n => Fin (p.eval n) → Bool) (PPTTCR longKeys p) :=
  enhancedTargetCollisionResistant_messageHash.targetCollisionResistant p

end Cslib.Crypto.HashTests.EnhancedTargetCollisionResistance
