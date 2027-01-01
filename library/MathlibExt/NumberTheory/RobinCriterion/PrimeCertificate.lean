/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integer certificates for lower bounds on reciprocal-square sums

Trial division through forty suffices below `41²`. For any list and natural `a,b`, there
exists a finite set of primes `p > b` with `4p ≤ a²` whose sum of `0.48/p²` dominates the
certified sum in billionths. The recursion stops at the first failed check.
-/

namespace MetaMathlibExt.Robin

/-- Trial division for inputs below `41²`, returning false for larger inputs. -/
@[expose] public def smallPrime (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 1681) &&
    (List.range 39).all fun j => decide (p ≤ j + 2 ∨ p % (j + 2) ≠ 0)

/-- The bounded test accepts exactly the primes less than `1681`. -/
public theorem smallPrime_iff (p : ℕ) : smallPrime p = true ↔ p.Prime ∧ p < 1681 := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hp, hu⟩, h⟩
    have hs : p.sqrt ≤ 40 := by
      by_contra! hh
      nlinarith [Nat.sqrt_le p]
    refine ⟨Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩, hu⟩
    intro i hi hi'
    have hlt := lt_of_le_of_lt hi' (Nat.sqrt_lt_self hp)
    have ht := h (i - 2) (by omega)
    rw [Nat.sub_add_cancel hi] at ht
    exact mt Nat.mod_eq_zero_of_dvd (ht.resolve_left (by omega))
  · rintro ⟨hp, hu⟩
    refine ⟨⟨hp.two_le, hu⟩, fun i _ => or_iff_not_imp_left.mpr (fun h => ?_)⟩
    exact mt Nat.dvd_iff_mod_eq_zero.mpr ((Nat.prime_def_lt'.mp hp).2 _ (by omega)
      (lt_of_not_ge h))

/-- Lower sum in billionths for the terms `0.48/p²`. Read primes in increasing
order above `b` while `4p ≤ a²` and the bounded primality check succeeds. -/
@[expose] public def lowerSum (a : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | b, p :: ps =>
    if b < p ∧ 4 * p ≤ a ^ 2 ∧ smallPrime p = true then
      480000000 / (p ^ 2) + lowerSum a p ps
    else 0

/-- Every certified lower sum is at most a billion times the weighted sum on
some finite set of primes above `b` satisfying `4p ≤ a²`. -/
public theorem lowerSum_bound (a b : ℕ) (ps : List ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ b < p ∧ 4 * p ≤ a ^ 2) ∧
      (lowerSum a b ps : ℝ) ≤ 1000000000 * (0.48 * ∑ p ∈ s, (p : ℝ)⁻¹ ^ 2) := by
  induction ps generalizing b with
  | nil => exact ⟨∅, by simp, by simp [lowerSum]⟩
  | cons p ps ih =>
    rw [lowerSum]
    split
    next h =>
      obtain ⟨hl, hu, ht⟩ := h
      have hp := ((smallPrime_iff p).mp ht).1
      obtain ⟨s, hs, hb⟩ := ih p
      have hn : p ∉ s := fun h => lt_irrefl _ (hs p h).2.1
      refine ⟨insert p s, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with he | hmem
        · subst q
          exact ⟨hp, hl, hu⟩
        · obtain ⟨h₁, h₂, h₃⟩ := hs q hmem
          exact ⟨h₁, hl.trans h₂, h₃⟩
      · have ht : ((480000000 / p ^ 2 : ℕ) : ℝ) ≤ 480000000 * (p : ℝ)⁻¹ ^ 2 := by
          have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
          rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self 480000000 (p ^ 2)
        rw [Finset.sum_insert hn, Nat.cast_add]
        linarith
    next => exact ⟨∅, by simp, by simp⟩

end MetaMathlibExt.Robin
