/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Kloosterman.StationaryPhase
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination

/-!
# Counting stationary units at a prime power

Modulo `p^d` for a prime `p`, with unit inverse coefficient and multiplier `p^k`
for `0 ≤ k < d`, compare each stationary unit with a fixed one if any exist.
For odd `p` their sum or difference is a unit. For `p = 2` the kernel count uses
the doubled multiplier.
-/

namespace MetaMathlibExt.Kloosterman

open Finset

/-- In a nonzero natural modulus `N`, a translate of the kernel of multiplication
by a divisor `h` contains at most `h` elements by `IsAddCyclic.card_nsmulAddMonoidHom_ker`. -/
public theorem card_translation_kernel {N h : ℕ} [NeZero N] (hd : h ∣ N)
    (y : ZMod N) : #{x : ZMod N | h * (x - y) = 0} ≤ h := by
  classical
  let K := (nsmulAddMonoidHom (α := ZMod N) h).ker
  have he : #{x : ZMod N | h * (x - y) = 0} = #{x : ZMod N | x ∈ K} := by
    apply card_equiv (Equiv.subRight y)
    intro x
    simp [K, AddMonoidHom.mem_ker, nsmul_eq_mul]
  rw [he, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod N) h).le.trans (by
    rw [Nat.card_zmod, Nat.gcd_eq_right hd])

variable {p d : ℕ} [Fact p.Prime] [NeZero d]

/-- At any positive power of a prime different from two, two is a unit by
`ZMod.isUnit_natCast_iff_not_dvd_pow`. -/
public theorem isUnit_two (h : p ≠ 2) : IsUnit (2 : ZMod (p ^ d)) := by
  have hp : p.Prime := Fact.out
  have he : ¬p ∣ 2 := fun e ↦ ((Nat.dvd_prime Nat.prime_two).mp e).elim hp.ne_one h
  simpa only [Nat.cast_ofNat] using
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (NeZero.pos d)).mpr he

private theorem cancel_twice (x y : (ZMod (2 ^ d))ˣ) (h : ZMod (2 ^ d))
    (he : h * (x - y : ZMod (2 ^ d)) * (x + y : ZMod (2 ^ d)) = 0) :
    2 * h * (x - y : ZMod (2 ^ d)) = 0 ∨ 2 * h * (x + y : ZMod (2 ^ d)) = 0 := by
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective ((x : ZMod (2 ^ d)) - (y : ZMod (2 ^ d)))
  by_cases hn2 : 2 ∣ n
  · obtain ⟨k, rfl⟩ := hn2
    rw [Nat.cast_mul, Nat.cast_ofNat] at hn
    have hy : (x : ZMod (2 ^ d)) + y = 2 * ((x : ZMod (2 ^ d)) - k) := by
      linear_combination hn
    have hx : IsUnit ((k : ZMod (2 ^ d)) + ((x : ZMod (2 ^ d)) - k)) := by
      rw [add_sub_cancel]
      exact x.isUnit
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hx with hk | hk
    · right
      apply hk.mul_left_eq_zero.mp
      rw [← hn] at he
      linear_combination he
    · left
      apply hk.mul_left_eq_zero.mp
      rw [hy] at he
      linear_combination he
  · have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (NeZero.pos d)).mpr hn2
    rw [hn] at hu
    right
    apply hu.mul_left_eq_zero.mp
    linear_combination 2 * he

/-- For coefficients modulo a positive prime power `p ^ d` with unit inverse coefficient,
a multiplier `p ^ k` with `k < d` leaves at most `2 * p ^ k` stationary units at odd
primes, and at most `4 * p ^ k` at two. -/
public theorem card_stationary (a b : ZMod (p ^ d)) (hb : IsUnit b) {k : ℕ} (hk : k < d) :
    (stationary a b (p ^ k)).card ≤ (if p = 2 then 4 else 2) * p ^ k := by
  let s := stationary a b (p ^ k)
  obtain hs | ⟨y, hy⟩ := s.eq_empty_or_nonempty
  · change s.card ≤ _
    rw [hs, card_empty]
    exact Nat.zero_le _
  let w := if p = 2 then 2 * p ^ k else p ^ k
  have hd : w ∣ p ^ d := by
    unfold w
    split
    · next e =>
        rw [← e, ← pow_succ']
        exact pow_dvd_pow p hk
    · exact pow_dvd_pow p hk.le
  let c (z : ZMod (p ^ d)) := univ.filter fun t ↦ (w : ZMod (p ^ d)) * (t - z) = 0
  have hcard (z) : (c z).card ≤ w := card_translation_kernel hd z
  have hs' : s.card ≤ #(c y ∪ c (-y)) := by
    refine card_le_card_of_injOn (fun x ↦ x.val) ?_ (Units.val_injective.injOn)
    intro x hx
    simp only [c, mem_coe, mem_union, mem_filter, mem_univ, true_and, sub_neg_eq_add]
    have he : (p : ZMod (p ^ d)) ^ k * (x - y : ZMod (p ^ d)) *
        (x + y : ZMod (p ^ d)) = 0 := by
      apply hb.mul_right_eq_zero.mp
      linear_combination (y : ZMod (p ^ d)) ^ 2 * (mem_filter.mp hx).2 -
        (x : ZMod (p ^ d)) ^ 2 * (mem_filter.mp hy).2
    by_cases h2 : p = 2
    · subst p
      simpa only [w, ite_true, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
        cancel_twice x y _ he
    simp only [w, h2, ↓reduceIte, Nat.cast_pow]
    have hu := (isUnit_two h2 (d := d)).mul x.isUnit
    rw [show 2 * (x : ZMod (p ^ d)) = (x - y : ZMod (p ^ d)) + (x + y : ZMod (p ^ d)) by
      ring] at hu
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with hu | hu
    · exact Or.inr (hu.mul_left_eq_zero.mp ((mul_right_comm ..).trans he))
    · exact Or.inl (hu.mul_left_eq_zero.mp he)
  refine hs'.trans ((card_union_le ..).trans ((add_le_add (hcard _) (hcard _)).trans ?_))
  unfold w
  split <;> omega

end MetaMathlibExt.Kloosterman
