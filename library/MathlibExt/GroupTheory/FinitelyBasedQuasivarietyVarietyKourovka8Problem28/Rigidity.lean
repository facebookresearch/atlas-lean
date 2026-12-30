/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Transferring divisibility of additive forms

Testing two integer-valued forms on a coset of odd multiples suffices to
compare their kernels. A point where their values differ then gives a
uniform bound for comparison at large primes.
-/

public section

namespace MathlibExt.GroupTheory.QuasivarietyTests

variable {X : Type} [AddCommGroup X]

private theorem kernel_le (S B : X →+ ℤ) (x : X) (m : ℤ) (hm : IsCoprime m 2)
    (h : ∀ y : X, ∀ k : ℕ, (2 : ℤ)^k ∣ S (x + m • y) → (2 : ℤ)^k ∣ B (x + m • y))
    (u : X) (hu : S u = 0) : B u = 0 := by
  let k := (B u).natAbs
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := 2^k)
  · obtain ⟨r, s, hrs⟩ := (show IsCoprime m ((2 : ℤ)^k) from hm.pow_right)
    let y := r • (u - x)
    have hy (T : X →+ ℤ) : (2 : ℤ)^k ∣ T (x + m • y) - T u := by
      refine ⟨s * (T x - T u), ?_⟩
      simp only [y, map_add, map_zsmul, map_sub, smul_eq_mul]
      linear_combination (T u - T x) * hrs
    have hd := hy S
    rw [hu, sub_zero] at hd
    simpa only [sub_sub_cancel] using dvd_sub (h y k hd) (hy B)
  · rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self

/-- Suppose two additive forms on an abelian group differ at `x`, and agree on
divisibility by every power of two throughout `x + mX`, where `m` is coprime to two.
Then they agree on divisibility by every sufficiently large prime throughout `X`. -/
theorem transfer (S B : X →+ ℤ) (x : X) (m : ℤ) (hm : IsCoprime m 2)
    (h : ∀ y : X, ∀ k : ℕ, (2 : ℤ)^k ∣ S (x + m • y) ↔ (2 : ℤ)^k ∣ B (x + m • y))
    (hx : S x ≠ B x) :
    ∃ n : ℕ, ∀ q : ℕ, q.Prime → n < q → ∀ u, (q : ℤ) ∣ S u ↔ (q : ℤ) ∣ B u := by
  have hs := kernel_le S B x m hm (fun y k => (h y k).mp)
  have hb := kernel_le B S x m hm (fun y k => (h y k).mpr)
  have hsx : S x ≠ 0 := fun e => hx (e.trans (hs x e).symm)
  have hbx : B x ≠ 0 := fun e => hsx (hb x e)
  refine ⟨max (S x).natAbs (B x).natAbs, fun q hq hn u => ?_⟩
  have e := hs (S x • u - S u • x) (by simp [mul_comm])
  simp only [map_sub, map_zsmul, smul_eq_mul, sub_eq_zero] at e
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hn
  have ns : ¬ (q : ℤ) ∣ S x := fun hd => hsx (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd h₁)
  have nb : ¬ (q : ℤ) ∣ B x := fun hd => hbx (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd h₂)
  have pq : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr hq
  constructor
  · intro hu
    apply Or.resolve_left (pq.dvd_or_dvd _) ns
    rw [e]
    exact dvd_mul_of_dvd_left hu _
  · intro hu
    apply Or.resolve_right (pq.dvd_or_dvd _) nb
    rw [← e]
    exact dvd_mul_of_dvd_right hu _

end MathlibExt.GroupTheory.QuasivarietyTests
