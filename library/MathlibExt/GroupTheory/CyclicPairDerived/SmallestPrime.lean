/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CyclicPairDerived.QuadraticActions
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Products of elements of order prime to the smallest prime divisor

Let `p` be the smallest prime divisor of the order of a finite group
satisfying `PairPowers`. When `a` has order prime to `p`, so does
`⁅a,b⁆` for every `b`. Indeed, if `a` conjugates the commutator to
its `k`-th power, the geometric sum of length `orderOf a` in `k`
annihilates the commutator, but cannot vanish modulo `p`.
-/

open scoped commutatorElement

namespace MathlibExt.GroupTheory.CyclicPairDerived

variable {G : Type*} [Group G]

private theorem comm_pow {a b : G} {k : ℕ} (hk : a * ⁅a, b⁆ * a⁻¹ = ⁅a, b⁆ ^ k)
    (m : ℕ) : ⁅a ^ m, b⁆ = ⁅a, b⁆ ^ (∑ i ∈ Finset.range m, k ^ i) := by
  induction m with
  | zero => simp [commutatorElement_def]
  | succ m ih =>
    rw [pow_succ', show ⁅a * a ^ m, b⁆ = a * ⁅a ^ m, b⁆ * a⁻¹ * ⁅a, b⁆ by
      simp only [commutatorElement_def]; group, ih, ← conj_pow, hk, geom_sum_succ,
      pow_succ, pow_mul]

private theorem geom_nonzero {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hc : p.Coprime m) (hd : m.Coprime (p - 1)) (k : ZMod p) :
    ∑ i ∈ Finset.range m, k ^ i ≠ 0 := by
  intro he
  have hkm : k ^ m = 1 := sub_eq_zero.mp (by rw [← geom_sum_mul, he, zero_mul])
  have hk : k ≠ 0 := fun hz ↦ by simp [hz, zero_pow hm.ne'] at hkm
  have h1 : k = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hd.gcd_eq_one ▸
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hkm)
      (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hk))))
  simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at he
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hc
    ((ZMod.natCast_eq_zero_iff _ _).mp he)

private theorem collect (h : PairPowers G) (a b : G) (m : ℕ) :
    ∃ j : ℕ, (a * b) ^ m = ⁅b, a⁆ ^ j * a ^ m * b ^ m := by
  obtain ⟨k, hk⟩ := h b a b (.inl rfl)
  obtain ⟨l, hl⟩ := h a b a (.inl rfl)
  have hl' : a * ⁅b, a⁆ * a⁻¹ = ⁅b, a⁆ ^ l := by
    simpa only [mul_inv_rev, inv_inv, ← inv_pow, commutatorElement_inv, mul_assoc]
      using congrArg Inv.inv hl
  have slide (n s : ℕ) : ∃ j : ℕ, a ^ n * ⁅b, a⁆ ^ s = ⁅b, a⁆ ^ j * a ^ n := by
    induction n with
    | zero => exact ⟨s, by simp⟩
    | succ n ih =>
      obtain ⟨j, hj⟩ := ih
      refine ⟨l * j, ?_⟩
      rw [pow_succ', mul_assoc, hj, pow_mul, ← hl', conj_pow]
      group
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨i, hi⟩ := slide m (∑ r ∈ Finset.range m, k ^ r)
    rw [← comm_pow hk] at hi
    refine ⟨j + i, ?_⟩
    rw [pow_succ, hj, pow_add, pow_succ, pow_succ, mul_assoc _ (⁅b, a⁆ ^ i),
      ← mul_assoc (⁅b, a⁆ ^ i), ← hi]
    simp only [commutatorElement_def]
    group

variable [Finite G] {p : ℕ} [Fact p.Prime]

/-- In a finite group satisfying `PairPowers`, the product of two elements
of order prime to the smallest prime divisor of the group order also has
order prime to that divisor. -/
public theorem coprime_mul (h : PairPowers G) (hp : p = (Nat.card G).minFac)
    {a b : G} (ha : p.Coprime (orderOf a)) (hb : p.Coprime (orderOf b)) :
    p.Coprime (orderOf (a * b)) := by
  have pp : p.Prime := Fact.out
  have hd : (orderOf b).Coprime (p - 1) := by
    apply Nat.Coprime.of_dvd_left (orderOf_dvd_natCard b)
    have := pp.two_le
    exact Nat.coprime_of_lt_minFac (by omega) (by omega)
  have hc : p.Coprime (orderOf ⁅b, a⁆) := by
    obtain ⟨k, hk⟩ := h b a b (.inl rfl)
    rw [pp.coprime_iff_not_dvd]
    intro hdvd
    have he := comm_pow hk (orderOf b)
    rw [pow_orderOf_eq_one, commutatorElement_one_left] at he
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr
      (hdvd.trans (orderOf_dvd_iff_pow_eq_one.mpr he.symm))
    push_cast at hz
    exact geom_nonzero (orderOf_pos b) hb hd k hz
  obtain ⟨j, hj⟩ := collect h a b (orderOf a * orderOf b)
  apply Nat.Coprime.of_dvd_right _ ((ha.mul_right hb).mul_right hc)
  rw [orderOf_dvd_iff_pow_eq_one, pow_mul, hj, pow_mul, pow_orderOf_eq_one,
    Nat.mul_comm (orderOf a), pow_mul b, pow_orderOf_eq_one, one_pow, one_pow,
    mul_one, mul_one, ← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]

end MathlibExt.GroupTheory.CyclicPairDerived
