/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Linarith

/-!
# Euler's criterion modulo odd prime powers

In the cyclic group of units the half-order power of a generator is the unique nonidentity
involution. Identifying this element with minus one makes the half-order power detect the
parity of an exponent, even though the residue ring need not be a field.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, Version 2,
  §2.8.2, Theorem 2.27, p. 40, <https://shoup.net/ntb/ntb-v2.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **Euler's criterion at odd prime powers.** For $n=p^e$ with $p$ an odd prime and $e>0$,
a unit modulo $n$ raised to $\varphi(n)/2$, where $\varphi$ is Euler's totient function, is one
exactly for square units, and is minus one exactly for nonsquare units.

Source: Victor Shoup, *A Computational Introduction to Number Theory and Algebra*, Version 2,
§2.8.2, Theorem 2.27(i)–(iii), p. 40, <https://shoup.net/ntb/ntb-v2.pdf>. -/
public theorem prime_power_euler_criterion {p e : ℕ} (hp : p.Prime) (ho : p ≠ 2) (he : 0 < e)
    (u : (ZMod (p ^ e))ˣ) :
    (u ^ ((p ^ e).totient / 2) = 1 ↔ IsSquare u) ∧
    (u ^ ((p ^ e).totient / 2) = -1 ↔ ¬ IsSquare u) := by
  let n := p^e
  have hn : 2 < n := (show 2 < p by have := hp.two_le; omega).trans_le (Nat.le_self_pow he.ne' p)
  have : NeZero n := ⟨by omega⟩
  have : Fact (2 < n) := ⟨hn⟩
  have : IsCyclic (ZMod n)ˣ := ZMod.isCyclic_units_of_prime_pow p hp ho e
  have hneg : (-1 : (ZMod n)ˣ) ≠ 1 := fun h ↦ ZMod.neg_one_ne_one (congrArg Units.val h)
  let h := n.totient / 2
  have hh : n.totient = 2*h := by
    obtain ⟨k,hk⟩ := Nat.totient_even hn; dsimp [h]; omega
  have hh0 : 0 < h := by have := Nat.totient_pos.mpr (by omega : 0 < n); omega
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod n)ˣ)
  have horder : orderOf g = 2*h := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, hh]
  have repr (v : (ZMod n)ˣ) : ∃ k < 2*h, g^k = v := by
    obtain ⟨k,hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg v)
    refine ⟨k % (2*h), Nat.mod_lt _ (by omega), ?_⟩
    rwa [← horder, pow_mod_orderOf]
  obtain ⟨j,hj,heq⟩ := repr (-1)
  have hhalf : g^h = -1 := by
    have H : g^(2*j) = 1 := by rw [Nat.mul_comm, pow_mul, heq, neg_one_sq]
    have hd := orderOf_dvd_of_pow_eq_one H; rw [horder] at hd
    obtain ⟨k,hk⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
    have hk0 : 0 < k := by
      by_contra! H; simp [show k = 0 by omega] at hk
      simp [hk] at heq; exact hneg heq.symm
    have hk1 : k < 2 := by by_contra! H; nlinarith [Nat.mul_le_mul_left h H]
    simpa [hk, show k=1 by omega] using heq
  change (u^h = 1 ↔ IsSquare u) ∧ (u^h = -1 ↔ ¬ IsSquare u)
  obtain ⟨k,_,hk⟩ := repr u
  have hev : u^h = (-1)^k := by rw [← hk, ← pow_mul, Nat.mul_comm, pow_mul, hhalf]
  have hsq : u^h = 1 ↔ IsSquare u := by
    constructor
    · intro H
      have hd : 2*h ∣ k*h := by rw [← horder, orderOf_dvd_iff_pow_eq_one, pow_mul, hk]; exact H
      obtain ⟨t,ht⟩ := Nat.dvd_of_mul_dvd_mul_right hh0 hd
      exact ⟨g^t, by rw [← hk, ht, Nat.mul_comm, pow_mul, sq]⟩
    · rintro ⟨v,rfl⟩; rw [← sq, ← pow_mul, ← hh, ← ZMod.card_units_eq_totient, pow_card_eq_one]
  refine ⟨hsq, ?_⟩
  constructor
  · intro H hs; exact hneg (H.symm.trans (hsq.mpr hs))
  · intro H; rcases Nat.even_or_odd k with even | odd
    · exact False.elim (H (hsq.mp (hev.trans even.neg_one_pow)))
    · exact hev.trans odd.neg_one_pow

end MathlibExt.NumberTheory
